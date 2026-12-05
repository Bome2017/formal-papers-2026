module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bui Phuoc Minh, Songpon Sriwongsa, "Quantum
   fractional revival on zero-divisor graphs over $\mathbb{Z}_n$", arXiv:2605.00518,
   https://arxiv.org/abs/2605.00518. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00518.QuadraticSupportPeriodicity

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Galois Spectral Symmetry, Proper Fractional Revival, and Twin Periodicity

Formalization of Section 5 (`main.tex` lines 960–1130) of `arXiv:2605.00518v1` (*Quantum
fractional revival on zero-divisor graphs over $\mathbb{Z}_n$*, by Bui Phuoc Minh and Songpon
Sriwongsa):

- **Galois conjugation on twin spectral supports**: lifting $\Phi^+_{u, v}$ to a splitting field
  of $\mathrm{minpoly}_{\mathbb{Q}}(A_G)$ and deducing quadratic structure from rational
  eigenvalue differences.
- **Theorem 5.8 (`hasProperFractionalRevival_iff_of_areTwins`)**: characterization of proper
  fractional revival between twins $u, v$ in a connected graph on at least $3$ vertices.
- **Theorem 5.11 & Corollary 5.12 (`isPeriodicAt_iff_of_areTwins_of_hasFractionalRevival`,
  `isPeriodicAt_of_strongCospectralPlusSupport_subset_int`)**: periodicity characterization for
  twins admitting fractional revival.

Verification uses standard Lean axioms.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2605_00518

/-! ### 1. Galois Conjugation on Twin Spectral Supports -/

section TwinGaloisSupport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma eval_map_apply {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : R[X]) (x : R) : (p.map f).eval (f x) = f (p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial n a => simp [map_mul, map_pow]

private lemma aeval_matrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix V V R) (p : R[X]) :
    (Polynomial.aeval A p).map f = Polynomial.aeval (A.map f) (p.map f) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [Matrix.map_add, ihp, ihq]
  | monomial n a =>
    ext i j
    simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, Matrix.map_apply,
      Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, map_sum, map_mul, apply_ite f, map_zero,
      ← Matrix.map_pow]

private lemma div_X_sub_C_map {F E : Type*} [Field F] [Field E] (f : F →+* E)
    {p : F[X]} {x : F} (hx : p.eval x = 0) :
    (p /ₘ (Polynomial.X - Polynomial.C x)).map f =
      (p.map f) /ₘ (Polynomial.X - Polynomial.C (f x)) := by
  have hdvd1 : Polynomial.X - Polynomial.C x ∣ p := Polynomial.dvd_iff_isRoot.mpr hx
  have hmod1 := Polynomial.modByMonic_add_div p (Polynomial.X - Polynomial.C x)
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_sub_C x)).mpr hdvd1,
    zero_add] at hmod1
  have hxE : (p.map f).eval (f x) = 0 := by rw [eval_map_apply, hx, map_zero]
  have hdvd2 : Polynomial.X - Polynomial.C (f x) ∣ p.map f := Polynomial.dvd_iff_isRoot.mpr hxE
  have hmod2 := Polynomial.modByMonic_add_div (p.map f) (Polynomial.X - Polynomial.C (f x))
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_sub_C (f x))).mpr hdvd2,
    zero_add] at hmod2
  have h1 := congrArg (Polynomial.map f) hmod1
  rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ← hmod2] at h1
  exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (f x)) h1

/-- The twin eigenvalue `μ` of twins `u, v` always belongs to `G.eigenvalueSupport u`. -/
lemma twinEigenvalue_mem_eigenvalueSupport {u v : V} (htwin : AreTwins G u v) :
    twinEigenvalue G u v ∈ G.eigenvalueSupport u := by
  rw [G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero]
  intro h0
  have hle := G.spectralProj_apply_sq_le (twinEigenvalue G u v) u v
  rw [h0, zero_mul] at hle
  have huv0 : G.spectralProj (twinEigenvalue G u v) u v = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  have hsub := congrFun (spectralProj_twinEigenvalue_mulVec_single_sub htwin) u
  simp only [Pi.sub_apply, Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne htwin.ne, sub_zero, h0, huv0] at hsub
  norm_num at hsub

/-- For twins `u, v`, `strongCospectralPlusSupport G u v` equals
`(G.eigenvalueSupport u).erase (twinEigenvalue G u v)`. -/
lemma strongCospectralPlusSupport_eq_erase_of_areTwins {u v : V} (htwin : AreTwins G u v) :
    strongCospectralPlusSupport G u v =
      (G.eigenvalueSupport u).erase (twinEigenvalue G u v) := by
  ext θ
  rw [mem_strongCospectralPlusSupport_iff, Finset.mem_erase]
  refine ⟨fun ⟨hmem, heq⟩ ↦ ⟨fun hθμ ↦ ?_, hmem⟩, fun ⟨hne, hmem⟩ ↦
    ⟨hmem, spectralProj_mulVec_single_eq_of_ne_twinEigenvalue htwin hne⟩⟩
  subst hθμ
  have hsub := congrFun (spectralProj_twinEigenvalue_mulVec_single_sub htwin) u
  have hu := congrFun heq u
  simp only [Pi.sub_apply, hu, sub_self, Pi.single_eq_same, Pi.single_eq_of_ne htwin.ne,
    sub_zero] at hsub
  norm_num at hsub

/-- Every eigenvalue in `strongCospectralPlusSupport G u v` lies in `G.eigenvalueSupport u`. -/
lemma mem_eigenvalueSupport_of_mem_plus {u v : V} (htwin : AreTwins G u v)
    {θ : ℝ} (hθ : θ ∈ strongCospectralPlusSupport G u v) : θ ∈ G.eigenvalueSupport u :=
  Finset.mem_of_mem_erase (strongCospectralPlusSupport_eq_erase_of_areTwins htwin ▸ hθ)

private lemma mem_strongCospectralPlusSupport_ne_twinEigenvalue {u v : V} (htwin : AreTwins G u v)
    {θ : ℝ} (hθ : θ ∈ strongCospectralPlusSupport G u v) : θ ≠ twinEigenvalue G u v :=
  (Finset.mem_erase.mp (strongCospectralPlusSupport_eq_erase_of_areTwins htwin ▸ hθ)).1

omit [Fintype V] [DecidableEq V] in
private lemma twinEigenvalue_int_cast (u v : V) :
    ∃ μ₀ : ℤ, twinEigenvalue G u v = (μ₀ : ℝ) := by
  rw [twinEigenvalue_def]; split_ifs
  · exact ⟨-1, by simp⟩
  · exact ⟨0, by simp⟩

private lemma minpoly_adjMatrix_rat_monic : (minpoly ℚ (G.adjMatrix ℚ)).Monic :=
  minpoly.monic (Algebra.IsIntegral.isIntegral _)

private lemma minpoly_adjMatrix_rat_separable : (minpoly ℚ (G.adjMatrix ℚ)).Separable := by
  refine PerfectField.separable_iff_squarefree.mpr ?_
  rintro d ⟨q, hfac⟩
  have hM_ne : minpoly ℚ (G.adjMatrix ℚ) ≠ 0 := minpoly_adjMatrix_rat_monic.ne_zero
  have hd_ne : d ≠ 0 := fun hd0 ↦ hM_ne (by rw [hfac, hd0, zero_mul, zero_mul])
  have hmat : (G.adjMatrix ℚ).map (algebraMap ℚ ℝ) = G.adjMatrix ℝ := by
    ext i j; simp [SimpleGraph.adjMatrix_apply]
  have hM_R : Polynomial.aeval (G.adjMatrix ℝ)
      ((minpoly ℚ (G.adjMatrix ℚ)).map (algebraMap ℚ ℝ)) = 0 := by
    have h0 := congrArg (Matrix.map · (algebraMap ℚ ℝ)) (minpoly.aeval ℚ (G.adjMatrix ℚ))
    rw [aeval_matrix_map, hmat] at h0; simpa [Matrix.map_zero] using h0
  have haeval_R : Polynomial.aeval (G.adjMatrix ℝ) ((d * q).map (algebraMap ℚ ℝ)) = 0 := by
    rw [G.aeval_eq_sum_eval_smul_spectralProj]
    refine Finset.sum_eq_zero fun θ hθ ↦ ?_
    by_cases hp0 : G.spectralProj θ = 0
    · rw [hp0, smul_zero]
    · have hmul := congrArg (· * G.spectralProj θ) hM_R
      rw [Matrix.zero_mul, G.aeval_eq_sum_eval_smul_spectralProj, Matrix.sum_mul,
        Finset.sum_eq_single θ] at hmul
      · rw [Matrix.smul_mul, G.spectralProj_mul_self, smul_eq_zero] at hmul
        have hθ_root := hmul.resolve_right hp0
        rw [hfac, Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul,
          Polynomial.eval_mul] at hθ_root
        have hdq0 : ((d * q).map (algebraMap ℚ ℝ)).eval θ = 0 := by
          rw [Polynomial.map_mul, Polynomial.eval_mul]
          rcases mul_eq_zero.mp hθ_root with hdd | hq0
          · rw [mul_self_eq_zero.mp hdd, zero_mul]
          · rw [hq0, mul_zero]
        rw [hdq0, zero_smul]
      · intro η _ hne; rw [Matrix.smul_mul, G.spectralProj_mul_spectralProj_of_ne hne, smul_zero]
      · intro hnot; exact absurd hθ hnot
  have haeval_Q : Polynomial.aeval (G.adjMatrix ℚ) (d * q) = 0 := by
    ext i j
    apply (algebraMap ℚ ℝ).injective
    have h0 := congrArg (fun A : Matrix V V ℝ ↦ A i j) haeval_R
    rw [← hmat, ← aeval_matrix_map, Matrix.map_apply] at h0
    simpa using h0
  obtain ⟨r, hr⟩ := minpoly.dvd ℚ (G.adjMatrix ℚ) haeval_Q
  have h1 : (d * q) * (d * r) = (d * q) * 1 := by
    calc (d * q) * (d * r) = (d * d * q) * r := by ring
      _ = minpoly ℚ (G.adjMatrix ℚ) * r := by rw [← hfac]
      _ = d * q := hr.symm
      _ = (d * q) * 1 := (mul_one _).symm
  have hdq_ne : d * q ≠ 0 := mul_ne_zero hd_ne fun hq0 ↦ hM_ne (by rw [hfac, hq0, mul_zero])
  exact isUnit_iff_exists_inv.mpr ⟨r, mul_left_cancel₀ hdq_ne h1⟩

private lemma minpoly_adjMatrix_rat_dvd_charpoly :
    minpoly ℚ (G.adjMatrix ℚ) ∣ (G.adjMatrix ℚ).charpoly :=
  minpoly.dvd ℚ (G.adjMatrix ℚ) (Matrix.aeval_self_charpoly (G.adjMatrix ℚ))

private lemma minpoly_adjMatrix_rat_map_real_eq :
    (minpoly ℚ (G.adjMatrix ℚ)).map (algebraMap ℚ ℝ) = minpoly ℝ (G.adjMatrix ℝ) := by
  let M : ℚ[X] := minpoly ℚ (G.adjMatrix ℚ)
  let MR : ℝ[X] := M.map (algebraMap ℚ ℝ)
  have hmat : (G.adjMatrix ℚ).map (algebraMap ℚ ℝ) = G.adjMatrix ℝ := by
    ext i j; simp [SimpleGraph.adjMatrix_apply]
  have hM_aeval_R : Polynomial.aeval (G.adjMatrix ℝ) MR = 0 := by
    have h0 := congrArg (Matrix.map · (algebraMap ℚ ℝ)) (minpoly.aeval ℚ (G.adjMatrix ℚ))
    rw [aeval_matrix_map, hmat] at h0; simpa [MR, Matrix.map_zero] using h0
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (Algebra.IsIntegral.isIntegral _))
    (minpoly_adjMatrix_rat_monic.map (algebraMap ℚ ℝ))
    (minpoly.dvd ℝ (G.adjMatrix ℝ) hM_aeval_R) ?_
  rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ ℝ))]
  set m := M.natDegree
  have hli_Q : LinearIndependent ℚ (fun k : Fin m ↦ (G.adjMatrix ℚ) ^ (k : ℕ)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    let Q : ℚ[X] := ∑ k : Fin m, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)
    have hQ_aeval : Polynomial.aeval (G.adjMatrix ℚ) Q = 0 := by
      simpa [Q, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.smul_def] using hc
    have hQ_zero : Q = 0 := by
      by_contra hne
      have hdeg_lt : Q.natDegree < m := by
        rw [Polynomial.natDegree_lt_iff_degree_lt hne]
        refine (Polynomial.degree_sum_le _ _).trans_lt
          ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr ?_)
        intro k _
        calc (Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).degree
            ≤ (Polynomial.C (c k)).degree + (Polynomial.X ^ (k : ℕ)).degree :=
              Polynomial.degree_mul_le _ _
          _ ≤ 0 + (k : ℕ) := add_le_add Polynomial.degree_C_le (by simp)
          _ = ((k : ℕ) : WithBot ℕ) := zero_add _
          _ < (m : WithBot ℕ) := WithBot.coe_lt_coe.mpr k.2
      have hle_m := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ (G.adjMatrix ℚ) hQ_aeval) hne
      change m ≤ Q.natDegree at hle_m; omega
    intro k
    have hk := congrArg (Polynomial.lcoeff ℚ (k : ℕ)) hQ_zero
    simp only [Q, map_sum, map_zero, Polynomial.lcoeff_apply] at hk
    rw [Finset.sum_eq_single k] at hk
    · simpa using hk
    · intro j _ hjk
      have hval : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h)
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hval]
    · intro hkmem; exact absurd (Finset.mem_univ k) hkmem
  have hli_R : LinearIndependent ℝ (fun k : Fin m ↦ (G.adjMatrix ℝ) ^ (k : ℕ)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    let B := Module.Free.chooseBasis ℚ ℝ
    refine B.ext_elem fun b ↦ ?_
    rw [map_zero]; refine Fintype.linearIndependent_iff.mp hli_Q (fun j ↦ B.coord b (c j)) ?_ k
    ext i j
    have hij := congrArg (fun A : Matrix V V ℝ ↦ A i j) hc
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij
    have hpow_entry (r : Fin m) : ((G.adjMatrix ℝ) ^ (r : ℕ)) i j =
        algebraMap ℚ ℝ (((G.adjMatrix ℚ) ^ (r : ℕ)) i j) := by
      rw [← hmat, ← Matrix.map_pow]; rfl
    have hij' : ∑ x : Fin m, (((G.adjMatrix ℚ) ^ (x : ℕ)) i j) • c x = 0 := by
      simpa only [hpow_entry, mul_comm (c _), ← Algebra.smul_def] using hij
    have hij_b := congrArg (B.coord b) hij'
    rw [map_sum, map_zero] at hij_b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    simpa only [map_smul, smul_eq_mul, mul_comm] using hij_b
  by_contra hlt; push Not at hlt
  set d := (minpoly ℝ (G.adjMatrix ℝ)).natDegree
  have hrel := minpoly.aeval ℝ (G.adjMatrix ℝ)
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at hrel
  have hcoeff := Fintype.linearIndependent_iff.mp hli_R (fun k : Fin m ↦
    if hk : (k : ℕ) ≤ d then (minpoly ℝ (G.adjMatrix ℝ)).coeff (k : ℕ) else 0) ?_ ⟨d, hlt⟩
  · simp only [le_rfl, ↓reduceDIte] at hcoeff
    exact one_ne_zero (((minpoly.monic (Algebra.IsIntegral.isIntegral _)).leadingCoeff).symm.trans
      hcoeff)
  · have himg : ∑ x ∈ Finset.image Fin.val (Finset.univ : Finset (Fin m)),
        (if hk : x ≤ d then (minpoly ℝ (G.adjMatrix ℝ)).coeff x else 0) •
          (G.adjMatrix ℝ) ^ x =
        ∑ k : Fin m,
          (if hk : (k : ℕ) ≤ d then (minpoly ℝ (G.adjMatrix ℝ)).coeff (k : ℕ) else 0) •
            (G.adjMatrix ℝ) ^ (k : ℕ) :=
      Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext h)
    rw [← hrel, ← himg]
    have hsub : Finset.range (d + 1) ⊆ Finset.image Fin.val (Finset.univ : Finset (Fin m)) := by
      intro x hx; rw [Finset.mem_range] at hx
      exact Finset.mem_image.mpr ⟨⟨x, by omega⟩, Finset.mem_univ _, rfl⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · simp [Algebra.smul_def]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : d < (k : ℕ))]
    · intro x _ hxnot
      rw [Finset.mem_range, not_lt] at hxnot
      simp [dite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : ¬ (x ≤ d)))]

private lemma isRoot_minpoly_of_mem_eigenvalueSupport {u : V} {θ : ℝ}
    (hθ : θ ∈ G.eigenvalueSupport u) :
    ((minpoly ℚ (G.adjMatrix ℚ)).map (algebraMap ℚ ℝ)).eval θ = 0 := by
  have hsupp_roots := G.eigenvalueSupport_subset_roots u hθ
  have hproj_ne : G.spectralProj θ ≠ 0 := fun h0 ↦ by
    have hdiag := congrArg (fun A : Matrix V V ℝ ↦ A u u) h0
    simp only [Matrix.zero_apply] at hdiag
    exact (G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero u θ).mp hθ hdiag
  have haeval := minpoly.aeval ℝ (G.adjMatrix ℝ)
  rw [← minpoly_adjMatrix_rat_map_real_eq, G.aeval_eq_sum_eval_smul_spectralProj] at haeval
  have hmul := congrArg (· * G.spectralProj θ) haeval
  rw [Matrix.zero_mul, Matrix.sum_mul, Finset.sum_eq_single θ] at hmul
  · rw [Matrix.smul_mul, G.spectralProj_mul_self, smul_eq_zero] at hmul
    exact hmul.resolve_right hproj_ne
  · intro η _ hne; rw [Matrix.smul_mul, G.spectralProj_mul_spectralProj_of_ne hne, smul_zero]
  · intro hnot; exact absurd hsupp_roots hnot

private lemma exists_galois_orbit_in_eigenvalueSupport (u : V) :
    let M : ℚ[X] := minpoly ℚ (G.adjMatrix ℚ)
    let K := M.SplittingField
    ∃ ι : K →ₐ[ℚ] ℂ, Function.Injective ι ∧
      (∀ θ ∈ G.eigenvalueSupport u,
        ∃ x : K, ι x = (θ : ℂ) ∧ (M.map (algebraMap ℚ K)).eval x = 0) ∧
      (∀ (θ : ℝ) (_ : θ ∈ G.eigenvalueSupport u) (x : K),
        ι x = (θ : ℂ) → ∀ (σ : K ≃ₐ[ℚ] K),
          ∃ η ∈ G.eigenvalueSupport u, ι (σ x) = (η : ℂ)) := by
  intro M K
  let ι : K →ₐ[ℚ] ℂ := Polynomial.IsSplittingField.lift K M (IsAlgClosed.splits _)
  have hι_inj : Function.Injective ι := ι.injective
  have hι_comp : ι.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ ℂ :=
    RingHom.ext fun q ↦ ι.commutes q
  have hM_RC : M.map (algebraMap ℚ ℂ) = (M.map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ) := by
    rw [Polynomial.map_map]
    exact congrArg (fun f : ℚ →+* ℂ ↦ M.map f) (RingHom.ext fun q ↦ by simp)
  have hι_eval (p : K[X]) (y : K) : ι (p.eval y) = (p.map ι.toRingHom).eval (ι y) :=
    (eval_map_apply ι.toRingHom p y).symm
  have hσ_eval (σ : K ≃ₐ[ℚ] K) (p : K[X]) (y : K) :
      σ (p.eval y) = (p.map (σ : K →+* K)).eval (σ y) :=
    (eval_map_apply (σ : K →+* K) p y).symm
  have hRC_eval (p : ℝ[X]) (y : ℝ) :
      ((p.eval y : ℝ) : ℂ) = (p.map (algebraMap ℝ ℂ)).eval (y : ℂ) :=
    (eval_map_apply (algebraMap ℝ ℂ) p y).symm
  have hM_monic : M.Monic := minpoly_adjMatrix_rat_monic
  have hM_sep : M.Separable := minpoly_adjMatrix_rat_separable
  have hsplits_K : (M.map (algebraMap ℚ K)).Splits := Polynomial.SplittingField.splits M
  have hchar_splits_R : ((G.adjMatrix ℝ).charpoly).Splits := by
    rw [SimpleGraph.charpoly_adjMatrix_real_eq_prod G]
    exact Polynomial.Splits.prod (s := Finset.univ) fun _ _ ↦ Polynomial.Splits.X_sub_C _
  have hM_dvd_char : M.map (algebraMap ℚ ℂ) ∣
      ((G.adjMatrix ℝ).charpoly).map (algebraMap ℝ ℂ) := by
    have h1 := Polynomial.map_dvd (algebraMap ℚ ℂ) (minpoly_adjMatrix_rat_dvd_charpoly (G := G))
    have hmat : (G.adjMatrix ℚ).map (algebraMap ℚ ℝ) = G.adjMatrix ℝ := by
      ext i j; simp [SimpleGraph.adjMatrix_apply]
    rwa [show ((G.adjMatrix ℚ).charpoly).map (algebraMap ℚ ℂ) =
      ((G.adjMatrix ℝ).charpoly).map (algebraMap ℝ ℂ) by
        rw [← hmat, Matrix.charpoly_map, Polynomial.map_map]; rfl] at h1
  have hroot_real : ∀ z : ℂ, (M.map (algebraMap ℚ ℂ)).eval z = 0 →
      ∃ η : ℝ, z = (η : ℂ) ∧ (M.map (algebraMap ℚ ℝ)).eval η = 0 := by
    intro z hz
    obtain ⟨η, hη_eq⟩ := hchar_splits_R.mem_range_of_isRoot (Matrix.charpoly_monic _).ne_zero
      (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hM_dvd_char hz)
    have hη_eq' : (η : ℂ) = z := hη_eq
    refine ⟨η, hη_eq'.symm, ?_⟩
    have h0 : (((M.map (algebraMap ℚ ℝ)).eval η : ℝ) : ℂ) = 0 := by
      rw [hRC_eval, ← hM_RC, hη_eq']; exact hz
    exact Complex.ofReal_eq_zero.mp h0
  have hdiag_formula : ∀ (η : ℝ) (x : K),
      (M.map (algebraMap ℚ ℝ)).eval η = 0 → ι x = (η : ℂ) →
      ∃ cη : ℝ, cη ≠ 0 ∧
        (((Polynomial.aeval (G.adjMatrix ℝ) ((M.map (algebraMap ℚ ℝ)) /ₘ
          (Polynomial.X - Polynomial.C η))) u u : ℝ) : ℂ) =
            ι ((Polynomial.aeval (G.adjMatrix K) ((M.map (algebraMap ℚ K)) /ₘ
              (Polynomial.X - Polynomial.C x))) u u) ∧
        (Polynomial.aeval (G.adjMatrix ℝ) ((M.map (algebraMap ℚ ℝ)) /ₘ
          (Polynomial.X - Polynomial.C η))) u u = cη * G.spectralProj η u u := by
    intro η x hη hx_eq
    have hx_root : (M.map (algebraMap ℚ K)).eval x = 0 := hι_inj (by
      rw [map_zero, hι_eval, Polynomial.map_map, hι_comp, hx_eq, hM_RC, ← hRC_eval, hη,
        Complex.ofReal_zero])
    let MR := M.map (algebraMap ℚ ℝ)
    let Qη := MR /ₘ (Polynomial.X - Polynomial.C η)
    have hMR_fac : MR = (Polynomial.X - Polynomial.C η) * Qη := by
      have hmod := Polynomial.modByMonic_add_div MR (Polynomial.X - Polynomial.C η)
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_sub_C η)).mpr
        (Polynomial.dvd_iff_isRoot.mpr hη), zero_add] at hmod
      exact hmod.symm
    have hcη : Qη.eval η ≠ 0 := fun h0 ↦ by
      obtain ⟨Rη, hRη⟩ := Polynomial.dvd_iff_isRoot.mpr h0
      rw [hRη] at hMR_fac
      have hsf_R : Squarefree MR := Polynomial.Separable.squarefree hM_sep.map
      exact Polynomial.not_isUnit_X_sub_C η
        (hsf_R (Polynomial.X - Polynomial.C η) ⟨Rη, by rw [hMR_fac]; ring⟩)
    have hQ_aeval :
        (Polynomial.aeval (G.adjMatrix ℝ) Qη) u u = Qη.eval η * G.spectralProj η u u := by
      rw [G.aeval_eq_sum_eval_smul_spectralProj, Matrix.sum_apply]
      have hQ_zero_of_ne : ∀ ζ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset,
          ζ ≠ η → Qη.eval ζ = 0 := fun ζ hζ hne ↦ by
        rw [Multiset.mem_toFinset, ← G.spectrumMultiset_def] at hζ
        have hζ_root : MR.eval ζ = 0 := by
          obtain ⟨w, hw, heig⟩ := (G.mem_spectrumMultiset_iff_exists_eigenvector ζ).mp hζ
          rw [G.mem_eigenspace_iff] at heig
          have haeval_w : ∀ p : ℝ[X],
              (Polynomial.aeval (G.adjMatrix ℝ) p) *ᵥ w = p.eval ζ • w := by
            intro p; induction p using Polynomial.induction_on' with
            | add p q ihp ihq =>
              simp [map_add, Matrix.add_mulVec, ihp, ihq, add_smul]
            | monomial n a =>
              have hpow : ∀ k : ℕ, ((G.adjMatrix ℝ) ^ k) *ᵥ w = (ζ ^ k) • w := by
                intro k; induction k with
                | zero => simp
                | succ k ihk =>
                  rw [pow_succ', ← Matrix.mulVec_mulVec, ihk, Matrix.mulVec_smul, heig,
                    smul_smul, ← pow_succ]
              rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, ← Algebra.smul_def,
                Matrix.smul_mulVec, hpow, smul_smul]
          have h1 := haeval_w MR
          change (Polynomial.aeval (G.adjMatrix ℝ)
            ((minpoly ℚ (G.adjMatrix ℚ)).map (algebraMap ℚ ℝ))) *ᵥ w = MR.eval ζ • w at h1
          rw [minpoly_adjMatrix_rat_map_real_eq, minpoly.aeval, Matrix.zero_mulVec] at h1
          exact (smul_eq_zero.mp h1.symm).resolve_right hw
        rw [hMR_fac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C] at hζ_root
        have hsub_ne : ζ - η ≠ 0 := sub_ne_zero.mpr hne
        rcases mul_eq_zero.mp hζ_root with hlin | hq0
        · exact absurd hlin hsub_ne
        · exact hq0
      by_cases hη_mem : η ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset
      · rw [Finset.sum_eq_single η]
        · simp [Matrix.smul_apply]
        · intro ζ hζ hne; rw [hQ_zero_of_ne ζ hζ hne, zero_smul, Matrix.zero_apply]
        · intro hnot; exact absurd hη_mem hnot
      · rw [G.spectralProj_eq_zero_of_notMem hη_mem, Matrix.zero_apply, mul_zero]
        exact Finset.sum_eq_zero fun ζ hζ ↦ by
          rw [hQ_zero_of_ne ζ hζ (fun heq ↦ hη_mem (heq ▸ hζ)), zero_smul, Matrix.zero_apply]
    have hQ_map : ((M.map (algebraMap ℚ K)) /ₘ (Polynomial.X - Polynomial.C x)).map ι.toRingHom =
        Qη.map (algebraMap ℝ ℂ) := by
      have hx_eq' : ι.toRingHom x = (η : ℂ) := hx_eq
      rw [div_X_sub_C_map ι.toRingHom hx_root, Polynomial.map_map, hι_comp, hM_RC, hx_eq']
      exact (div_X_sub_C_map (algebraMap ℝ ℂ) hη).symm
    have hA_map : (G.adjMatrix K).map ι.toRingHom = (G.adjMatrix ℝ).map (algebraMap ℝ ℂ) := by
      ext i j; simp [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
    have hcomm1 := aeval_matrix_map ι.toRingHom (G.adjMatrix K)
      ((M.map (algebraMap ℚ K)) /ₘ (Polynomial.X - Polynomial.C x))
    have hcomm2 := aeval_matrix_map (algebraMap ℝ ℂ) (G.adjMatrix ℝ) Qη
    rw [hA_map, hQ_map, ← hcomm2] at hcomm1
    exact ⟨Qη.eval η, hcη,
      by simpa using (congrArg (fun A : Matrix V V ℂ ↦ A u u) hcomm1).symm, hQ_aeval⟩
  refine ⟨ι, hι_inj, ?_, ?_⟩
  · intro θ hθ
    have hrootR := isRoot_minpoly_of_mem_eigenvalueSupport hθ
    have h0C : ((M.map (algebraMap ℚ K)).map ι.toRingHom).eval (θ : ℂ) = 0 := by
      rw [Polynomial.map_map, hι_comp, hM_RC, ← hRC_eval, hrootR, Complex.ofReal_zero]
    obtain ⟨x, hx_eq⟩ := hsplits_K.mem_range_of_isRoot (hM_monic.map (algebraMap ℚ K)).ne_zero h0C
    change ι x = (θ : ℂ) at hx_eq
    exact ⟨x, hx_eq, hι_inj (by rw [map_zero, hι_eval, hx_eq, h0C])⟩
  · intro θ hθ x hx_eq σ
    have hθ_rootR := isRoot_minpoly_of_mem_eigenvalueSupport hθ
    have hx_root : (M.map (algebraMap ℚ K)).eval x = 0 := hι_inj (by
      rw [map_zero, hι_eval, Polynomial.map_map, hι_comp, hx_eq, hM_RC, ← hRC_eval, hθ_rootR,
        Complex.ofReal_zero])
    have hfix : (σ : K →+* K).comp (algebraMap ℚ K) = algebraMap ℚ K := by ext q; simp
    have hσx_root : (M.map (algebraMap ℚ K)).eval (σ x) = 0 := by
      have h1 := congrArg σ hx_root
      rw [map_zero, hσ_eval, Polynomial.map_map, hfix] at h1; exact h1
    have h0C : (M.map (algebraMap ℚ ℂ)).eval (ι (σ x)) = 0 := by
      rw [← hι_comp, ← Polynomial.map_map, ← hι_eval, hσx_root, map_zero]
    obtain ⟨η, hη_eq, hη_rootR⟩ := hroot_real (ι (σ x)) h0C
    obtain ⟨cθ, hcθ_ne, hcast_θ, hq_θ⟩ := hdiag_formula θ x hθ_rootR hx_eq
    obtain ⟨cη, hcη_ne, hcast_η, hq_η⟩ := hdiag_formula η (σ x) hη_rootR hη_eq
    have hterm_x_ne : (Polynomial.aeval (G.adjMatrix K) ((M.map (algebraMap ℚ K)) /ₘ
        (Polynomial.X - Polynomial.C x))) u u ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero, Complex.ofReal_eq_zero, hq_θ, mul_eq_zero] at hcast_θ
      exact ((G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero u θ).mp hθ)
        (hcast_θ.resolve_left hcθ_ne)
    have hσ_term : σ ((Polynomial.aeval (G.adjMatrix K) ((M.map (algebraMap ℚ K)) /ₘ
        (Polynomial.X - Polynomial.C x))) u u) =
        (Polynomial.aeval (G.adjMatrix K) ((M.map (algebraMap ℚ K)) /ₘ
          (Polynomial.X - Polynomial.C (σ x)))) u u := by
      have hQ_σ : ((M.map (algebraMap ℚ K)) /ₘ (Polynomial.X - Polynomial.C x)).map
          (σ : K →+* K) = (M.map (algebraMap ℚ K)) /ₘ (Polynomial.X - Polynomial.C (σ x)) := by
        rw [div_X_sub_C_map (σ : K →+* K) hx_root, Polynomial.map_map, hfix]; rfl
      have hA_σ : (G.adjMatrix K).map (σ : K →+* K) = G.adjMatrix K := by
        ext i j; simp [SimpleGraph.adjMatrix_apply]
      have hcomm := aeval_matrix_map (σ : K →+* K) (G.adjMatrix K)
        ((M.map (algebraMap ℚ K)) /ₘ (Polynomial.X - Polynomial.C x))
      rw [hA_σ, hQ_σ] at hcomm
      simpa using congrArg (fun A : Matrix V V K ↦ A u u) hcomm
    have hdiag_η_ne : G.spectralProj η u u ≠ 0 := fun h0 ↦ by
      rw [hq_η, h0, mul_zero, Complex.ofReal_zero] at hcast_η
      have hσx_ne : (Polynomial.aeval (G.adjMatrix K) ((M.map (algebraMap ℚ K)) /ₘ
          (Polynomial.X - Polynomial.C (σ x)))) u u ≠ 0 := by
        rw [← hσ_term]; exact (map_ne_zero_iff σ σ.injective).mpr hterm_x_ne
      exact hσx_ne ((map_eq_zero_iff ι hι_inj).mp hcast_η.symm)
    exact ⟨η, (G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero u η).mpr hdiag_η_ne, hη_eq⟩

private lemma exists_galois_orbit_in_strongCospectralPlusSupport
    {u v : V} (htwin : AreTwins G u v) :
    let M : ℚ[X] := minpoly ℚ (G.adjMatrix ℚ)
    let K := M.SplittingField
    ∃ ι : K →ₐ[ℚ] ℂ, Function.Injective ι ∧
      (∀ θ ∈ strongCospectralPlusSupport G u v,
        ∃ x : K, ι x = (θ : ℂ) ∧ (M.map (algebraMap ℚ K)).eval x = 0) ∧
      (∀ (θ : ℝ) (_ : θ ∈ strongCospectralPlusSupport G u v) (x : K),
        ι x = (θ : ℂ) → ∀ (σ : K ≃ₐ[ℚ] K),
          ∃ η ∈ strongCospectralPlusSupport G u v, ι (σ x) = (η : ℂ)) := by
  intro M K
  obtain ⟨ι, hι_inj, h_lift, h_orbit⟩ := exists_galois_orbit_in_eigenvalueSupport (G := G) u
  refine ⟨ι, hι_inj, fun θ hθ ↦ h_lift θ (mem_eigenvalueSupport_of_mem_plus htwin hθ), ?_⟩
  intro θ hθ x hx_eq σ
  obtain ⟨η, hη_supp, hη_eq⟩ := h_orbit θ (mem_eigenvalueSupport_of_mem_plus htwin hθ) x hx_eq σ
  have hη_ne_μ : η ≠ twinEigenvalue G u v := fun heq ↦ by
    obtain ⟨μ₀, hμ₀⟩ := twinEigenvalue_int_cast (G := G) u v
    have hσx_eq : σ x = algebraMap ℚ K (μ₀ : ℚ) := hι_inj (by
      rw [hη_eq, heq, hμ₀, ι.commutes]; simp)
    have hx_eq_μ : x = algebraMap ℚ K (μ₀ : ℚ) := by simpa using congrArg σ.symm hσx_eq
    exact mem_strongCospectralPlusSupport_ne_twinEigenvalue htwin hθ
      (Complex.ofReal_inj.mp (by rw [← hx_eq, hx_eq_μ, hμ₀, ι.commutes]; simp))
  refine ⟨η, ?_, hη_eq⟩
  rw [strongCospectralPlusSupport_eq_erase_of_areTwins htwin, Finset.mem_erase]
  exact ⟨hη_ne_μ, hη_supp⟩

private lemma rat_of_galois_fixed {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]
    [IsGalois ℚ K] (ι : K →ₐ[ℚ] ℂ) {x : K} {d : ℝ} (hx_eq : ι x = (d : ℂ))
    (hfix : ∀ σ : K ≃ₐ[ℚ] K, σ x = x) : ∃ q : ℚ, d = (q : ℝ) := by
  have hmem_fix : x ∈ IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[ℚ] K)) := by
    rw [IntermediateField.mem_fixedField_iff]; exact fun σ _ ↦ hfix σ
  rw [← IntermediateField.fixingSubgroup_bot, IsGalois.fixedField_fixingSubgroup,
    IntermediateField.mem_bot] at hmem_fix
  obtain ⟨q, hq⟩ := hmem_fix
  refine ⟨q, Complex.ofReal_inj.mp ?_⟩
  have h1 := congrArg ι hq; rw [ι.commutes, hx_eq] at h1; exact h1.symm

private lemma sq_eq_one_of_galois_mul_self {K : Type*} [Field K] [CharZero K]
    [FiniteDimensional ℚ K] {δ : K} (hδ_ne : δ ≠ 0) (σ : K ≃ₐ[ℚ] K) {r : ℚ}
    (hrel : σ δ = algebraMap ℚ K r * δ) : r ^ 2 = 1 := by
  have hiter : ∀ k : ℕ, (σ ^ k) δ = algebraMap ℚ K (r ^ k) * δ := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, AlgEquiv.commutes, hrel, pow_succ', map_mul]
      ring
  have hm_eq : (σ ^ orderOf σ) δ = δ := by rw [pow_orderOf_eq_one, AlgEquiv.one_apply]
  rw [hiter (orderOf σ)] at hm_eq
  have hr_pow : r ^ orderOf σ = 1 :=
    (algebraMap ℚ K).injective ((mul_right_cancel₀ hδ_ne
      (hm_eq.trans (one_mul δ).symm)).trans (map_one _).symm)
  have habs : |r| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg r) (orderOf_pos σ).ne').mp
    (by rw [← abs_pow, hr_pow, abs_one])
  rcases abs_eq zero_le_one |>.mp habs with rfl | rfl <;> ring

private lemma sq_mem_rat_of_galois_orbit {K : Type*} [Field K] [CharZero K] [IsGalois ℚ K]
    [FiniteDimensional ℚ K] (ι : K →ₐ[ℚ] ℂ) {δ : K} {d : ℝ} (hδ_eq : ι δ = (d : ℂ))
    (hd_ne : d ≠ 0) (hstep : ∀ σ : K ≃ₐ[ℚ] K, ∃ r : ℚ, σ δ = algebraMap ℚ K r * δ) :
    ∃ q₀ : ℚ, d ^ 2 = (q₀ : ℝ) := by
  have hδ_ne : δ ≠ 0 :=
    fun h0 ↦ hd_ne (Complex.ofReal_eq_zero.mp (by rw [← hδ_eq, h0, map_zero]))
  refine rat_of_galois_fixed ι (x := δ ^ 2) (by rw [map_pow, hδ_eq]; push_cast; rfl) fun σ ↦ ?_
  obtain ⟨r, hrel⟩ := hstep σ
  rw [map_pow, hrel, mul_pow, ← map_pow, sq_eq_one_of_galois_mul_self hδ_ne σ hrel, map_one,
    one_mul]

private lemma exists_quadratic_of_forall_ratio_rat_on {u : V} (S : Finset ℝ)
    (hsub : S ⊆ G.eigenvalueSupport u)
    (horbit :
      let M : ℚ[X] := minpoly ℚ (G.adjMatrix ℚ)
      let K := M.SplittingField
      ∃ ι : K →ₐ[ℚ] ℂ, Function.Injective ι ∧
        (∀ θ ∈ S, ∃ x : K, ι x = (θ : ℂ) ∧ (M.map (algebraMap ℚ K)).eval x = 0) ∧
        (∀ (θ : ℝ) (_ : θ ∈ S) (x : K),
          ι x = (θ : ℂ) → ∀ (σ : K ≃ₐ[ℚ] K), ∃ η ∈ S, ι (σ x) = (η : ℂ)))
    {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ∈ S) (hlam₂ : lam₂ ∈ S) (hne : lam₁ ≠ lam₂)
    (hrat : ∀ θ ∈ S, (lam₁ - θ) / (lam₁ - lam₂) ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∃ (a : ℤ) (Δ : ℕ), (Δ = 1 ∨ (1 < Δ ∧ Squarefree Δ)) ∧
      (∀ θ ∈ S, ∃ b : ℤ, θ = ((a : ℝ) + (b : ℝ) * Real.sqrt Δ) / 2) := by
  let M : ℚ[X] := minpoly ℚ (G.adjMatrix ℚ)
  let K := M.SplittingField
  have : IsGalois ℚ K :=
    IsGalois.of_separable_splitting_field (p := M) (F := ℚ) (E := K)
      minpoly_adjMatrix_rat_separable
  have : FiniteDimensional ℚ K := Polynomial.IsSplittingField.finiteDimensional K M
  obtain ⟨ι, hι_inj, h_lift, h_orbit⟩ := horbit
  have hι_rat (q : ℚ) : ι (algebraMap ℚ K q) = ((q : ℝ) : ℂ) := by rw [ι.commutes]; rfl
  obtain ⟨x₁, hx₁_eq, _⟩ := h_lift lam₁ hlam₁
  obtain ⟨x₂, hx₂_eq, _⟩ := h_lift lam₂ hlam₂
  have hdiff_ne : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr hne
  let δ : K := x₁ - x₂
  have hδ_eq : ι δ = ((lam₁ - lam₂ : ℝ) : ℂ) := by simp [δ, hx₁_eq, hx₂_eq]
  have hδ_ne : δ ≠ 0 :=
    fun h0 ↦ hdiff_ne (Complex.ofReal_eq_zero.mp (by rw [← hδ_eq, h0, map_zero]))
  have hσ_step : ∀ σ : K ≃ₐ[ℚ] K,
      ∃ r₁ r₂ : ℚ,
        σ x₁ = x₁ - algebraMap ℚ K r₁ * δ ∧ σ x₂ = x₁ - algebraMap ℚ K r₂ * δ := by
    intro σ
    obtain ⟨η₁, hη₁, hη₁_eq⟩ := h_orbit lam₁ hlam₁ x₁ hx₁_eq σ
    obtain ⟨η₂, hη₂, hη₂_eq⟩ := h_orbit lam₂ hlam₂ x₂ hx₂_eq σ
    obtain ⟨r₁, hr₁⟩ := hrat η₁ hη₁
    obtain ⟨r₂, hr₂⟩ := hrat η₂ hη₂
    refine ⟨r₁, r₂, hι_inj ?_, hι_inj ?_⟩
    · rw [hη₁_eq, map_sub, map_mul, hx₁_eq, hι_rat, hδ_eq]
      have hrc := congrArg Complex.ofReal ((div_eq_iff hdiff_ne).mp hr₁.symm)
      push_cast at hrc ⊢; linear_combination -hrc
    · rw [hη₂_eq, map_sub, map_mul, hx₁_eq, hι_rat, hδ_eq]
      have hrc := congrArg Complex.ofReal ((div_eq_iff hdiff_ne).mp hr₂.symm)
      push_cast at hrc ⊢; linear_combination -hrc
  have hσ_δ_step : ∀ σ : K ≃ₐ[ℚ] K, ∃ r : ℚ, σ δ = algebraMap ℚ K r * δ := fun σ ↦ by
    obtain ⟨r₁, r₂, h1, h2⟩ := hσ_step σ
    exact ⟨r₂ - r₁, by rw [map_sub, h1, h2, map_sub]; ring⟩
  obtain ⟨q₀, hq₀⟩ := sq_mem_rat_of_galois_orbit ι hδ_eq hdiff_ne hσ_δ_step
  have hint_sq : IsIntegral ℤ ((lam₁ - lam₂) ^ 2) :=
    ((isIntegral_of_mem_eigenvalueSupport G (hsub hlam₁)).sub
      (isIntegral_of_mem_eigenvalueSupport G (hsub hlam₂))).pow 2
  rw [hq₀] at hint_sq
  obtain ⟨z₀, hz₀⟩ := rat_isIntegral_iff_exists_int.mp hint_sq
  have hz₀R : (q₀ : ℝ) = (z₀ : ℝ) := by exact_mod_cast hz₀
  have hz₀_pos : 0 < z₀ := by
    have h1 : (0 : ℝ) < (lam₁ - lam₂) ^ 2 := sq_pos_of_ne_zero hdiff_ne
    rw [hq₀, hz₀R] at h1; exact_mod_cast h1
  obtain ⟨s, Δ, hs_pos, hΔ_pos, hsf, hdecomp⟩ := exists_sq_mul_squarefree_pos z₀.toNat (by omega)
  have hz₀_eq : (z₀ : ℝ) = ((s : ℝ) * Real.sqrt Δ) ^ 2 := by
    have hzn : (z₀ : ℝ) = (z₀.toNat : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hz₀_pos.le).symm
    rw [hzn, hdecomp, mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)]; push_cast; ring
  by_cases hΔ1 : Δ = 1
  · subst hΔ1
    have hδ_int : ∃ d₀ : ℤ, lam₁ - lam₂ = (d₀ : ℝ) := by
      have hsq : (lam₁ - lam₂) ^ 2 = ((s : ℤ) : ℝ) ^ 2 := by
        rw [hq₀, hz₀R, hz₀_eq, Nat.cast_one, Real.sqrt_one, mul_one]; norm_cast
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos_d | hneg_d
      · exact ⟨(s : ℤ), hpos_d⟩
      · exact ⟨-(s : ℤ), by simpa using hneg_d⟩
    obtain ⟨d₀, hd₀⟩ := hδ_int
    have hδ_rat : δ = algebraMap ℚ K (d₀ : ℚ) := hι_inj (by rw [hδ_eq, hd₀, ι.commutes]; simp)
    obtain ⟨q₁, hq₁⟩ := rat_of_galois_fixed ι hx₁_eq fun σ ↦ by
      obtain ⟨r₁, _, h1, _⟩ := hσ_step σ
      have hiter : ∀ k : ℕ, (σ ^ k) x₁ = x₁ - algebraMap ℚ K ((k : ℚ) * r₁) * δ := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          have hσδ : σ δ = δ := by rw [hδ_rat]; simp
          rw [pow_succ', AlgEquiv.mul_apply, ih, map_sub, map_mul, AlgEquiv.commutes, h1, hσδ,
            Nat.cast_add, Nat.cast_one, add_mul, one_mul, map_add]
          ring
      have hm_eq : (σ ^ orderOf σ) x₁ = x₁ := by rw [pow_orderOf_eq_one, AlgEquiv.one_apply]
      rw [hiter (orderOf σ)] at hm_eq
      have hr₁_zero : r₁ = 0 := by
        have hsub0 : algebraMap ℚ K (((orderOf σ : ℕ) : ℚ) * r₁) * δ = 0 := by
          linear_combination -hm_eq
        have hq0 : ((orderOf σ : ℕ) : ℚ) * r₁ = 0 := (algebraMap ℚ K).injective
          (((mul_eq_zero.mp hsub0).resolve_right hδ_ne).trans (map_zero _).symm)
        exact (mul_eq_zero.mp hq0).resolve_left (Nat.cast_ne_zero.mpr (orderOf_pos σ).ne')
      rw [h1, hr₁_zero, map_zero, zero_mul, sub_zero]
    have hint_lam₁ := isIntegral_of_mem_eigenvalueSupport G (hsub hlam₁)
    rw [hq₁] at hint_lam₁
    obtain ⟨z₁, hz₁⟩ := rat_isIntegral_iff_exists_int.mp hint_lam₁
    have hz₁R : (q₁ : ℝ) = (z₁ : ℝ) := by exact_mod_cast hz₁
    refine ⟨2 * z₁, 1, Or.inl rfl, fun θ hθ ↦ ?_⟩
    obtain ⟨r, hr⟩ := hrat θ hθ
    have hθ_rat : θ = ((q₁ - r * (d₀ : ℚ) : ℚ) : ℝ) := by
      have hsub : lam₁ - θ = (r : ℝ) * (lam₁ - lam₂) := (div_eq_iff hdiff_ne).mp hr.symm
      rw [hq₁] at hsub hd₀; rw [hd₀] at hsub; push_cast at hsub ⊢; linarith
    have hint_θ := isIntegral_of_mem_eigenvalueSupport G (hsub hθ)
    rw [hθ_rat] at hint_θ
    obtain ⟨z_θ, hz_θ⟩ := rat_isIntegral_iff_exists_int.mp hint_θ
    have hz_θR : ((q₁ - r * (d₀ : ℚ) : ℚ) : ℝ) = (z_θ : ℝ) := by exact_mod_cast hz_θ
    exact ⟨2 * (z_θ - z₁), by rw [hθ_rat, hz_θR]; push_cast; simp; ring⟩
  · have hgt : 1 < Δ := by omega
    have hirr := irrational_sqrt_of_one_lt_squarefree hgt hsf
    have hδ_not_rat : ∀ q : ℚ, δ ≠ algebraMap ℚ K q := fun q hq ↦ by
      have h1 : lam₁ - lam₂ = (q : ℝ) := Complex.ofReal_inj.mp (by
        have h2 := congrArg ι hq; rw [hδ_eq, ι.commutes] at h2; simpa using h2)
      have hsq : ((s : ℝ) * Real.sqrt Δ) ^ 2 = (q : ℝ) ^ 2 := by
        rw [← hz₀_eq, ← hz₀R, ← hq₀, h1]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos_q | hneg_q
      · refine hirr ⟨q / (s : ℚ), ?_⟩
        push_cast; rw [div_eq_iff (Nat.cast_ne_zero.mpr hs_pos.ne'), mul_comm]
        exact hpos_q.symm
      · refine hirr ⟨-q / (s : ℚ), ?_⟩
        push_cast; rw [div_eq_iff (Nat.cast_ne_zero.mpr hs_pos.ne'), mul_comm]
        linarith [hneg_q]
    have hex_σ₀ : ∃ σ₀ : K ≃ₐ[ℚ] K, σ₀ δ ≠ δ := by
      by_contra hall; push Not at hall
      have hmem_fix : δ ∈ IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[ℚ] K)) := by
        rw [IntermediateField.mem_fixedField_iff]; exact fun σ _ ↦ hall σ
      rw [← IntermediateField.fixingSubgroup_bot, IsGalois.fixedField_fixingSubgroup,
        IntermediateField.mem_bot] at hmem_fix
      obtain ⟨q, hq⟩ := hmem_fix; exact hδ_not_rat q hq.symm
    have hσ_δ_sq : ∀ σ : K ≃ₐ[ℚ] K, (σ δ) ^ 2 = δ ^ 2 := fun σ ↦ by
      obtain ⟨r, hrel⟩ := hσ_δ_step σ
      rw [hrel, mul_pow, ← map_pow, sq_eq_one_of_galois_mul_self hδ_ne σ hrel, map_one, one_mul]
    obtain ⟨σ₀, hσ₀_ne⟩ := hex_σ₀
    have hσ₀_neg : σ₀ δ = -δ :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp (hσ_δ_sq σ₀)).resolve_left hσ₀_ne
    obtain ⟨r₀, _, hx₁_σ₀, _⟩ := hσ_step σ₀
    have hσ₀_inv : σ₀ (σ₀ x₁) = x₁ := by
      rw [hx₁_σ₀, map_sub, map_mul, hx₁_σ₀, hσ₀_neg, AlgEquiv.commutes]; ring
    let y : K := x₁ + σ₀ x₁
    obtain ⟨η₀, hη₀, hη₀_eq⟩ := h_orbit lam₁ hlam₁ x₁ hx₁_eq σ₀
    obtain ⟨q_a, hq_a⟩ := rat_of_galois_fixed ι (x := y) (d := lam₁ + η₀)
      (by dsimp [y]; rw [map_add, hx₁_eq, hη₀_eq]; push_cast; rfl) fun σ ↦ by
      have hfix_of_fix_δ : ∀ τ : K ≃ₐ[ℚ] K, τ δ = δ → τ x₁ = x₁ := fun τ hτδ ↦ by
        obtain ⟨r₁, _, h1, _⟩ := hσ_step τ
        have hiter : ∀ k : ℕ, (τ ^ k) x₁ = x₁ - algebraMap ℚ K ((k : ℚ) * r₁) * δ := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', AlgEquiv.mul_apply, ih, map_sub, map_mul, AlgEquiv.commutes, h1, hτδ,
              Nat.cast_add, Nat.cast_one, add_mul, one_mul, map_add]
            ring
        have hm_eq : (τ ^ orderOf τ) x₁ = x₁ := by rw [pow_orderOf_eq_one, AlgEquiv.one_apply]
        rw [hiter (orderOf τ)] at hm_eq
        have hr₁_zero : r₁ = 0 := by
          have hsub0 : algebraMap ℚ K (((orderOf τ : ℕ) : ℚ) * r₁) * δ = 0 := by
            linear_combination -hm_eq
          have hq0 : ((orderOf τ : ℕ) : ℚ) * r₁ = 0 := (algebraMap ℚ K).injective
            (((mul_eq_zero.mp hsub0).resolve_right hδ_ne).trans (map_zero _).symm)
          exact (mul_eq_zero.mp hq0).resolve_left (Nat.cast_ne_zero.mpr (orderOf_pos τ).ne')
        rw [h1, hr₁_zero, map_zero, zero_mul, sub_zero]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hσ_δ_sq σ) with hpos_σ | hneg_σ
      · have hx₁_fix : σ x₁ = x₁ := hfix_of_fix_δ σ hpos_σ
        have h2 : σ (σ₀ x₁) = σ₀ x₁ := by
          rw [hx₁_σ₀, map_sub, map_mul, hx₁_fix, hpos_σ, AlgEquiv.commutes]
        dsimp [y]; rw [map_add, hx₁_fix, h2]
      · have hσ₀_inv_δ : σ₀⁻¹ δ = -δ := σ₀.injective (by
          change (σ₀ * σ₀⁻¹) δ = σ₀ (-δ)
          rw [mul_inv_cancel, AlgEquiv.one_apply, map_neg, hσ₀_neg, neg_neg])
        have hcomp_pos : (σ₀⁻¹ * σ) δ = δ := by
          rw [AlgEquiv.mul_apply, hneg_σ, map_neg, hσ₀_inv_δ, neg_neg]
        have hx₁_comp : (σ₀⁻¹ * σ) x₁ = x₁ := hfix_of_fix_δ (σ₀⁻¹ * σ) hcomp_pos
        have h2 : (σ₀⁻¹ * σ) (σ₀ x₁) = σ₀ x₁ := by
          rw [hx₁_σ₀, map_sub, map_mul, hx₁_comp, hcomp_pos, AlgEquiv.commutes]
        have hcomp_y : (σ₀⁻¹ * σ) y = y := by
          change (σ₀⁻¹ * σ) (x₁ + σ₀ x₁) = x₁ + σ₀ x₁
          rw [map_add, hx₁_comp, h2]
        have hσ_y : σ₀ ((σ₀⁻¹ * σ) y) = y := by
          rw [hcomp_y]; dsimp [y]; rw [map_add, hσ₀_inv, add_comm]
        have heq_app : σ₀ ((σ₀⁻¹ * σ) y) = σ y := by
          rw [AlgEquiv.mul_apply]; exact σ₀.apply_symm_apply (σ y)
        exact heq_app.symm.trans hσ_y
    have hint_sum : IsIntegral ℤ (lam₁ + η₀) :=
      (isIntegral_of_mem_eigenvalueSupport G (hsub hlam₁)).add
        (isIntegral_of_mem_eigenvalueSupport G (hsub hη₀))
    rw [hq_a] at hint_sum
    obtain ⟨a, ha⟩ := rat_isIntegral_iff_exists_int.mp hint_sum
    have hδ_sign : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ lam₁ - lam₂ = (ε : ℝ) * (s : ℝ) * Real.sqrt Δ := by
      have hsq : (lam₁ - lam₂) ^ 2 = ((s : ℝ) * Real.sqrt Δ) ^ 2 := by
        rw [hq₀, hz₀R, hz₀_eq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos_d | hneg_d
      · exact ⟨1, Or.inl rfl, by simpa using hpos_d⟩
      · exact ⟨-1, Or.inr rfl, by simpa [neg_mul] using hneg_d⟩
    obtain ⟨ε, _, hδ_val⟩ := hδ_sign
    refine ⟨a, Δ, Or.inr ⟨hgt, hsf⟩, fun θ hθ ↦ ?_⟩
    obtain ⟨r, hr⟩ := hrat θ hθ
    have hθ_sub : lam₁ - θ = (r : ℝ) * (lam₁ - lam₂) := (div_eq_iff hdiff_ne).mp hr.symm
    let q_θ : ℚ := (r₀ - 2 * r) * (ε : ℚ) * (s : ℚ)
    have h2lam₁ : 2 * lam₁ = (a : ℝ) + (r₀ : ℝ) * (lam₁ - lam₂) := by
      have hsum : lam₁ + η₀ = (a : ℝ) := by rw [hq_a, ha]; simp
      have hη₀_sub : lam₁ - η₀ = (r₀ : ℝ) * (lam₁ - lam₂) := Complex.ofReal_inj.mp (by
        have h1 := congrArg ι hx₁_σ₀
        rw [hη₀_eq, map_sub, map_mul, hx₁_eq, hι_rat, hδ_eq] at h1
        push_cast at h1 ⊢; linear_combination -h1)
      linarith
    have hθ_form : θ = ((a : ℝ) + (q_θ : ℝ) * Real.sqrt Δ) / 2 := by
      have h2θ : 2 * θ = (a : ℝ) + ((r₀ : ℝ) - 2 * (r : ℝ)) * (lam₁ - lam₂) := by linarith
      rw [hδ_val] at h2θ; dsimp [q_θ]; push_cast; linarith
    obtain ⟨x_θ, hx_θ_eq, _⟩ := h_lift θ hθ
    obtain ⟨θ_conj, hθ_conj, hθ_conj_eq⟩ := h_orbit θ hθ x_θ hx_θ_eq σ₀
    have hθ_conj_form : θ_conj = ((a : ℝ) - (q_θ : ℝ) * Real.sqrt Δ) / 2 := by
      have hrel_xθ : x_θ = x₁ - algebraMap ℚ K r * δ := hι_inj (by
        rw [hx_θ_eq, map_sub, map_mul, hx₁_eq, hι_rat, hδ_eq]
        have hrc := congrArg Complex.ofReal hθ_sub; push_cast at hrc ⊢; linear_combination -hrc)
      have hσ₀_xθ : σ₀ x_θ = x₁ - algebraMap ℚ K (r₀ - r) * δ := by
        rw [hrel_xθ, map_sub, map_mul, hx₁_σ₀, hσ₀_neg, AlgEquiv.commutes, map_sub]; ring
      have hθ_conj_sub : lam₁ - θ_conj = ((r₀ - r : ℚ) : ℝ) * (lam₁ - lam₂) :=
        Complex.ofReal_inj.mp (by
          have h1 := congrArg ι hσ₀_xθ
          rw [hθ_conj_eq, map_sub, map_mul, hx₁_eq, hι_rat, hδ_eq] at h1
          push_cast at h1 ⊢; linear_combination -h1)
      have h2θc : 2 * θ_conj = (a : ℝ) - ((r₀ : ℝ) - 2 * (r : ℝ)) * (lam₁ - lam₂) := by
        push_cast at hθ_conj_sub; linarith
      rw [hδ_val] at h2θc; dsimp [q_θ]; push_cast; linarith
    have hint_prod : IsIntegral ℤ (θ * θ_conj) :=
      (isIntegral_of_mem_eigenvalueSupport G (hsub hθ)).mul
        (isIntegral_of_mem_eigenvalueSupport G (hsub hθ_conj))
    have hprod_rat : θ * θ_conj = ((((a : ℚ) ^ 2 - q_θ ^ 2 * (Δ : ℚ)) / 4 : ℚ) : ℝ) := by
      rw [hθ_form, hθ_conj_form]
      have hsqrt : (Real.sqrt Δ) ^ 2 = (Δ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg Δ)
      push_cast
      calc (((a : ℝ) + (q_θ : ℝ) * Real.sqrt Δ) / 2) * (((a : ℝ) - (q_θ : ℝ) * Real.sqrt Δ) / 2)
          = ((a : ℝ) ^ 2 - (q_θ : ℝ) ^ 2 * (Real.sqrt Δ) ^ 2) / 4 := by ring
        _ = ((a : ℝ) ^ 2 - (q_θ : ℝ) ^ 2 * (Δ : ℝ)) / 4 := by rw [hsqrt]
    rw [hprod_rat] at hint_prod
    obtain ⟨m_prod, hm_prod⟩ := rat_isIntegral_iff_exists_int.mp hint_prod
    have hq_sq_int : q_θ ^ 2 * (Δ : ℚ) = ((a ^ 2 - 4 * m_prod : ℤ) : ℚ) := by
      have h1 : (a : ℚ) ^ 2 - q_θ ^ 2 * (Δ : ℚ) = (m_prod : ℚ) * 4 :=
        (div_eq_iff (four_ne_zero' ℚ)).mp hm_prod
      push_cast; linarith
    obtain ⟨b, hb⟩ := int_of_sq_mul_squarefree_eq_int hsf hq_sq_int
    exact ⟨b, by rw [hθ_form, hb]; push_cast; rfl⟩

private lemma exists_quadratic_of_forall_ratio_rat {u v : V} (htwin : AreTwins G u v)
    {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ∈ strongCospectralPlusSupport G u v)
    (hlam₂ : lam₂ ∈ strongCospectralPlusSupport G u v) (hne : lam₁ ≠ lam₂)
    (hrat : ∀ θ ∈ strongCospectralPlusSupport G u v,
      (lam₁ - θ) / (lam₁ - lam₂) ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∃ (a : ℤ) (Δ : ℕ), (Δ = 1 ∨ (1 < Δ ∧ Squarefree Δ)) ∧
      (∀ θ ∈ strongCospectralPlusSupport G u v,
        ∃ b : ℤ, θ = ((a : ℝ) + (b : ℝ) * Real.sqrt Δ) / 2) :=
  exists_quadratic_of_forall_ratio_rat_on (strongCospectralPlusSupport G u v)
    (fun _ hθ ↦ mem_eigenvalueSupport_of_mem_plus htwin hθ)
    (exists_galois_orbit_in_strongCospectralPlusSupport htwin) hlam₁ hlam₂ hne hrat

private lemma exists_quadratic_centered_of_forall_ratio_rat {u v : V} (htwin : AreTwins G u v)
    {lam₁ : ℝ} (hlam₁ : lam₁ ∈ strongCospectralPlusSupport G u v)
    (hrat : ∀ θ ∈ strongCospectralPlusSupport G u v,
      (θ - twinEigenvalue G u v) / (lam₁ - twinEigenvalue G u v) ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∃ Δ : ℕ, (Δ = 1 ∨ (1 < Δ ∧ Squarefree Δ)) ∧
      ∀ θ ∈ strongCospectralPlusSupport G u v,
        ∃ b : ℤ, Even b ∧ θ = (2 * twinEigenvalue G u v + (b : ℝ) * Real.sqrt Δ) / 2 := by
  obtain ⟨μ₀, hμ₀⟩ := twinEigenvalue_int_cast (G := G) u v
  have hlam₁_ne_μ : lam₁ - twinEigenvalue G u v ≠ 0 :=
    sub_ne_zero.mpr (mem_strongCospectralPlusSupport_ne_twinEigenvalue htwin hlam₁)
  by_cases hex2 : ∃ lam₂ ∈ strongCospectralPlusSupport G u v, lam₂ ≠ lam₁
  · obtain ⟨lam₂, hlam₂, hne21⟩ := hex2
    obtain ⟨r₂, hr₂⟩ := hrat lam₂ hlam₂
    have hr₂_ne_one : r₂ ≠ 1 := fun h1 ↦ hne21 (by
      have h := (div_eq_iff hlam₁_ne_μ).mp hr₂.symm
      rw [h1, Rat.cast_one, one_mul] at h; linarith)
    have hdiff_eq : lam₁ - lam₂ = (1 - (r₂ : ℝ)) * (lam₁ - twinEigenvalue G u v) := by
      have h := (div_eq_iff hlam₁_ne_μ).mp hr₂.symm; linarith
    have h1r₂_ne : 1 - (r₂ : ℝ) ≠ 0 := by
      have h : ((1 - r₂ : ℚ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hr₂_ne_one.symm
      simpa using h
    obtain ⟨a, Δ, hΔ_case, hquad⟩ := exists_quadratic_of_forall_ratio_rat htwin hlam₁ hlam₂
      hne21.symm fun θ hθ ↦ by
        obtain ⟨r, hr⟩ := hrat θ hθ
        refine ⟨(1 - r) / (1 - r₂), ?_⟩
        have h1 := (div_eq_iff hlam₁_ne_μ).mp hr.symm
        push_cast
        rw [hdiff_eq, div_eq_div_iff h1r₂_ne (mul_ne_zero h1r₂_ne hlam₁_ne_μ)]
        linear_combination (1 - (r₂ : ℝ)) * h1
    rcases hΔ_case with rfl | ⟨hgt, hsf⟩
    · refine ⟨1, Or.inl rfl, fun θ hθ ↦ ?_⟩
      obtain ⟨b, hb⟩ := hquad θ hθ
      have hint_θ :=
        isIntegral_of_mem_eigenvalueSupport G (mem_eigenvalueSupport_of_mem_plus htwin hθ)
      have hq : θ = (((a + b : ℤ) : ℚ) / 2 : ℚ) := by push_cast; simp [hb]
      rw [hq] at hint_θ
      obtain ⟨m, hm⟩ := rat_isIntegral_iff_exists_int.mp hint_θ
      exact ⟨2 * (m - μ₀), ⟨m - μ₀, by ring⟩, by rw [hq, hm, hμ₀]; simp; ring⟩
    · obtain ⟨b₁, hb₁⟩ := hquad lam₁ hlam₁
      obtain ⟨b₂, hb₂⟩ := hquad lam₂ hlam₂
      have hirr := irrational_sqrt_of_one_lt_squarefree hgt hsf
      have hrel := (div_eq_iff hlam₁_ne_μ).mp hr₂.symm
      rw [hb₁, hb₂, hμ₀] at hrel
      have hlin : ((a - 2 * μ₀ : ℤ) : ℝ) * (1 - (r₂ : ℝ)) =
          ((r₂ : ℝ) * (b₁ : ℝ) - (b₂ : ℝ)) * Real.sqrt Δ := by push_cast at hrel ⊢; linarith
      have ha_eq : a = 2 * μ₀ := by
        by_contra hne_a
        have hrb_ne : (r₂ * (b₁ : ℚ) - (b₂ : ℚ)) ≠ 0 := fun h0 ↦ by
          have h0R : (r₂ : ℝ) * (b₁ : ℝ) - (b₂ : ℝ) = 0 := by exact_mod_cast h0
          rw [h0R, zero_mul] at hlin
          have ha0 : ((a - 2 * μ₀ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hne_a)
          exact (mul_ne_zero ha0 h1r₂_ne) hlin
        have hrb_ne_R : (r₂ : ℝ) * (b₁ : ℝ) - (b₂ : ℝ) ≠ 0 := by exact_mod_cast hrb_ne
        have hlin' : ((a : ℝ) - 2 * (μ₀ : ℝ)) * (1 - (r₂ : ℝ)) =
            Real.sqrt Δ * ((r₂ : ℝ) * (b₁ : ℝ) - (b₂ : ℝ)) := by
          push_cast at hlin; linarith
        exact hirr ⟨((a - 2 * μ₀ : ℤ) : ℚ) * (1 - r₂) / (r₂ * (b₁ : ℚ) - (b₂ : ℚ)), by
          push_cast; exact (div_eq_iff hrb_ne_R).mpr hlin'⟩
      refine ⟨Δ, Or.inr ⟨hgt, hsf⟩, fun θ hθ ↦ ?_⟩
      obtain ⟨b, hb⟩ := hquad θ hθ
      have hint_θ :=
        isIntegral_of_mem_eigenvalueSupport G (mem_eigenvalueSupport_of_mem_plus htwin hθ)
      exact ⟨b, even_of_isIntegral_quadratic_two_mul hint_θ (by omega) hsf
        (by rw [← ha_eq]; exact hb), by rw [hb, ha_eq, hμ₀]; push_cast; ring⟩
  · push Not at hex2
    let M : ℚ[X] := minpoly ℚ (G.adjMatrix ℚ)
    let K := M.SplittingField
    have : IsGalois ℚ K :=
      IsGalois.of_separable_splitting_field (p := M) (F := ℚ) (E := K)
        minpoly_adjMatrix_rat_separable
    have : FiniteDimensional ℚ K := Polynomial.IsSplittingField.finiteDimensional K M
    obtain ⟨ι, hι_inj, h_lift, h_orbit⟩ := exists_galois_orbit_in_strongCospectralPlusSupport htwin
    obtain ⟨x₁, hx₁_eq, _⟩ := h_lift lam₁ hlam₁
    obtain ⟨q₁, hq₁⟩ := rat_of_galois_fixed ι hx₁_eq fun σ ↦ by
      obtain ⟨η, hη, hη_eq⟩ := h_orbit lam₁ hlam₁ x₁ hx₁_eq σ
      rw [hex2 η hη] at hη_eq; exact hι_inj (hη_eq.trans hx₁_eq.symm)
    have hint_lam₁ :=
      isIntegral_of_mem_eigenvalueSupport G (mem_eigenvalueSupport_of_mem_plus htwin hlam₁)
    rw [hq₁] at hint_lam₁
    obtain ⟨z₁, hz₁⟩ := rat_isIntegral_iff_exists_int.mp hint_lam₁
    refine ⟨1, Or.inl rfl, fun θ hθ ↦ ?_⟩
    rw [hex2 θ hθ]
    exact ⟨2 * (z₁ - μ₀), ⟨z₁ - μ₀, by ring⟩, by rw [hq₁, hz₁, hμ₀]; simp; ring⟩

end TwinGaloisSupport

/-! ### 2. Theorem 5.8: Proper Fractional Revival Symmetry -/

section TwinProperFRSymmetry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If `u, v` are strongly cospectral twins in `G`, `τ > 0` aligns all phases on
`strongCospectralPlusSupport G u v` with `lam₁`, and `sin(τ (lam₁ - μ) / 2) ≠ 0`, then `u` and `v`
exhibit proper fractional revival at time `τ`. -/
theorem hasProperFractionalRevivalAt_of_aligned {u v : V} (htwin : AreTwins G u v)
    (hsc : G.AreStronglyCospectral u v) {τ : ℝ} (hτ : 0 < τ) {lam₁ : ℝ}
    (halign : ∀ θ ∈ strongCospectralPlusSupport G u v,
      Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * (τ : ℂ) * (lam₁ : ℂ)))
    (hsin : Real.sin (τ * (lam₁ - twinEigenvalue G u v) / 2) ≠ 0) :
    ∃ α β : ℂ, HasProperFractionalRevivalAt G u v α β τ := by
  obtain ⟨α, β, hfr_at⟩ := (hasFractionalRevivalBetweenAt_iff_forall_exp_eq htwin hsc hτ).mpr
    (fun θ hθ η hη ↦ (halign θ hθ).trans (halign η hη).symm)
  refine ⟨α, β, hfr_at, fun hβ0 ↦ hsin ?_⟩
  have hcs := quantumWalk_apply_eq_cos_sin_of_areTwins htwin hsc halign
  dsimp only at hcs; rw [hfr_at.2.2.2.1, hβ0] at hcs
  have h1 := congrArg norm hcs.2
  rw [norm_zero, norm_mul, norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  exact abs_eq_zero.mp h1.symm

/-- **Theorem 5.8 (`\label{proper-fr-symmetry}`, Monterde 2023 Theorem 6, repaired)**: for a
connected finite simple graph `G` with at least `3` vertices and twins `u, v`, proper fractional
revival occurs between `u` and `v` if and only if `u` and `v` are strongly cospectral and either:
1. every `θ ∈ Φ⁺_{u, v}` has the form `(2μ + b √Δ) / 2` with `Even b` and `Δ = 1` or `Δ > 1`
   squarefree, and `gcd { |c(θ) - c(μ₁)| : θ ∈ Φ⁺_{u, v} } ∤ c(μ₁)` where `θ = μ + c(θ) √Δ`; or
2. there exist `a : ℤ` and squarefree `Δ > 1` with `a ≠ 2μ` such that every `θ ∈ Φ⁺_{u, v}` has
   the form `(a + b √Δ) / 2` for some `b : ℤ` (not necessarily even). -/
theorem hasProperFractionalRevival_iff_of_areTwins {u v : V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) (htwin : AreTwins G u v) :
    HasProperFractionalRevival G u v ↔
      G.AreStronglyCospectral u v ∧
        ((∃ Δ : ℕ, (Δ = 1 ∨ (1 < Δ ∧ Squarefree Δ)) ∧
            (∀ θ ∈ strongCospectralPlusSupport G u v,
              ∃ b : ℤ, Even b ∧
                θ = (2 * twinEigenvalue G u v + (b : ℝ) * Real.sqrt Δ) / 2) ∧
            ∀ μ₁ ∈ strongCospectralPlusSupport G u v, ∀ c : ℝ → ℤ,
              (∀ θ ∈ strongCospectralPlusSupport G u v,
                θ = twinEigenvalue G u v + (c θ : ℝ) * Real.sqrt Δ) →
              ¬ (((Finset.gcd (strongCospectralPlusSupport G u v)
                  fun θ ↦ (c θ - c μ₁).natAbs : ℕ) : ℤ) ∣ c μ₁)) ∨
         (∃ (a : ℤ) (Δ : ℕ), 1 < Δ ∧ Squarefree Δ ∧
            (a : ℝ) ≠ 2 * twinEigenvalue G u v ∧
            ∀ θ ∈ strongCospectralPlusSupport G u v,
              ∃ b : ℤ, θ = ((a : ℝ) + (b : ℝ) * Real.sqrt Δ) / 2)) := by
  constructor
  · intro hfr
    have hsc := areStronglyCospectral_of_areTwins_of_hasProperFractionalRevival htwin hfr
    refine ⟨hsc, ?_⟩
    obtain ⟨lam₁, hlam₁, lam₂, hlam₂, hne⟩ :=
      Finset.one_lt_card.mp (two_le_card_strongCospectralPlusSupport hconn hcard htwin hsc)
    obtain ⟨α, β, τ, hfr_at⟩ := hfr
    have hβ : β ≠ 0 := hfr_at.2
    have hτ : 0 < τ := hfr_at.1.2.1
    obtain ⟨p, q_j, k, hrat_all, _, _⟩ :=
      properFractionalRevival_time_and_angle htwin hfr_at hlam₁ hlam₂ hne
    obtain ⟨a, Δ, hΔ_case, hquad⟩ := exists_quadratic_of_forall_ratio_rat htwin hlam₁ hlam₂ hne
      (fun θ hθ ↦ ⟨(p θ : ℚ) / (q_j θ : ℚ), by push_cast; exact (hrat_all θ hθ).2.2.symm⟩)
    by_cases h_case1 : ∃ Δ : ℕ, (Δ = 1 ∨ (1 < Δ ∧ Squarefree Δ)) ∧
        ∀ θ ∈ strongCospectralPlusSupport G u v,
          ∃ b : ℤ, Even b ∧ θ = (2 * twinEigenvalue G u v + (b : ℝ) * Real.sqrt Δ) / 2
    · left
      obtain ⟨Δ, hΔ_case, hform1⟩ := h_case1
      refine ⟨Δ, hΔ_case, hform1, fun μ₁ hμ₁ c hc hdiv ↦ ?_⟩
      have halign := (hasFractionalRevivalBetweenAt_iff_forall_exp_eq htwin hsc hτ).mp
        ⟨α, β, hfr_at.1⟩
      have hstep (x : strongCospectralPlusSupport G u v) :
          ∃ n : ℤ, τ * Real.sqrt Δ * (c μ₁ - c x.1) = (n : ℝ) * (2 * Real.pi) := by
        obtain ⟨n, hn⟩ := exists_int_mul_two_pi_of_exp_I_mul_eq (halign μ₁ hμ₁ x.1 x.2)
        rw [hc μ₁ hμ₁, hc x.1 x.2] at hn; exact ⟨n, by linear_combination hn⟩
      choose n_sub hn_sub using hstep
      let n : ℝ → ℤ := fun θ ↦
        if hθ : θ ∈ strongCospectralPlusSupport G u v then n_sub ⟨θ, hθ⟩ else 0
      let g : ℕ := (strongCospectralPlusSupport G u v).gcd fun θ ↦ (c θ - c μ₁).natAbs
      have hg_bez : ∃ u_coeff : ℝ → ℤ,
          (g : ℤ) = ∑ θ ∈ strongCospectralPlusSupport G u v, u_coeff θ * (c μ₁ - c θ) := by
        have hlin : ∀ (S : Finset ℝ), ∃ u_coeff : ℝ → ℤ,
            ((S.gcd fun θ ↦ (c θ - c μ₁).natAbs : ℕ) : ℤ) =
              ∑ θ ∈ S, u_coeff θ * (c μ₁ - c θ) := by
          intro S; induction S using Finset.induction_on with
          | empty => exact ⟨fun _ ↦ 0, by simp⟩
          | @insert x s hx ih =>
            obtain ⟨u_s, hu_s⟩ := ih
            let d₁ : ℕ := (c x - c μ₁).natAbs
            let d₂ : ℕ := s.gcd fun θ ↦ (c θ - c μ₁).natAbs
            rw [show (((insert x s).gcd fun θ ↦ (c θ - c μ₁).natAbs : ℕ) : ℤ) =
              (Nat.gcd d₁ d₂ : ℤ) by rw [Finset.gcd_insert]; rfl, Nat.gcd_eq_gcd_ab d₁ d₂]
            obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℤ, (d₁ : ℤ) = s₁ * (c μ₁ - c x) := by
              rcases le_total 0 (c x - c μ₁) with hnonneg | hneg
              · exact ⟨-1, by rw [Int.ofNat_natAbs_of_nonneg hnonneg]; ring⟩
              · exact ⟨1, by rw [Int.ofNat_natAbs_of_nonpos hneg]; ring⟩
            refine ⟨fun θ ↦ if θ = x then Nat.gcdA d₁ d₂ * s₁ else Nat.gcdB d₁ d₂ * u_s θ, ?_⟩
            rw [Finset.sum_insert hx]; simp only [↓reduceIte]
            have hrest : ∑ θ ∈ s,
                (if θ = x then Nat.gcdA d₁ d₂ * s₁ else Nat.gcdB d₁ d₂ * u_s θ) *
                  (c μ₁ - c θ) = ∑ θ ∈ s, Nat.gcdB d₁ d₂ * (u_s θ * (c μ₁ - c θ)) :=
              Finset.sum_congr rfl fun θ hθ ↦ by
                have hne_x : θ ≠ x := by rintro rfl; exact hx hθ
                rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne_x)]; ring
            rw [hrest, ← Finset.mul_sum, ← hu_s, hs₁]; ring
        exact hlin (strongCospectralPlusSupport G u v)
      obtain ⟨u_coeff, hu_coeff⟩ := hg_bez
      obtain ⟨k_d, hk_d⟩ := hdiv
      let K_int : ℤ := k_d * ∑ θ ∈ strongCospectralPlusSupport G u v, u_coeff θ * n θ
      have hτ_mul : τ * (μ₁ - twinEigenvalue G u v) = (K_int : ℝ) * (2 * Real.pi) := by
        have h1 : τ * Real.sqrt Δ * (g : ℝ) =
            (∑ θ ∈ strongCospectralPlusSupport G u v, (u_coeff θ : ℝ) * (n θ : ℝ)) *
              (2 * Real.pi) := by
          have hu_R := congrArg (Int.cast : ℤ → ℝ) hu_coeff
          push_cast at hu_R; rw [hu_R, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun θ hθ ↦ ?_
          have hstep_θ : τ * Real.sqrt Δ * ((c μ₁ : ℝ) - (c θ : ℝ)) =
              (n θ : ℝ) * (2 * Real.pi) := by
            simp only [n, hθ, ↓reduceDIte]; exact_mod_cast hn_sub ⟨θ, hθ⟩
          linear_combination (u_coeff θ : ℝ) * hstep_θ
        rw [hc μ₁ hμ₁, show c μ₁ = (g : ℤ) * k_d from hk_d]
        dsimp [K_int]; push_cast
        have hsub_μ : twinEigenvalue G u v + ((g : ℝ) * (k_d : ℝ)) * Real.sqrt Δ -
            twinEigenvalue G u v = (k_d : ℝ) * ((g : ℝ) * Real.sqrt Δ) := by ring
        rw [hsub_μ]; linear_combination (k_d : ℝ) * h1
      have hcs := quantumWalk_apply_eq_cos_sin_of_areTwins htwin hsc (fun θ hθ ↦ halign θ hθ μ₁ hμ₁)
      dsimp only at hcs
      rw [hfr_at.1.2.2.2.1,
        show τ * (μ₁ - twinEigenvalue G u v) / 2 = (K_int : ℝ) * Real.pi by rw [hτ_mul]; ring,
        Real.sin_int_mul_pi] at hcs
      exact hβ (by simp [hcs.2])
    · right
      rcases hΔ_case with rfl | ⟨hgt, hsf⟩
      · exfalso; apply h_case1
        obtain ⟨μ₀, hμ₀⟩ := twinEigenvalue_int_cast (G := G) u v
        refine ⟨1, Or.inl rfl, fun θ hθ ↦ ?_⟩
        obtain ⟨b, hb⟩ := hquad θ hθ
        have hint_θ :=
          isIntegral_of_mem_eigenvalueSupport G (mem_eigenvalueSupport_of_mem_plus htwin hθ)
        have hq : θ = (((a + b : ℤ) : ℚ) / 2 : ℚ) := by push_cast; simp [hb]
        rw [hq] at hint_θ
        obtain ⟨m, hm⟩ := rat_isIntegral_iff_exists_int.mp hint_θ
        exact ⟨2 * (m - μ₀), ⟨m - μ₀, by ring⟩, by rw [hq, hm, hμ₀]; simp; ring⟩
      · have ha_ne : (a : ℝ) ≠ 2 * twinEigenvalue G u v := fun ha_eq ↦ by
          apply h_case1
          obtain ⟨μ₀, hμ₀⟩ := twinEigenvalue_int_cast (G := G) u v
          have ha_int : a = 2 * μ₀ := by
            exact_mod_cast (by rw [ha_eq, hμ₀]; push_cast; ring : (a : ℝ) = ((2 * μ₀ : ℤ) : ℝ))
          refine ⟨Δ, Or.inr ⟨hgt, hsf⟩, fun θ hθ ↦ ?_⟩
          obtain ⟨b, hb_eq⟩ := hquad θ hθ
          have hint_θ :=
            isIntegral_of_mem_eigenvalueSupport G (mem_eigenvalueSupport_of_mem_plus htwin hθ)
          exact ⟨b, even_of_isIntegral_quadratic_two_mul hint_θ (by omega) hsf
            (by rw [← ha_int]; exact hb_eq), by rw [← ha_eq]; exact hb_eq⟩
        exact ⟨a, Δ, hgt, hsf, ha_ne, hquad⟩
  · rintro ⟨hsc, hcase⟩
    obtain ⟨lam₁, hlam₁, lam₂, hlam₂, hne⟩ :=
      Finset.one_lt_card.mp (two_le_card_strongCospectralPlusSupport hconn hcard htwin hsc)
    rcases hcase with ⟨Δ, hΔ_case, hform, hgcd⟩ | ⟨a, Δ, hgt, hsf, ha_ne, hform⟩
    · have hΔ_pos : 0 < Δ := by rcases hΔ_case with rfl | ⟨hgt, _⟩ <;> omega
      have hsqrt_ne : Real.sqrt Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hΔ_pos))
      choose b_sub hb_sub using fun x : strongCospectralPlusSupport G u v ↦ hform x.1 x.2
      let b : ℝ → ℤ := fun θ ↦
        if hθ : θ ∈ strongCospectralPlusSupport G u v then b_sub ⟨θ, hθ⟩ else 0
      let c : ℝ → ℤ := fun θ ↦ b θ / 2
      have hc_eq {θ : ℝ} (hθ : θ ∈ strongCospectralPlusSupport G u v) :
          θ = twinEigenvalue G u v + (c θ : ℝ) * Real.sqrt Δ := by
        obtain ⟨k, hk⟩ : Even (b_sub ⟨θ, hθ⟩) := (hb_sub ⟨θ, hθ⟩).1
        have h := (hb_sub ⟨θ, hθ⟩).2
        change θ = _ at h
        have hck : c θ = k := by simp only [c, b, hθ, ↓reduceDIte]; omega
        conv_lhs => rw [h]
        rw [hk]; have hckR : (c θ : ℝ) = (k : ℝ) := by exact_mod_cast hck
        rw [hckR]; push_cast; ring
      let g : ℕ := (strongCospectralPlusSupport G u v).gcd fun θ ↦ (c θ - c lam₁).natAbs
      have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦ by
        have hdvd := Finset.gcd_dvd (f := fun θ ↦ (c θ - c lam₁).natAbs) hlam₂
        change g ∣ (c lam₂ - c lam₁).natAbs at hdvd
        rw [hg0, Nat.zero_dvd, Int.natAbs_eq_zero, sub_eq_zero] at hdvd
        have h1 := hc_eq hlam₁; have h2 := hc_eq hlam₂; rw [hdvd] at h2
        exact hne (h1.trans h2.symm)
      have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      let τ : ℝ := 2 * Real.pi / ((g : ℝ) * Real.sqrt Δ)
      have halign : ∀ θ ∈ strongCospectralPlusSupport G u v,
          Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) =
            Complex.exp (Complex.I * (τ : ℂ) * (lam₁ : ℂ)) := fun θ hθ ↦ by
        obtain ⟨m, hm⟩ : (g : ℤ) ∣ c lam₁ - c θ :=
          (dvd_sub (dvd_zero _) (Int.ofNat_dvd_left.mpr
            (Finset.gcd_dvd (f := fun η ↦ (c η - c lam₁).natAbs) hθ))).imp fun m hm ↦ by linarith
        have hdiff : θ - lam₁ = (-m : ℤ) * ((g : ℝ) * Real.sqrt Δ) := by
          rw [hc_eq hlam₁, hc_eq hθ]
          have hm_R : (c lam₁ : ℝ) - (c θ : ℝ) = (g : ℝ) * (m : ℝ) := by exact_mod_cast hm
          push_cast; linear_combination -Real.sqrt Δ * hm_R
        refine exp_I_mul_eq_of_sub_eq_int_mul_two_pi (k := -m) ?_
        dsimp [τ]; rw [hdiff]; field_simp [hg_ne, hsqrt_ne]
      obtain ⟨α, β, hfr_at⟩ :=
        hasProperFractionalRevivalAt_of_aligned htwin hsc (by positivity) halign
        (fun hsin0 ↦ by
          obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin0
          have hγ_val : τ * (lam₁ - twinEigenvalue G u v) / 2 =
              ((c lam₁ : ℝ) / (g : ℝ)) * Real.pi := by
            dsimp [τ]; conv_lhs => rw [hc_eq hlam₁]
            rw [add_sub_cancel_left]; field_simp [hg_ne, hsqrt_ne]
          rw [hγ_val] at hm
          have h1 : (c lam₁ : ℝ) = (m : ℝ) * (g : ℝ) :=
            (div_eq_iff hg_ne).mp (mul_right_cancel₀ Real.pi_ne_zero hm.symm)
          exact hgcd lam₁ hlam₁ c (fun θ hθ ↦ hc_eq hθ)
            ⟨m, by exact_mod_cast (by linarith : (c lam₁ : ℝ) = (g : ℝ) * (m : ℝ))⟩)
      exact ⟨α, β, τ, hfr_at⟩
    · have hΔ_pos : 0 < Δ := by omega
      have hsqrt_ne : Real.sqrt Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hΔ_pos))
      choose b_sub hb_sub using fun x : strongCospectralPlusSupport G u v ↦ hform x.1 x.2
      let b : ℝ → ℤ := fun θ ↦
        if hθ : θ ∈ strongCospectralPlusSupport G u v then b_sub ⟨θ, hθ⟩ else 0
      have hb_eq {θ : ℝ} (hθ : θ ∈ strongCospectralPlusSupport G u v) :
          θ = ((a : ℝ) + ((b θ : ℤ) : ℝ) * Real.sqrt Δ) / 2 := by
        simp only [b, hθ, ↓reduceDIte]; exact hb_sub ⟨θ, hθ⟩
      let τ : ℝ := 2 * Real.pi / Real.sqrt Δ
      have halign : ∀ θ ∈ strongCospectralPlusSupport G u v,
          Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) =
            Complex.exp (Complex.I * (τ : ℂ) * (lam₁ : ℂ)) := fun θ hθ ↦ by
        have heven_diff : Even (b θ - b lam₁) := by
          have hp₁ := even_iff_even_of_isIntegral_quadratic
            (isIntegral_of_mem_eigenvalueSupport G (mem_eigenvalueSupport_of_mem_plus htwin hθ))
            hΔ_pos hsf (hb_eq hθ)
          have hp₂ := even_iff_even_of_isIntegral_quadratic
            (isIntegral_of_mem_eigenvalueSupport G (mem_eigenvalueSupport_of_mem_plus htwin hlam₁))
            hΔ_pos hsf (hb_eq hlam₁)
          by_cases hmod : Δ % 4 = 1
          · have hiff : Even (b θ) ↔ Even (b lam₁) := (hp₁.1 hmod).symm.trans (hp₂.1 hmod)
            rcases Int.even_or_odd (b θ) with h1e | h1o
            · exact h1e.sub (hiff.mp h1e)
            · rcases Int.even_or_odd (b lam₁) with h2e | h2o
              · exact absurd (hiff.mpr h2e) (Int.not_even_iff_odd.mpr h1o)
              · exact h1o.sub_odd h2o
          · exact (hp₁.2 hmod).2.sub (hp₂.2 hmod).2
        obtain ⟨k, hk⟩ := heven_diff
        have hdiff : θ - lam₁ = (k : ℝ) * Real.sqrt Δ := by
          rw [hb_eq hθ, hb_eq hlam₁]
          have hbk : (b θ : ℝ) - (b lam₁ : ℝ) = 2 * (k : ℝ) := by
            exact_mod_cast (by linarith : b θ - b lam₁ = 2 * k)
          linear_combination (Real.sqrt Δ / 2) * hbk
        refine exp_I_mul_eq_of_sub_eq_int_mul_two_pi (k := k) ?_
        dsimp [τ]; rw [hdiff]; field_simp [hsqrt_ne]
      obtain ⟨α, β, hfr_at⟩ :=
        hasProperFractionalRevivalAt_of_aligned htwin hsc (by positivity) halign
        (fun hsin0 ↦ by
          obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin0
          obtain ⟨μ₀, hμ₀⟩ := twinEigenvalue_int_cast (G := G) u v
          have ha_ne_int : a - 2 * μ₀ ≠ 0 := fun h0 ↦ ha_ne (by
            have h1 : (a : ℝ) = ((2 * μ₀ : ℤ) : ℝ) := by exact_mod_cast (sub_eq_zero.mp h0)
            rw [h1, hμ₀]; push_cast; ring)
          have hγ_val : τ * (lam₁ - twinEigenvalue G u v) / 2 =
              (((a - 2 * μ₀ : ℤ) : ℝ) / (2 * Real.sqrt Δ) + ((b lam₁ : ℤ) : ℝ) / 2) * Real.pi := by
            dsimp [τ]; conv_lhs => rw [hb_eq hlam₁]
            rw [hμ₀]; push_cast; field_simp [hsqrt_ne]; ring
          rw [hγ_val] at hm
          have h1 : ((a - 2 * μ₀ : ℤ) : ℝ) / (2 * Real.sqrt Δ) + ((b lam₁ : ℤ) : ℝ) / 2 = (m : ℝ) :=
            mul_right_cancel₀ Real.pi_ne_zero hm.symm
          have h2 : ((a - 2 * μ₀ : ℤ) : ℝ) =
              ((m : ℝ) - ((b lam₁ : ℤ) : ℝ) / 2) * (2 * Real.sqrt Δ) :=
            (div_eq_iff (mul_ne_zero two_ne_zero hsqrt_ne)).mp (by linarith)
          have hrat_eq : ((a - 2 * μ₀ : ℤ) : ℝ) = ((2 * m - b lam₁ : ℤ) : ℝ) * Real.sqrt Δ := by
            push_cast at h2 ⊢; linarith
          have hsq_eq : (2 * m - b lam₁) ^ 2 * (Δ : ℤ) = (a - 2 * μ₀) ^ 2 := by
            have hsq_R := congrArg (· ^ 2) hrat_eq
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)] at hsq_R
            exact_mod_cast (by simpa using hsq_R.symm :
              ((2 * m - b lam₁ : ℤ) : ℝ) ^ 2 * ((Δ : ℤ) : ℝ) = ((a - 2 * μ₀ : ℤ) : ℝ) ^ 2)
          have hΔ1 := one_eq_squarefree_of_sq_mul_eq_sq ha_ne_int hsf hsq_eq
          omega)
      exact ⟨α, β, τ, hfr_at⟩

end TwinProperFRSymmetry

/-! ### 3. Theorem 5.11 and Corollary 5.12: Twin Periodicity Characterization -/

section TwinPeriodicitySymmetry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Theorem 5.11 (`\label{periodic-symmetry}`, Monterde 2023 Theorem 8)**: if `u` and `v` are
twins in `G` admitting fractional revival, then `u` and `v` are periodic if and only if all
elements of `Φ⁺_{u, v}` have the form `(2μ + b_j √Δ) / 2` where `b_j` is even and either `Δ = 1`
or `Δ > 1` is squarefree. -/
theorem isPeriodicAt_iff_of_areTwins_of_hasFractionalRevival {u v : V}
    (htwin : AreTwins G u v) (_hfr : HasFractionalRevival G u v) :
    (∃ τ : ℝ, G.IsPeriodicAt u τ ∧ G.IsPeriodicAt v τ) ↔
      ∃ Δ : ℕ, (Δ = 1 ∨ (1 < Δ ∧ Squarefree Δ)) ∧
        ∀ θ ∈ strongCospectralPlusSupport G u v,
          ∃ b : ℤ, Even b ∧
            θ = (2 * twinEigenvalue G u v + (b : ℝ) * Real.sqrt Δ) / 2 := by
  constructor
  · rintro ⟨τ, hper_u, _⟩
    have hμ_mem := twinEigenvalue_mem_eigenvalueSupport htwin
    by_cases hemp : (strongCospectralPlusSupport G u v).Nonempty
    · obtain ⟨lam₁, hlam₁⟩ := hemp
      exact exists_quadratic_centered_of_forall_ratio_rat htwin hlam₁ fun θ hθ ↦
        hper_u.ratio_mem_range_ratCast (mem_eigenvalueSupport_of_mem_plus htwin hθ) hμ_mem
          (mem_eigenvalueSupport_of_mem_plus htwin hlam₁) hμ_mem
          (mem_strongCospectralPlusSupport_ne_twinEigenvalue htwin hlam₁)
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact ⟨1, Or.inl rfl, fun θ hθ ↦ by rw [hemp] at hθ; simp at hθ⟩
  · rintro ⟨Δ, hΔ_case, hform⟩
    have hΔ_pos : 0 < Δ := by rcases hΔ_case with rfl | ⟨hgt, _⟩ <;> omega
    have hsf : Squarefree Δ := by
      rcases hΔ_case with rfl | ⟨_, hsf⟩
      · exact squarefree_one
      · exact hsf
    obtain ⟨μ₀, hμ₀⟩ := twinEigenvalue_int_cast (G := G) u v
    obtain ⟨τ, _, hper_u⟩ := isPeriodicAt_of_quadratic_support
      ⟨2 * μ₀, Δ, hΔ_pos, hsf, fun θ hθ ↦ by
        by_cases hθμ : θ = twinEigenvalue G u v
        · exact ⟨0, fun _ ↦ Even.zero, by rw [hθμ, hμ₀]; push_cast; ring⟩
        · obtain ⟨b, hb_even, hb_eq⟩ := hform θ (by
            rw [strongCospectralPlusSupport_eq_erase_of_areTwins htwin, Finset.mem_erase]
            exact ⟨hθμ, hθ⟩)
          exact ⟨b, fun _ ↦ hb_even, by rw [hb_eq, hμ₀]; push_cast; ring⟩⟩
    exact ⟨τ, hper_u, (isPeriodicAt_iff_of_areTwins htwin τ).mp hper_u⟩

/-- **Corollary 5.12 (Monterde 2023 Corollary 8, repaired)**: if `u` and `v` are twins in `G`
admitting fractional revival and **every** element in `Φ⁺_{u, v}` is an integer, then `u` and `v`
are periodic. -/
theorem isPeriodicAt_of_strongCospectralPlusSupport_subset_int {u v : V}
    (htwin : AreTwins G u v) (hfr : HasFractionalRevival G u v)
    (hint : ∀ θ ∈ strongCospectralPlusSupport G u v, ∃ m : ℤ, θ = (m : ℝ)) :
    ∃ τ : ℝ, G.IsPeriodicAt u τ ∧ G.IsPeriodicAt v τ := by
  rw [isPeriodicAt_iff_of_areTwins_of_hasFractionalRevival htwin hfr]
  obtain ⟨μ₀, hμ₀⟩ := twinEigenvalue_int_cast (G := G) u v
  refine ⟨1, Or.inl rfl, fun θ hθ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := hint θ hθ
  refine ⟨2 * (m - μ₀), ⟨m - μ₀, by ring⟩, ?_⟩
  rw [hμ₀, Nat.cast_one, Real.sqrt_one]; push_cast; ring

/-- **Godsil's ratio condition (`main.tex` line 1005)**: if a vertex `u` is periodic in `G` and
`|Φ_u| ≥ 2`, then there exist `a : ℤ` and `Δ : ℕ` (`Δ = 1` or `1 < Δ` squarefree) such that every
`θ ∈ G.eigenvalueSupport u` has the quadratic algebraic-integer form `(a + b √Δ) / 2` with
`b : ℤ`. -/
theorem exists_quadratic_of_isPeriodicAt {u : V} {τ : ℝ}
    (hper : G.IsPeriodicAt u τ) (hcard : 2 ≤ (G.eigenvalueSupport u).card) :
    ∃ (a : ℤ) (Δ : ℕ), (Δ = 1 ∨ (1 < Δ ∧ Squarefree Δ)) ∧
      ∀ θ ∈ G.eigenvalueSupport u, ∃ b : ℤ, θ = ((a : ℝ) + (b : ℝ) * Real.sqrt Δ) / 2 := by
  obtain ⟨lam₁, hlam₁, lam₂, hlam₂, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (G.eigenvalueSupport u).card)
  refine exists_quadratic_of_forall_ratio_rat_on (G.eigenvalueSupport u) (Finset.Subset.refl _)
    (exists_galois_orbit_in_eigenvalueSupport (G := G) u) hlam₁ hlam₂ hne fun θ hθ ↦ ?_
  have hrat := hper.ratio_mem_range_ratCast hθ hlam₁ hlam₂ hlam₁ hne.symm
  convert hrat using 1
  field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]
  ring

end TwinPeriodicitySymmetry

end Papers.arxiv_2605_00518
