module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilin Jiang, Jeck Lim, Skand Parvatikar,
   "Unbalancing unit vectors", arXiv:2609.31389, https://arxiv.org/abs/2609.31389. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_31389.LowerBound

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice
import all Papers.arxiv_2609_31389.LowerBound
import Papers.arxiv_2609_31389.Rigidity

/-!
# Equality Characterization, Ambrus–Nietert Corollary, and Section 4 Benchmark

This module formalizes the complete characterization of equality cases for the unbalancing bound
(Theorem 3), the Ambrus–Nietert conjecture value `C(ℝ^d, d + 1) = √(d + 2)`, the strict
inequality `C(ℝ^d, n) > √(2n - d)` for `n > 3d/2`, and the Section 4 six-vector benchmark in
`ℝ^3` under standard Lean axioms for Zilin Jiang, Jeck Lim, and Skand Parvatikar,
*Unbalancing unit vectors* (`arXiv:2609.31389`).

## Main declarations

* `exists_switching_isExtremalDecompositionConfig`: Theorem 3, showing that any `n ≥ d` unit
  vectors in `ℝ^d` whose `±1` signed
  sums all have norm at most `√(2n - d)` form an extremal orthogonal decomposition configuration
  after sign switching.
* `Papers.arxiv_2609_31389.unbalancingConst_euclidean_succ`: resolution of the Ambrus–Nietert
  conjecture `C(ℝ^d, d + 1) = √(d + 2)` for every `d ≥ 2`.
* `Papers.arxiv_2609_31389.two_mul_le_three_mul_of_isExtremalDecompositionConfig`: necessary
  dimension constraint `2n ≤ 3d` for any extremal decomposition configuration.
* `Papers.arxiv_2609_31389.strict_unbalancingConst_euclidean_of_three_mul_lt_two_mul`: strict
  inequality `√(2n - d) < C(ℝ^d, n)` whenever `1 ≤ d` and `3d < 2n`.
* `Papers.arxiv_2609_31389.sixVectorsR3`,
  `Papers.arxiv_2609_31389.six_vectors_R3_max_signed_sum_sq_eq_ten`: concrete Section 4
  verification for `(1, ±1, 0)/√2`, `(1, 0, ±1)/√2`, `(0, 1, ±1)/√2` in `ℝ^3`.

## Source correspondence

* `vaaler.tex`, `\label{thm:equalities}` (Theorem 3,
  lines 127–133, 363–401): `exists_switching_isExtremalDecompositionConfig`.
* `vaaler.tex`, lines 92–97: `unbalancingConst_euclidean_succ`.
* `vaaler.tex`, lines 405–408:
  `two_mul_le_three_mul_of_isExtremalDecompositionConfig`,
  `strict_unbalancingConst_euclidean_of_three_mul_lt_two_mul`.
* `vaaler.tex`, line 415: `sixVectorsR3`,
  `six_vectors_R3_max_signed_sum_sq_eq_ten`.
-/

public section

open Filter Matrix MeasureTheory Set Submodule WithLp
open scoped InnerProductSpace

namespace Papers.arxiv_2609_31389

/-! ### Spectral and support-component helpers for equality configurations -/

/-- Step 1 of Theorem 3: if `n ≥ d` unit vectors in `ℝ^d` satisfy the `√(2n - d)` upper bound on
all `±1` signed sums, then their linear span has dimension `d` and equals `⊤`. -/
private theorem finrank_span_eq_of_unbalancing_le
    {d n : ℕ} (hdn : d ≤ n)
    {v : Fin n → EuclideanSpace ℝ (Fin d)} (hv : ∀ i, ‖v i‖ = 1)
    (hle : ∀ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
      ‖∑ i, ε i • v i‖ ≤ Real.sqrt (2 * (n : ℝ) - (d : ℝ))) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = d ∧
      Submodule.span ℝ (Set.range v) = ⊤ := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range v)
  have hle_d : Module.finrank ℝ S ≤ d := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le S
  have hfin_eq : Module.finrank ℝ S = d := by
    by_contra hne
    have hlt : Module.finrank ℝ S < d := lt_of_le_of_ne hle_d hne
    let w : Fin n → S := fun i ↦ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hw : ∀ i, ‖w i‖ = 1 := fun i ↦ hv i
    have hdim_le : Module.finrank ℝ S ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      omega
    obtain ⟨ε, hε, hge⟩ := exists_signs_norm_sum_ge_sq hdim_le hw
    rw [Fintype.card_fin] at hge
    have hsum_eq : ‖∑ i, ε i • w i‖ = ‖∑ i, ε i • v i‖ := by
      change ‖((∑ i, ε i • w i : S) : EuclideanSpace ℝ (Fin d))‖ = _
      simp [w]
    have hnonneg : 0 ≤ 2 * (n : ℝ) - (d : ℝ) := by
      have : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdn
      linarith
    have hupper : ‖∑ i, ε i • v i‖ ^ 2 ≤ 2 * (n : ℝ) - (d : ℝ) := by
      calc
        ‖∑ i, ε i • v i‖ ^ 2 ≤ Real.sqrt (2 * (n : ℝ) - (d : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hle ε hε) 2
        _ = 2 * (n : ℝ) - (d : ℝ) := Real.sq_sqrt hnonneg
    have hlt_real : (Module.finrank ℝ S : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hlt
    rw [hsum_eq] at hge
    linarith
  refine ⟨hfin_eq, Submodule.eq_top_of_finrank_eq ?_⟩
  simpa [finrank_euclideanSpace_fin] using hfin_eq

/-- Step 2 of Theorem 3: for `M = Matrix.gram ℝ v - 1` and `m = n - d`, `M` is bounded by `m` on
`signCube (Fin n)`, has `posEigenvalueSum M = m`, has `-1`-eigenspace dimension `m`, and every
strictly negative eigenvalue of `M` equals `-1`. -/
private theorem spectral_props_of_gram_sub_one
    {d n : ℕ} (hdn : d ≤ n)
    {v : Fin n → EuclideanSpace ℝ (Fin d)} (hv : ∀ i, ‖v i‖ = 1)
    (hle : ∀ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
      ‖∑ i, ε i • v i‖ ≤ Real.sqrt (2 * (n : ℝ) - (d : ℝ))) :
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.gram ℝ v - 1
    (∀ ε ∈ signCube (Fin n), ε.ofLp ⬝ᵥ (M *ᵥ ε.ofLp) ≤ ((n - d : ℕ) : ℝ)) ∧
      posEigenvalueSum M = ((n - d : ℕ) : ℝ) ∧
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin M) (-1)) = n - d ∧
      M.charpoly.rootMultiplicity (-1) = n - d ∧
      ∀ μ : ℝ, μ < 0 → Module.End.HasEigenvalue (Matrix.toEuclideanLin M) μ → μ = -1 := by
  intro M
  have hMsym : M.IsSymm := isSymm_gram_sub_one v
  have hMhol : ∀ i, M i i = 0 := fun i ↦ by simp [M, Matrix.gram_apply, hv i]
  have hspan := (finrank_span_eq_of_unbalancing_le hdn hv hle).1
  have hnonneg : 0 ≤ 2 * (n : ℝ) - (d : ℝ) := by
    have : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdn
    linarith
  have hM_sign_le : ∀ ε ∈ signCube (Fin n), ε.ofLp ⬝ᵥ (M *ᵥ ε.ofLp) ≤ ((n - d : ℕ) : ℝ) := by
    intro ε hε
    have hε_pm := mem_signCube_iff.mp hε
    have hsum_sq : ∑ i : Fin n, (ε.ofLp i) ^ 2 = (n : ℝ) := by
      simp [sq_ofLp_of_mem_signCube hε]
    have hupper : ‖∑ i, ε.ofLp i • v i‖ ^ 2 ≤ 2 * (n : ℝ) - (d : ℝ) := by
      calc
        ‖∑ i, ε.ofLp i • v i‖ ^ 2 ≤ Real.sqrt (2 * (n : ℝ) - (d : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hle ε.ofLp hε_pm) 2
        _ = 2 * (n : ℝ) - (d : ℝ) := Real.sq_sqrt hnonneg
    rw [dotProduct_gram_sub_one_mulVec, hsum_sq, Nat.cast_sub hdn]
    linarith
  have hdim_ge : n - d ≤
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin M) (-1)) := by
    have h := finrank_sub_finrank_span_le_finrank_eigenspace_gram_sub_one v
    simpa [Fintype.card_fin, hspan] using h
  have hdim_le_pos :
      (Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin M) (-1)) : ℝ) ≤
        posEigenvalueSum M :=
    finrank_eigenspace_neg_one_le_posEigenvalueSum hMsym hMhol
  obtain ⟨ε₀, hε₀, hpos_le⟩ :=
    exists_mem_signCube_dotProduct_mulVec_ge_posEigenvalueSum hMsym hMhol
  have hpos_eq : posEigenvalueSum M = ((n - d : ℕ) : ℝ) := by
    have h1 : ((n - d : ℕ) : ℝ) ≤
        (Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin M) (-1)) : ℝ) :=
      Nat.cast_le.mpr hdim_ge
    have h2 : posEigenvalueSum M ≤ ((n - d : ℕ) : ℝ) :=
      hpos_le.trans (hM_sign_le ε₀ hε₀)
    linarith
  have hdim_eq :
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin M) (-1)) = n - d := by
    have h1 : ((n - d : ℕ) : ℝ) ≤
        (Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin M) (-1)) : ℝ) :=
      Nat.cast_le.mpr hdim_ge
    have h2 :
        (Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin M) (-1)) : ℝ) ≤
          ((n - d : ℕ) : ℝ) :=
      hpos_eq ▸ hdim_le_pos
    exact Nat.cast_injective (le_antisymm h2 h1)
  have hmult_eq : M.charpoly.rootMultiplicity (-1) = n - d := by
    rw [← finrank_eigenspace_toEuclideanLin_eq_rootMultiplicity hMsym (-1), hdim_eq]
  have hneg : ∀ μ : ℝ, μ < 0 →
      Module.End.HasEigenvalue (Matrix.toEuclideanLin M) μ → μ = -1 := by
    let hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hMsym
    set eig : Fin n → ℝ := hMH.eigenvalues
    have htr : ∑ i : Fin n, eig i = 0 := by
      have h1 := hMH.trace_eq_sum_eigenvalues
      simp only [Matrix.trace, Matrix.diag_apply, hMhol, Finset.sum_const_zero,
        RCLike.ofReal_real_eq_id] at h1
      exact h1.symm
    let Spos := Finset.univ.filter fun i : Fin n ↦ 0 < eig i
    let Sneg := Finset.univ.filter fun i : Fin n ↦ eig i < 0
    let Sm1 := Finset.univ.filter fun i : Fin n ↦ eig i = -1
    have hsum_pos : ∑ i ∈ Spos, eig i = ((n - d : ℕ) : ℝ) := by
      rw [← posEigenvalueSum_eq_sum_eigenvalues hMsym, hpos_eq]
    have hsum_all : ∑ i : Fin n, eig i =
        ∑ i ∈ Spos, eig i + ∑ i ∈ Sneg, eig i := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i ↦ 0 < eig i)]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ.filter fun i ↦ ¬ 0 < eig i) (p := fun i ↦ eig i < 0)]
      have hmid : ∑ i ∈ (Finset.univ.filter fun i ↦ ¬ 0 < eig i).filter
          (fun i ↦ ¬ eig i < 0), eig i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        linarith
      rw [hmid, add_zero]
      congr 1
      ext i
      simp only [Sneg, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith, h⟩⟩
    have hsum_neg : ∑ i ∈ Sneg, (-eig i) = ((n - d : ℕ) : ℝ) := by
      rw [Finset.sum_neg_distrib]
      linarith
    have hsub : Sm1 ⊆ Sneg := fun i hi ↦ by
      simp only [Sm1, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      linarith
    have hcard_m1 : (Sm1.card : ℝ) = ((n - d : ℕ) : ℝ) := by
      have hcard := finrank_eigenspace_toEuclideanLin_eq_card_filter hMsym (-1)
      rw [hdim_eq] at hcard
      change n - d = Sm1.card at hcard
      exact_mod_cast hcard.symm
    have hsum_m1 : ∑ i ∈ Sm1, (-eig i) = ((n - d : ℕ) : ℝ) := by
      calc
        ∑ i ∈ Sm1, (-eig i) = ∑ _ ∈ Sm1, (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hei : eig i = -1 := (Finset.mem_filter.mp hi).2
            simp [hei]
        _ = (Sm1.card : ℝ) := by simp
        _ = ((n - d : ℕ) : ℝ) := hcard_m1
    have hdiff_zero : ∑ i ∈ Sneg \ Sm1, (-eig i) = 0 := by
      have hsplit := Finset.sum_sdiff hsub (f := fun i ↦ -eig i)
      linarith
    intro μ hμ_lt hμ_eig
    obtain ⟨i, hi_eq⟩ := (hasEigenvalue_toEuclideanLin_iff_exists_eigenvalues hMsym).mp hμ_eig
    have hi_neg : i ∈ Sneg := by
      simp only [Sneg, Finset.mem_filter, Finset.mem_univ, true_and, eig]
      linarith
    by_contra hne_m1
    have hi_diff : i ∈ Sneg \ Sm1 := by
      rw [Finset.mem_sdiff]
      refine ⟨hi_neg, fun hm1 ↦ hne_m1 ?_⟩
      simp only [Sm1, Finset.mem_filter, Finset.mem_univ, true_and, eig] at hm1
      linarith
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ by
      simp only [Sneg, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      linarith).mp hdiff_zero i hi_diff
    simp only [eig] at hterm_zero
    linarith
  exact ⟨hM_sign_le, hpos_eq, hdim_eq, hmult_eq, hneg⟩

/-- Steps 3 and 4 (Claim) of Theorem 3: using the extremal trinary measure `μ` on
`tritCube (Fin n) ∩ im(posPart hMsym)` (Lemmas 5, 7, 8), the diagonal `q i := (posPart hMsym) i i`
satisfies `0 ≤ q i`, `absMatrix M *ᵥ q ≤ q`, and `(∃ j, M i j ≠ 0) → 0 < q i`. -/
private theorem absMatrix_mulVec_diag_posPart_le_and_pos
    {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hMsym : M.IsSymm) (hMhol : ∀ i, M i i = 0)
    {m : ℕ} (hM_sign_le : ∀ ε ∈ signCube (Fin n), ε.ofLp ⬝ᵥ (M *ᵥ ε.ofLp) ≤ (m : ℝ))
    (hpos_sum : posEigenvalueSum M = (m : ℝ))
    (hneg : ∀ μ : ℝ, μ < 0 → Module.End.HasEigenvalue (Matrix.toEuclideanLin M) μ → μ = -1) :
    let q : Fin n → ℝ := fun i ↦ posPart hMsym i i
    (∀ i, 0 ≤ q i) ∧ absMatrix M *ᵥ q ≤ q ∧ ∀ i, (∃ j, M i j ≠ 0) → 0 < q i := by
  classical
  intro q
  let Q : Matrix (Fin n) (Fin n) ℝ := posPart hMsym
  let R : Matrix (Fin n) (Fin n) ℝ := negPart hMsym
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range (Matrix.toEuclideanLin Q)
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range (Matrix.toEuclideanLin R)
  have hQ_psd : Q.PosSemidef := posSemidef_posPart hMsym
  have hQ_tr : Q.trace = (m : ℝ) := (trace_posPart hMsym).trans hpos_sum
  have hR_mul_K : ∀ x ∈ K, R *ᵥ x.ofLp = 0 := by
    intro x hx
    have hmem := range_posPart_le_ker_negPart hMsym hx
    rw [LinearMap.mem_ker] at hmem
    simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hmem
  have hQ_le_tr : ∀ x ∈ unitCube (Fin n) ∩ (K : Set (EuclideanSpace ℝ (Fin n))),
      x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ Q.trace := by
    intro x hx
    have hMx_le : x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) ≤ (m : ℝ) :=
      dotProduct_mulVec_le_of_forall_mem_signCube hMhol hM_sign_le hx.1
    have hQx_eq : x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
      have hQR : Q + R = M := posPart_add_negPart hMsym
      rw [← hQR, Matrix.add_mulVec, dotProduct_add, hR_mul_K x hx.2, dotProduct_zero, add_zero]
    linarith
  obtain ⟨μ, hμ_prob, hμ_supp, hμ_mom, hμ_ae⟩ :=
    exists_probMeasure_tritCube_inter_of_posSemidef_le_trace hQ_psd hQ_le_tr
  have hμ_trit : μ.support ⊆ tritCube (Fin n) := hμ_supp.trans Set.inter_subset_left
  have hsupp_max : ∀ x ∈ μ.support,
      IsMaxOn (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp ⬝ᵥ (M *ᵥ y.ofLp))
        (unitCube (Fin n)) x := by
    have hsupp_Q := forall_mem_support_eq_of_ae_eq
      (by simp only [dotProduct, Matrix.mulVec]; fun_prop) hμ_ae
    intro x hx y hy
    have hQx : x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = (m : ℝ) := (hsupp_Q x hx).trans hQ_tr
    have hMx : x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) = (m : ℝ) := by
      have hQR : Q + R = M := posPart_add_negPart hMsym
      rw [← hQR, Matrix.add_mulVec, dotProduct_add, hR_mul_K x (hμ_supp hx).2,
        dotProduct_zero, add_zero, hQx]
    exact (dotProduct_mulVec_le_of_forall_mem_signCube hMhol hM_sign_le hy).trans_eq hMx.symm
  have hM_projK : M * projMatrix K = Q := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, toEuclideanLin_projMatrix]
    exact toEuclideanLin_comp_starProjection_range_posPart hMsym
  have hnegR_projL : -R = projMatrix L := by
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_projMatrix]
    exact toEuclideanLin_neg_negPart_eq_starProjection hMsym hneg
  have hKL : K ⟂ L :=
    Submodule.isOrtho_iff_inner_eq.mpr fun x hx y hy ↦
      range_posPart_ortho_range_negPart hMsym x hx y hy
  have hq_eq_projL : ∀ j : Fin n, q j = projMatrix L j j := fun j ↦ by
    have hdiag : (Q + R) j j = M j j := congrFun (congrFun (posPart_add_negPart hMsym) j) j
    simp only [Matrix.add_apply, hMhol j] at hdiag
    have hLjj : projMatrix L j j = -R j j := by
      simpa using congrFun (congrFun hnegR_projL.symm j) j
    dsimp only [q, Q]
    linarith
  have hq_le_zeroProb : ∀ j : Fin n,
      q j ≤ ∑ x ∈ (tritCubeFinset (Fin n)).filter (fun x ↦ x.ofLp j = 0), probWeight μ x := by
    intro j
    rw [sum_probWeight_filter_ofLp_eq_zero hμ_trit j, hμ_mom, hq_eq_projL j]
    linarith [projMatrix_diag_add_le_one hKL j]
  have hq_nn : ∀ i, 0 ≤ q i := fun _ ↦ hQ_psd.diag_nonneg
  have hq_le : absMatrix M *ᵥ q ≤ q := by
    intro i
    have hpoint : ∀ x ∈ tritCubeFinset (Fin n),
        probWeight μ x *
            (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ x.ofLp j = 0), |M i j|) ≤
          probWeight μ x * (x.ofLp i * (M *ᵥ x.ofLp) i) := by
      intro x _
      by_cases hx_supp : x ∈ μ.support
      · exact mul_le_mul_of_nonneg_left
          ((sum_abs_le_mul_mulVec_and_eq_zero_of_isMaxOn_unitCube hMsym hMhol
            (hμ_trit hx_supp) (hsupp_max x hx_supp)).1 i)
          (probWeight_nonneg μ x)
      · have hw0 : probWeight μ x = 0 :=
          le_antisymm (not_lt.mp fun hpos ↦ hx_supp
            ((probWeight_pos_iff_mem_support_of_support_subset_tritCube hμ_trit).mp hpos))
            (probWeight_nonneg μ x)
        rw [hw0, zero_mul, zero_mul]
    have hsum_le :
        (∑ x ∈ tritCubeFinset (Fin n), probWeight μ x *
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ x.ofLp j = 0), |M i j|) ≤
        ∑ x ∈ tritCubeFinset (Fin n), probWeight μ x * (x.ofLp i * (M *ᵥ x.ofLp) i) :=
      Finset.sum_le_sum hpoint
    have hlhs :
        (∑ x ∈ tritCubeFinset (Fin n), probWeight μ x *
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ x.ofLp j = 0), |M i j|) =
        ∑ j : Fin n, |M i j| *
          ∑ x ∈ (tritCubeFinset (Fin n)).filter (fun x ↦ x.ofLp j = 0), probWeight μ x := by
      simp_rw [Finset.sum_filter, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> ring
    have hrhs :
        (∑ x ∈ tritCubeFinset (Fin n), probWeight μ x * (x.ofLp i * (M *ᵥ x.ofLp) i)) = q i := by
      have hterm : ∀ x : EuclideanSpace ℝ (Fin n),
          probWeight μ x * (x.ofLp i * (M *ᵥ x.ofLp) i) =
            ∑ j : Fin n, M i j * (probWeight μ x * (x.ofLp i * x.ofLp j)) := fun x ↦ by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hmom_sum : ∀ j : Fin n,
          ∑ x ∈ tritCubeFinset (Fin n), probWeight μ x * (x.ofLp i * x.ofLp j) =
            projMatrix K j i := fun j ↦ by
        rw [← secondMomentMatrix_eq_sum_tritCubeFinset hμ_trit i j, hμ_mom,
          (isSymm_projMatrix K).apply j i]
      simp_rw [← Finset.mul_sum, hmom_sum]
      simpa [q, Q, Matrix.mul_apply] using congrFun (congrFun hM_projK i) i
    have habs_le : (absMatrix M *ᵥ q) i ≤
        ∑ j : Fin n, |M i j| *
          ∑ x ∈ (tritCubeFinset (Fin n)).filter (fun x ↦ x.ofLp j = 0), probWeight μ x := by
      simp only [Matrix.mulVec, dotProduct, absMatrix_apply]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hq_le_zeroProb j) (abs_nonneg _)
    linarith
  refine ⟨hq_nn, hq_le, fun i ⟨j, hij⟩ ↦ ?_⟩
  refine lt_of_le_of_ne (hq_nn i) fun hqi0 ↦ hij ?_
  let C : Set (Fin n) := {k | supportRel M i k}
  have hQ_C : ∀ k : C, Q k.1 k.1 = 0 := fun k ↦
    eq_zero_of_supportRel_of_absMatrix_mulVec_le hq_nn hq_le hqi0.symm k.2
  have hQ_sub : Q.submatrix (Subtype.val : C → Fin n) (Subtype.val : C → Fin n) = 0 :=
    posSemidef_submatrix_eq_zero_of_diag_eq_zero hQ_psd hQ_C
  have hM_sub_eq_R :
      M.submatrix (Subtype.val : C → Fin n) (Subtype.val : C → Fin n) =
        R.submatrix (Subtype.val : C → Fin n) (Subtype.val : C → Fin n) := by
    ext a b
    have hQR := congrFun (congrFun (posPart_add_negPart hMsym) a.1) b.1
    have hQab : Q a.1 b.1 = 0 := congrFun (congrFun hQ_sub a) b
    change Q a.1 b.1 + R a.1 b.1 = M a.1 b.1 at hQR
    rw [hQab, zero_add] at hQR
    exact hQR.symm
  have hnegR_sub_psd :
      (-(M.submatrix (Subtype.val : C → Fin n) (Subtype.val : C → Fin n))).PosSemidef := by
    rw [hM_sub_eq_R, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(isSymm_negPart hMsym).neg.submatrix _, fun x ↦ ?_⟩
    let z : Fin n → ℝ := Function.extend (Subtype.val : C → Fin n) x 0
    have hquad : star x ⬝ᵥ
        ((-(R.submatrix (Subtype.val : C → Fin n) (Subtype.val : C → Fin n))) *ᵥ x) =
        star z ⬝ᵥ ((-R) *ᵥ z) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, star_trivial]
      have hz_mem : ∀ a : C, z a.1 = x a := fun a ↦ Subtype.val_injective.extend_apply x 0 a
      have hz_nmem : ∀ k ∉ C, z k = 0 := fun k hk ↦
        Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hk (ha ▸ a.2)
      have houter : ∑ k : Fin n, z k * ∑ l : Fin n, (-R k l) * z l =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ∈ C),
            z k * ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ∈ C), (-R k l) * z l := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ∈ C))]
        have hzero1 : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ∉ C),
            z k * ∑ l : Fin n, (-R k l) * z l = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by rw [hz_nmem k (Finset.mem_filter.mp hk).2, zero_mul]
        rw [hzero1, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ∈ C))]
        have hzero2 : ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ∉ C), (-R k l) * z l = 0 :=
          Finset.sum_eq_zero fun l hl ↦ by rw [hz_nmem l (Finset.mem_filter.mp hl).2, mul_zero]
        rw [hzero2, add_zero]
      rw [houter]
      refine Finset.sum_bij (fun (a : C) _ ↦ a.1)
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
        (fun a₁ _ a₂ _ h ↦ Subtype.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
        fun a _ ↦ ?_
      rw [hz_mem a]
      congr 1
      refine Finset.sum_bij (fun (b : C) _ ↦ b.1)
        (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩)
        (fun b₁ _ b₂ _ h ↦ Subtype.ext h)
        (fun l hl ↦ ⟨⟨l, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, rfl⟩)
        fun b _ ↦ by rw [hz_mem b, Matrix.submatrix_apply]
    rw [hquad]
    exact (posSemidef_neg_negPart hMsym).dotProduct_mulVec_nonneg z
  have hM_sub_zero :
      M.submatrix (Subtype.val : C → Fin n) (Subtype.val : C → Fin n) = 0 :=
    eq_zero_of_neg_posSemidef_of_diag_eq_zero hnegR_sub_psd fun a ↦ hMhol a.1
  have hiC : i ∈ C := supportRel_refl M i
  have hjC : j ∈ C := supportRel_of_ne_zero hij
  exact congrFun (congrFun hM_sub_zero ⟨i, hiC⟩) ⟨j, hjC⟩

/-- Quadratic-form decomposition of a symmetric matrix along its `supportSetoid` connected
components. -/
private theorem dotProduct_mulVec_eq_sum_supportQuotient
    {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm) (x : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ x) =
      ∑ c : Quotient (supportSetoid hM),
        (fun a : {i : ι // Quotient.mk (supportSetoid hM) i = c} ↦ x a.1) ⬝ᵥ
          ((M.submatrix
            (Subtype.val : {i : ι // Quotient.mk (supportSetoid hM) i = c} → ι)
            (Subtype.val : {i : ι // Quotient.mk (supportSetoid hM) i = c} → ι)) *ᵥ
            (fun a : {i : ι // Quotient.mk (supportSetoid hM) i = c} ↦ x a.1)) := by
  classical
  simp only [dotProduct, Matrix.mulVec]
  rw [← Fintype.sum_fiberwise (Quotient.mk (supportSetoid hM))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hinner : ∀ i : {i : ι // Quotient.mk (supportSetoid hM) i = c},
      x i.1 * ∑ j : ι, M i.1 j * x j =
        x i.1 * ∑ j : {j : ι // Quotient.mk (supportSetoid hM) j = c}, M i.1 j.1 * x j.1 := by
    intro i
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j : ι ↦ Quotient.mk (supportSetoid hM) j = c)]
    have hzero : ∑ j ∈ Finset.univ.filter
        (fun j : ι ↦ Quotient.mk (supportSetoid hM) j ≠ c), M i.1 j * x j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [apply_eq_zero_of_quotient_ne hM (i.2.symm ▸ (Finset.mem_filter.mp hj).2.symm), zero_mul]
    rw [hzero, add_zero]
    refine (Finset.sum_bij (fun (j : {j : ι // Quotient.mk (supportSetoid hM) j = c}) _ ↦ j.1)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun j₁ _ j₂ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl).symm
  simp_rw [hinner]
  rfl

/-- For a non-isolated `supportSetoid` block `M_c` of a symmetric hollow nonpositive matrix `M`
whose negative eigenvalues are all `-1`, `-1` is an eigenvalue of `M_c` with root multiplicity `1`.
-/
private theorem rootMultiplicity_neg_one_supportClass_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (hMhol : ∀ i, M i i = 0) (hnonpos : ∀ i j, M i j ≤ 0)
    (hneg : ∀ μ : ℝ, μ < 0 → Module.End.HasEigenvalue (Matrix.toEuclideanLin M) μ → μ = -1)
    {c : Quotient (supportSetoid hM)} (hc : IsNonIsolatedSupportClass hM c) :
    let Mc := M.submatrix
      (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι)
      (Subtype.val : {x : ι // Quotient.mk (supportSetoid hM) x = c} → ι)
    Mc.charpoly.rootMultiplicity (-1) = 1 ∧
      Module.End.HasEigenvalue (Matrix.toEuclideanLin Mc) (-1) := by
  intro Mc
  have hnt := nontrivial_of_isNonIsolatedSupportClass hM hMhol hc
  have hirr : (-Mc).IsIrreducible :=
    isIrreducible_neg_submatrix_of_isNonIsolatedSupportClass hM hnonpos hc
  obtain ⟨r, hr_pos, hmult_r, _, u, ⟨hu_pos, _, hu_eig, -⟩, -⟩ :=
    exists_unique_pos_unit_eigenvector_of_isIrreducible hirr
  have hu_ne : u ≠ 0 := by
    obtain ⟨x⟩ := (inferInstance : Nonempty {x : ι // Quotient.mk (supportSetoid hM) x = c})
    exact fun h0 ↦ (hu_pos x).ne' (congrFun h0 x)
  have hMc_u : Mc *ᵥ u = (-r) • u := by
    have h1 : -(Mc *ᵥ u) = r • u := by simpa [Matrix.neg_mulVec] using hu_eig
    calc
      Mc *ᵥ u = -(-(Mc *ᵥ u)) := (neg_neg _).symm
      _ = -(r • u) := by rw [h1]
      _ = (-r) • u := (neg_smul r u).symm
  have heig_neg_r : Module.End.HasEigenvalue (Matrix.toEuclideanLin Mc) (-r) :=
    hasEigenvalue_toEuclideanLin_iff.mpr ⟨u, hu_ne, hMc_u⟩
  have hneg_r_eq : -r = -1 :=
    hneg (-r) (neg_lt_zero.mpr hr_pos) (hasEigenvalue_of_supportClass_submatrix hM c heig_neg_r)
  have hr_eq : r = 1 := by linarith
  rw [hr_eq] at hmult_r
  have hMc_sym : Mc.IsSymm := hM.submatrix _
  have heigspace_eq :
      Module.End.eigenspace (Matrix.toEuclideanLin Mc) (-1) =
        Module.End.eigenspace (Matrix.toEuclideanLin (-Mc)) 1 := by
    ext x
    simp only [Module.End.mem_eigenspace_iff, map_neg, LinearMap.neg_apply, neg_one_smul, one_smul]
    exact neg_eq_iff_eq_neg.symm
  rw [← finrank_eigenspace_toEuclideanLin_eq_rootMultiplicity hMc_sym (-1), heigspace_eq,
    finrank_eigenspace_toEuclideanLin_eq_rootMultiplicity hMc_sym.neg 1, hmult_r]
  exact ⟨rfl, hneg_r_eq ▸ heig_neg_r⟩

/-! ### Regular simplex geometry from rigid Gram blocks -/

/-- If `w : κ → EuclideanSpace ℝ (Fin d)` consists of `k ≥ 3` unit vectors satisfying
`Matrix.gram ℝ w - 1 = ((k - 1)⁻¹) • (1 - allOnesMatrix κ)`, then `w` spans a subspace `V` of
dimension `k - 1` and forms a centered unit regular simplex in `V`. -/
private theorem isCenteredUnitRegularSimplex_of_gram_sub_one_eq
    {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (hk3 : 3 ≤ Fintype.card κ) {w : κ → EuclideanSpace ℝ (Fin d)}
    (hw : ∀ x, ‖w x‖ = 1)
    (hgram : Matrix.gram ℝ w - 1 =
      ((Fintype.card κ - 1 : ℝ)⁻¹) • ((1 : Matrix κ κ ℝ) - allOnesMatrix κ)) :
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range w)
    Module.finrank ℝ V + 1 = Fintype.card κ ∧ IsCenteredUnitRegularSimplex V w := by
  intro V
  set k : ℕ := Fintype.card κ
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by
    have : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk3
    linarith
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hkm1_ne : (k : ℝ) - 1 ≠ 0 := hkm1_pos.ne'
  have hip : ∀ x y : κ, x ≠ y → ⟪w x, w y⟫_ℝ = -1 / ((k : ℝ) - 1) := by
    intro x y hxy
    have hxy_entry := congrFun (congrFun hgram x) y
    simp only [Matrix.sub_apply, Matrix.gram_apply, Matrix.one_apply_ne hxy, sub_zero,
      Matrix.smul_apply, allOnesMatrix_apply, smul_eq_mul, zero_sub, mul_neg, mul_one] at hxy_entry
    rw [hxy_entry]
    ring
  have hsum : ∑ x : κ, w x = 0 := by
    have hsq : ‖∑ x : κ, w x‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum]
      have hrow : ∀ x : κ, ∑ y : κ, ⟪w x, w y⟫_ℝ = 0 := fun x ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
        have hdiag : ⟪w x, w x⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, hw x, one_pow]
        have hoff : ∑ y ∈ Finset.univ.erase x, ⟪w x, w y⟫_ℝ = -1 := by
          have hconst : ∀ y ∈ Finset.univ.erase x, ⟪w x, w y⟫_ℝ = -1 / ((k : ℝ) - 1) :=
            fun y hy ↦ hip x y (Finset.ne_of_mem_erase hy).symm
          rw [Finset.sum_congr rfl hconst, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ Fintype.card κ), Nat.cast_one]
          field_simp
          ring
        linarith
      simp [hrow]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  let x₀ : κ := Classical.arbitrary κ
  let κ' := {x : κ // x ≠ x₀}
  have hcard_κ' : Fintype.card κ' = k - 1 := by
    simp [κ', Fintype.card_subtype_compl, k]
  have hspan_eq : V = Submodule.span ℝ (Set.range fun y : κ' ↦ w y.1) := by
    refine le_antisymm ?_ (Submodule.span_mono (by rintro _ ⟨y, rfl⟩; exact ⟨y.1, rfl⟩))
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    by_cases hx : x = x₀
    · subst hx
      have hx₀_eq : w x₀ = -∑ y : κ', w y.1 := by
        have hsplit : ∑ x : κ, w x =
            w x₀ + ∑ x ∈ Finset.univ.erase x₀, w x :=
          (Finset.add_sum_erase Finset.univ w (Finset.mem_univ x₀)).symm
        have herase : ∑ x ∈ Finset.univ.erase x₀, w x = ∑ y : κ', w y.1 :=
          (Finset.sum_bij (fun (y : κ') _ ↦ y.1)
            (fun y _ ↦ Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩)
            (fun y₁ _ y₂ _ h ↦ Subtype.ext h)
            (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
            fun _ _ ↦ rfl).symm
        rw [hsplit, herase] at hsum
        exact eq_neg_of_add_eq_zero_left hsum
      rw [hx₀_eq]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun y _ ↦
        Submodule.subset_span ⟨y, rfl⟩)
    · exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  have hlin : LinearIndependent ℝ (fun y : κ' ↦ w y.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let g' : κ → ℝ := fun x ↦ if hx : x = x₀ then 0 else g ⟨x, hx⟩
    have hg'_sum_vec : ∑ x : κ, g' x • w x = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
      have h0 : g' x₀ • w x₀ = 0 := by simp [g']
      rw [h0, zero_add]
      have hbij : ∑ x ∈ Finset.univ.erase x₀, g' x • w x = ∑ y : κ', g y • w y.1 :=
        (Finset.sum_bij (fun (y : κ') _ ↦ y.1)
          (fun y _ ↦ Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩)
          (fun y₁ _ y₂ _ h ↦ Subtype.ext h)
          (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
          fun y _ ↦ by
            dsimp only [g']
            rw [dite_eq_right (fun h ↦ absurd h y.2)]).symm
      rw [hbij, hg]
    have hip_eq : ∀ z : κ, ((k : ℝ) / ((k : ℝ) - 1)) * g' z -
        (1 / ((k : ℝ) - 1)) * ∑ x : κ, g' x = 0 := by
      intro z
      have h0 : ⟪∑ x : κ, g' x • w x, w z⟫_ℝ = 0 := by rw [hg'_sum_vec, inner_zero_left]
      rw [sum_inner, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)] at h0
      simp_rw [inner_smul_left, RCLike.conj_to_real] at h0
      have hdiag : g' z * ⟪w z, w z⟫_ℝ = g' z := by
        rw [real_inner_self_eq_norm_sq, hw z, one_pow, mul_one]
      have hoff : ∑ x ∈ Finset.univ.erase z, g' x * ⟪w x, w z⟫_ℝ =
          (-1 / ((k : ℝ) - 1)) * ((∑ x : κ, g' x) - g' z) := by
        rw [← Finset.sum_erase_eq_sub (Finset.mem_univ z), Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [hip x z (Finset.ne_of_mem_erase hx)]
        ring
      rw [hdiag, hoff] at h0
      have halg : g' z + (-1 / ((k : ℝ) - 1)) * ((∑ x : κ, g' x) - g' z) =
          ((k : ℝ) / ((k : ℝ) - 1)) * g' z - (1 / ((k : ℝ) - 1)) * ∑ x : κ, g' x := by
        field_simp
        ring
      linarith
    have hsum_g'_zero : ∑ x : κ, g' x = 0 := by
      have h0 := hip_eq x₀
      have gx0 : g' x₀ = 0 := by simp [g']
      rw [gx0, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h0
      exact h0.resolve_left (by positivity)
    intro y
    have hy := hip_eq y.1
    rw [hsum_g'_zero, mul_zero, sub_zero, mul_eq_zero] at hy
    have hy0 : g' y.1 = 0 := hy.resolve_left (by positivity)
    simpa [g', y.2] using hy0
  have hfin_eq : Module.finrank ℝ V = k - 1 := by
    rw [hspan_eq, finrank_span_eq_card hlin, hcard_κ']
  have hfin_succ : Module.finrank ℝ V + 1 = k := by omega
  have hfin_real : (Module.finrank ℝ V : ℝ) = (k : ℝ) - 1 := by
    have : ((Module.finrank ℝ V + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hfin_succ
    push_cast at this
    linarith
  rw [isCenteredUnitRegularSimplex_def]
  refine ⟨hfin_succ, hfin_succ.symm, fun x ↦ Submodule.subset_span ⟨x, rfl⟩, hw, hsum, ?_⟩
  intro x y hxy
  rw [hip x y hxy, hfin_real]

/-! ### Theorem 3: Characterization of equality cases -/

/-- **Theorem 3**: if `n ≥ d ≥ 1` unit vectors
`v_1, ..., v_n ∈ EuclideanSpace ℝ (Fin d)` satisfy `‖∑ i, ε_i v_i‖ ≤ √(2n - d)` for every sign
choice `ε ∈ {±1}^n`, then there exist signs `s ∈ {±1}^n` such that `s_1 v_1, ..., s_n v_n` form
an orthogonal decomposition configuration into an orthonormal set and centered unit regular
simplices in positive even-dimensional subspaces. -/
theorem exists_switching_isExtremalDecompositionConfig
    {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {v : Fin n → EuclideanSpace ℝ (Fin d)} (hv : ∀ i, ‖v i‖ = 1)
    (hle : ∀ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
      ‖∑ i, ε i • v i‖ ≤ Real.sqrt (2 * (n : ℝ) - (d : ℝ))) :
    ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      IsExtremalDecompositionConfig d n (fun i ↦ s i • v i) := by
  classical
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.gram ℝ v - 1
  have hMsym : M.IsSymm := isSymm_gram_sub_one v
  have hMhol : ∀ i, M i i = 0 := fun i ↦ by simp [M, Matrix.gram_apply, hv i]
  obtain ⟨hM_sign_le, hpos_sum, _, _, hneg⟩ := spectral_props_of_gram_sub_one hdn hv hle
  obtain ⟨hq_nn, hq_le, hq_pos⟩ :=
    absMatrix_mulVec_diag_posPart_le_and_pos hMsym hMhol hM_sign_le hpos_sum hneg
  obtain ⟨s, hs_pm, hs_conj⟩ :=
    exists_sign_diagonal_conj_eq_neg_absMatrix hMsym hMhol hneg hq_nn hq_le hq_pos
  let v' : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ s i • v i
  have hs_sq : ∀ i : Fin n, s i * s i = 1 := fun i ↦ by rcases hs_pm i with h | h <;> simp [h]
  have hv'_unit : ∀ i, ‖v' i‖ = 1 := fun i ↦ by
    rcases hs_pm i with h | h <;> simp [v', h, hv i]
  have hv'_hle : ∀ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
      ‖∑ i, ε i • v' i‖ ≤ Real.sqrt (2 * (n : ℝ) - (d : ℝ)) := by
    intro ε hε
    have hsum : ∑ i, ε i • v' i = ∑ i, (ε i * s i) • v i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [v', mul_smul]
    rw [hsum]
    refine hle (fun i ↦ ε i * s i) fun i ↦ ?_
    rcases hε i with h1 | h1 <;> rcases hs_pm i with h2 | h2 <;> simp [h1, h2]
  have hv'_span_top : Submodule.span ℝ (Set.range v') = ⊤ :=
    (finrank_span_eq_of_unbalancing_le hdn hv'_unit hv'_hle).2
  let M' : Matrix (Fin n) (Fin n) ℝ := Matrix.gram ℝ v' - 1
  have hM'sym : M'.IsSymm := isSymm_gram_sub_one v'
  have hM'hol : ∀ i, M' i i = 0 := fun i ↦ by simp [M', Matrix.gram_apply, hv'_unit i]
  have hM'_eq : M' = -absMatrix M := by
    rw [← hs_conj]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [M', M, v', Matrix.gram_apply, hv i, hv'_unit i]
    · simp only [M', M, v', Matrix.sub_apply, Matrix.gram_apply, Matrix.one_apply_ne hij, sub_zero,
        Matrix.mul_diagonal, Matrix.diagonal_mul, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      ring
  have hM'nonpos : ∀ i j, M' i j ≤ 0 := fun i j ↦ by
    simp [hM'_eq, abs_nonneg]
  obtain ⟨hM'_sign_le, _, _, hM'_mult, hM'_neg⟩ :=
    spectral_props_of_gram_sub_one hdn hv'_unit hv'_hle
  let Q_quot := Quotient (supportSetoid hM'sym)
  let B : Q_quot → Type := fun c ↦ {x : Fin n // Quotient.mk (supportSetoid hM'sym) x = c}
  let Mc : ∀ c : Q_quot, Matrix (B c) (B c) ℝ := fun c ↦
    M'.submatrix (Subtype.val : B c → Fin n) (Subtype.val : B c → Fin n)
  let N : Finset Q_quot := Finset.univ.filter (IsNonIsolatedSupportClass hM'sym)
  have hN_props : ∀ c ∈ N,
      (Mc c).charpoly.rootMultiplicity (-1) = 1 ∧
        Module.End.HasEigenvalue (Matrix.toEuclideanLin (Mc c)) (-1) := fun c hc ↦
    rootMultiplicity_neg_one_supportClass_eq_one hM'sym hM'hol hM'nonpos hM'_neg
      (Finset.mem_filter.mp hc).2
  have hN_card : N.card = n - d := by
    have hsum := rootMultiplicity_neg_one_eq_sum_isNonIsolatedSupportClass hM'sym
    rw [hM'_mult] at hsum
    have hones : ∑ c ∈ N, (Mc c).charpoly.rootMultiplicity (-1) = ∑ _ ∈ N, (1 : ℕ) :=
      Finset.sum_congr rfl fun c hc ↦ (hN_props c hc).1
    simp only [N] at hones
    rw [hones, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact hsum.symm
  have hMc_sign_le : ∀ c ∈ N, ∀ εc ∈ signCube (B c),
      εc.ofLp ⬝ᵥ (Mc c *ᵥ εc.ofLp) ≤ 1 := by
    intro c hc εc hεc
    have hother : ∀ c' : Q_quot, ∃ ε' : B c' → ℝ,
        (∀ x, ε' x = 1 ∨ ε' x = -1) ∧
        (c' ∈ N.erase c → 1 ≤ ε' ⬝ᵥ (Mc c' *ᵥ ε')) := by
      intro c'
      by_cases hc' : c' ∈ N.erase c
      · have hc'_N : c' ∈ N := (Finset.mem_erase.mp hc').2
        obtain ⟨ε', hε'_pm, hε'_ge⟩ := exists_mem_signCube_finrank_eigenspace_neg_one_le
          (M := Mc c') (hM'sym.submatrix _) (fun x ↦ hM'hol x.1)
        have hdim_pos : 1 ≤ Module.finrank ℝ
            (Module.End.eigenspace (Matrix.toEuclideanLin (Mc c')) (-1)) := by
          rw [finrank_eigenspace_toEuclideanLin_eq_rootMultiplicity (hM'sym.submatrix _) (-1),
            (hN_props c' hc'_N).1]
        refine ⟨ε'.ofLp, mem_signCube_iff.mp hε'_pm, fun _ ↦ ?_⟩
        have h1 : (1 : ℝ) ≤
            (Module.finrank ℝ
              (Module.End.eigenspace (Matrix.toEuclideanLin (Mc c')) (-1)) : ℝ) := by
          exact_mod_cast hdim_pos
        exact h1.trans hε'_ge
      · exact ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun h ↦ absurd h hc'⟩
    choose ε_all hε_all_pm hε_all_ge using hother
    let ε : Fin n → ℝ := fun i ↦
      if h : Quotient.mk (supportSetoid hM'sym) i = c then εc.ofLp ⟨i, h⟩
      else ε_all (Quotient.mk (supportSetoid hM'sym) i) ⟨i, rfl⟩
    have hε_sign : WithLp.toLp 2 ε ∈ signCube (Fin n) := by
      rw [mem_signCube_iff]
      intro i
      dsimp only [ε]
      split_ifs with h
      · exact mem_signCube_iff.mp hεc ⟨i, h⟩
      · exact hε_all_pm _ ⟨i, rfl⟩
    have htot := hM'_sign_le (WithLp.toLp 2 ε) hε_sign
    rw [dotProduct_mulVec_eq_sum_supportQuotient hM'sym ε] at htot
    have hrestrict_c :
        (fun a : B c ↦ ε a.1) = εc.ofLp := by
      ext a
      simp [ε, a.2]
    have hrestrict_ne : ∀ c' : Q_quot, c' ≠ c →
        (fun a : B c' ↦ ε a.1) = ε_all c' := by
      intro c' hc'
      ext a
      have ha_ne : Quotient.mk (supportSetoid hM'sym) a.1 ≠ c := by
        rw [a.2]
        exact hc'
      simp only [ε, dite_eq_right (fun h ↦ absurd h ha_ne)]
      rcases a with ⟨i, rfl⟩
      rfl
    have hsplit_univ : ∑ c' : Q_quot,
        (fun a : B c' ↦ ε a.1) ⬝ᵥ (Mc c' *ᵥ (fun a : B c' ↦ ε a.1)) =
        εc.ofLp ⬝ᵥ (Mc c *ᵥ εc.ofLp) +
          ∑ c' ∈ N.erase c, ε_all c' ⬝ᵥ (Mc c' *ᵥ ε_all c') := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
      rw [hrestrict_c]
      congr 1
      have hsub_erase : N.erase c ⊆ Finset.univ.erase c :=
        Finset.erase_subset_erase _ (Finset.subset_univ _)
      rw [← Finset.sum_subset hsub_erase]
      · refine Finset.sum_congr rfl fun c' hc' ↦ ?_
        rw [hrestrict_ne c' (Finset.ne_of_mem_erase hc')]
      · intro c' hc'_univ hc'_not
        have hc'_ne : c' ≠ c := Finset.ne_of_mem_erase hc'_univ
        have hc'_not_N : ¬ IsNonIsolatedSupportClass hM'sym c' := fun hnis ↦
          hc'_not (Finset.mem_erase.mpr ⟨hc'_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnis⟩⟩)
        have hMc'0 : Mc c' = 0 :=
          submatrix_supportClass_eq_zero_of_not_isNonIsolatedSupportClass hM'sym hc'_not_N
        simp [Mc, hMc'0]
    have herase_ge : ((n - d : ℕ) : ℝ) - 1 ≤
        ∑ c' ∈ N.erase c, ε_all c' ⬝ᵥ (Mc c' *ᵥ ε_all c') := by
      have h1_le : 1 ≤ n - d := by
        rw [← hN_card]
        exact Finset.card_pos.mpr ⟨c, hc⟩
      have hcard_erase : ((N.erase c).card : ℝ) = ((n - d : ℕ) : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hc, hN_card, Nat.cast_sub h1_le, Nat.cast_one]
      calc
        ((n - d : ℕ) : ℝ) - 1 = ∑ _ ∈ N.erase c, (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_erase]
        _ ≤ ∑ c' ∈ N.erase c, ε_all c' ⬝ᵥ (Mc c' *ᵥ ε_all c') :=
          Finset.sum_le_sum fun c' hc' ↦ hε_all_ge c' hc'
    rw [hsplit_univ] at htot
    linarith
  have hrigidity : ∀ c ∈ N,
      Odd (Fintype.card (B c)) ∧ 3 ≤ Fintype.card (B c) ∧
        Mc c = ((Fintype.card (B c) - 1 : ℝ)⁻¹) •
          ((1 : Matrix (B c) (B c) ℝ) - allOnesMatrix (B c)) := by
    intro c hc
    have hnis := (Finset.mem_filter.mp hc).2
    have hnt := nontrivial_of_isNonIsolatedSupportClass hM'sym hM'hol hnis
    exact odd_and_eq_sub_allOnesMatrix_div_of_neg_isIrreducible
      (hM'sym.submatrix _) (fun x ↦ hM'hol x.1) (fun x y ↦ hM'nonpos x.1 y.1)
      (isIrreducible_neg_submatrix_of_isNonIsolatedSupportClass hM'sym hM'nonpos hnis)
      (fun μ hμ_lt hμ_eig ↦
        hM'_neg μ hμ_lt (hasEigenvalue_of_supportClass_submatrix hM'sym c hμ_eig))
      (hMc_sign_le c hc)
  let eN : Fin (n - d) ≃ N := (Fintype.equivOfCardEq (by simpa using hN_card)).symm
  let c : Fin (n - d) → Q_quot := fun i ↦ (eN i).1
  have hc_mem : ∀ i : Fin (n - d), c i ∈ N := fun i ↦ (eN i).2
  let C₀ := {k : Fin n // ¬ IsNonIsolatedSupportClass hM'sym (Quotient.mk (supportSetoid hM'sym) k)}
  let V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (Set.range fun x : C₀ ↦ v' x.1)
  let Vsucc : Fin (n - d) → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun i ↦
    Submodule.span ℝ (Set.range fun x : B (c i) ↦ v' x.1)
  let V : Fin (n - d + 1) → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Fin.cases V₀ Vsucc
  have horth_diff_class : ∀ {p q : Fin n},
      Quotient.mk (supportSetoid hM'sym) p ≠ Quotient.mk (supportSetoid hM'sym) q →
      ⟪v' p, v' q⟫_ℝ = 0 := by
    intro p q hpq
    have hpq_ne : p ≠ q := fun h ↦ hpq (congrArg _ h)
    have hM'pq : M' p q = 0 := apply_eq_zero_of_quotient_ne hM'sym hpq
    simpa [M', Matrix.sub_apply, Matrix.gram_apply, Matrix.one_apply_ne hpq_ne] using hM'pq
  have horth₀ : Orthonormal ℝ (fun x : C₀ ↦ v' x.1) := by
    refine ⟨fun x ↦ hv'_unit x.1, fun x y hxy ↦ ?_⟩
    have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    by_cases hrel : Quotient.mk (supportSetoid hM'sym) x.1 = Quotient.mk (supportSetoid hM'sym) y.1
    · exfalso
      apply x.2
      rw [isNonIsolatedSupportClass_iff]
      refine ⟨⟨x.1, rfl⟩, y.1, ?_⟩
      intro h0
      have hself : supportRel M' x.1 y.1 :=
        (supportSetoid_r_iff hM'sym x.1 y.1).mp (Quotient.exact hrel)
      have hx₀_not :
          ¬ IsNonIsolatedSupportClass hM'sym (Quotient.mk (supportSetoid hM'sym) x.1) := x.2
      revert hne hx₀_not hself
      generalize y.1 = z
      intro hne hself hx₀_not
      rw [supportRel_iff] at hself
      cases hself with
      | refl => exact hne rfl
      | @tail b _ hxb_rt hbd =>
        have hxb : supportRel M' x.1 b := (supportRel_iff M' x.1 b).mpr hxb_rt
        have hb_not :
            ¬ IsNonIsolatedSupportClass hM'sym (Quotient.mk (supportSetoid hM'sym) b) := by
          rw [← Quotient.sound ((supportSetoid_r_iff hM'sym x.1 b).mpr hxb)]
          exact hx₀_not
        exact hb_not ((isNonIsolatedSupportClass_iff hM'sym _).mpr ⟨⟨b, rfl⟩, z, hbd⟩)
    · exact horth_diff_class hrel
  have hfin₀ : Module.finrank ℝ (V 0) = Fintype.card C₀ := by
    change Module.finrank ℝ V₀ = Fintype.card C₀
    rw [finrank_span_eq_card horth₀.linearIndependent]
  have hsimp_i : ∀ i : Fin (n - d),
      Module.finrank ℝ (V i.succ) + 1 = Fintype.card (B (c i)) ∧
        IsCenteredUnitRegularSimplex (V i.succ) (fun x : B (c i) ↦ v' x.1) := by
    intro i
    obtain ⟨_, hk3, hMc_eq⟩ := hrigidity (c i) (hc_mem i)
    have hnt := nontrivial_of_isNonIsolatedSupportClass hM'sym hM'hol
      (Finset.mem_filter.mp (hc_mem i)).2
    have hgram_i : Matrix.gram ℝ (fun x : B (c i) ↦ v' x.1) - 1 = Mc (c i) := by
      ext x y
      by_cases hxy : x = y <;> simp [Mc, M', Matrix.gram_apply, hxy, Subtype.val_inj]
    exact isCenteredUnitRegularSimplex_of_gram_sub_one_eq hk3 (fun x ↦ hv'_unit x.1)
      (hgram_i.trans hMc_eq)
  let e₀ : Fin (Module.finrank ℝ (V 0)) ≃ C₀ :=
    Fintype.equivOfCardEq (by simp [hfin₀])
  let ei : ∀ i : Fin (n - d), Fin (Module.finrank ℝ (V i.succ) + 1) ≃ B (c i) := fun i ↦
    Fintype.equivOfCardEq (by simp [(hsimp_i i).1])
  let e : Fin n ≃
      Fin (Module.finrank ℝ (V 0)) ⊕
        Σ i : Fin (n - d), Fin (Module.finrank ℝ (V i.succ) + 1) :=
    { toFun := fun k ↦
        if hk : IsNonIsolatedSupportClass hM'sym (Quotient.mk (supportSetoid hM'sym) k) then
          let i : Fin (n - d) := eN.symm ⟨Quotient.mk (supportSetoid hM'sym) k,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
          have hkc : Quotient.mk (supportSetoid hM'sym) k = c i := by
            simp [c, i]
          Sum.inr ⟨i, (ei i).symm ⟨k, hkc⟩⟩
        else
          Sum.inl (e₀.symm ⟨k, hk⟩)
      invFun := fun s ↦
        match s with
        | Sum.inl j => (e₀ j).1
        | Sum.inr ⟨i, a⟩ => (ei i a).1
      left_inv := fun k ↦ by
        dsimp only
        split_ifs with hk <;> simp
      right_inv := fun s ↦ by
        cases s with
        | inl j =>
          dsimp only
          rw [dite_eq_right (fun h ↦ absurd h (e₀ j).2)]
          simp
        | inr p =>
          rcases p with ⟨i, a⟩
          dsimp only
          have hki : Quotient.mk (supportSetoid hM'sym) (ei i a).1 = c i := (ei i a).2
          have hk : IsNonIsolatedSupportClass hM'sym
              (Quotient.mk (supportSetoid hM'sym) (ei i a).1) := by
            rw [hki]
            exact (Finset.mem_filter.mp (hc_mem i)).2
          rw [dite_eq_left hk]
          have hi_eq : eN.symm ⟨Quotient.mk (supportSetoid hM'sym) (ei i a).1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩ = i := by
            apply eN.injective
            rw [eN.apply_symm_apply]
            exact Subtype.ext hki
          congr 1
          refine Sigma.ext hi_eq ?_
          have h_coe : ∀ (i' : Fin (n - d)) (h : i' = i)
              (b' : Fin (Module.finrank ℝ (V i'.succ) + 1)),
              (ei i' b').1 = (ei i a).1 → HEq b' a := by
            intro i' h b' hb
            subst h
            exact heq_of_eq ((ei i').injective (Subtype.ext hb))
          exact h_coe _ hi_eq _ (by simp) }
  refine ⟨s, hs_pm, ?_⟩
  rw [isExtremalDecompositionConfig_def]
  refine ⟨hd, hdn, V, e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ j =>
        simp only [V, V₀, Vsucc, Fin.cases_zero, Fin.cases_succ, Submodule.isOrtho_span]
        rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
        refine horth_diff_class fun heq ↦ x.2 ?_
        rw [heq, y.2]
        exact (Finset.mem_filter.mp (hc_mem j)).2
    | succ i =>
      induction b using Fin.cases with
      | zero =>
        simp only [V, V₀, Vsucc, Fin.cases_zero, Fin.cases_succ, Submodule.isOrtho_span]
        rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
        refine horth_diff_class fun heq ↦ y.2 ?_
        rw [← heq, x.2]
        exact (Finset.mem_filter.mp (hc_mem i)).2
      | succ j =>
        simp only [V, Vsucc, Fin.cases_succ, Submodule.isOrtho_span]
        rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
        refine horth_diff_class fun heq ↦ hab ?_
        have hcij : c i = c j := by rw [← x.2, ← y.2, heq]
        have hij : i = j := eN.injective (Subtype.ext hcij)
        rw [hij]
  · rw [eq_top_iff, ← hv'_span_top, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    by_cases hk : IsNonIsolatedSupportClass hM'sym (Quotient.mk (supportSetoid hM'sym) k)
    · let i : Fin (n - d) := eN.symm ⟨Quotient.mk (supportSetoid hM'sym) k,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      have hkc : Quotient.mk (supportSetoid hM'sym) k = c i := by simp [c, i]
      exact Submodule.mem_iSup_of_mem i.succ (Submodule.subset_span ⟨⟨k, hkc⟩, rfl⟩)
    · exact Submodule.mem_iSup_of_mem 0 (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
  · intro i
    obtain ⟨hodd, _, _⟩ := hrigidity (c i) (hc_mem i)
    have hdim_succ := (hsimp_i i).1
    rcases hodd with ⟨r, hr⟩
    have hfin_i : Module.finrank ℝ (V i.succ) = 2 * r := by omega
    refine ⟨⟨r, by omega⟩, by omega⟩
  · exact ⟨fun j ↦ horth₀.1 (e₀ j), fun j₁ j₂ hj ↦ horth₀.2 (e₀.injective.ne hj)⟩
  · intro j
    exact Submodule.subset_span ⟨e₀ j, rfl⟩
  · intro i
    obtain ⟨_, hsimp⟩ := hsimp_i i
    rw [isCenteredUnitRegularSimplex_def] at hsimp ⊢
    rcases hsimp with ⟨hcard, hmem, hnorm, hsum, hip⟩
    refine ⟨by simp, fun a ↦ hmem (ei i a), fun a ↦ hnorm (ei i a), ?_, fun a b hab ↦ ?_⟩
    · rw [← hsum]
      exact (ei i).sum_comp fun x : B (c i) ↦ v' x.1
    · exact hip (ei i a) (ei i b) ((ei i).injective.ne hab)

/-! ### Ambrus–Nietert corollary and strict inequality for `n > 3d/2` -/

/-- **Ambrus–Nietert conjecture (`\label{sec:intro}`, lines 92–97)**: for every `d ≥ 2`,
`C(ℝ^d, d + 1) = √(d + 2)`. -/
theorem unbalancingConst_euclidean_succ {d : ℕ} (hd : 2 ≤ d) :
    unbalancingConst (EuclideanSpace ℝ (Fin d)) (d + 1) = Real.sqrt ((d : ℝ) + 2) := by
  rw [unbalancingConst_euclidean_eq_sqrt_two_mul_sub (by omega) (by omega) (by omega)]
  congr 1
  push_cast
  ring

private lemma finrank_sum_eq_of_pairwise_isOrtho_of_iSup_eq_top'
    {d m : ℕ} {V : Fin m → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hpair : Pairwise fun i j ↦ V i ⟂ V j) (hsup : ⨆ i, V i = ⊤) :
    ∑ i : Fin m, Module.finrank ℝ (V i) = d := by
  have hOF : OrthogonalFamily ℝ (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ :=
    OrthogonalFamily.of_pairwise hpair
  have hInt : DirectSum.IsInternal V :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hOF.independent hsup
  let e := hInt.isometryL2OfOrthogonalFamily hOF
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) =
      Module.finrank ℝ (PiLp 2 fun i : Fin m ↦ V i) := e.toLinearEquiv.finrank_eq
  rw [finrank_euclideanSpace_fin, (WithLp.linearEquiv 2 ℝ (∀ i : Fin m, V i)).finrank_eq,
    Module.finrank_pi_fintype] at hfin
  exact hfin.symm

/-- Every extremal decomposition configuration in `ℝ^d` with `n` vectors satisfies `2n ≤ 3d`. -/
theorem two_mul_le_three_mul_of_isExtremalDecompositionConfig
    {d n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hv : IsExtremalDecompositionConfig d n v) :
    2 * n ≤ 3 * d := by
  rw [isExtremalDecompositionConfig_def] at hv
  rcases hv with ⟨_, hdn, V, _, hpair, hsup, heven, _, _, _⟩
  have hdim_sum := finrank_sum_eq_of_pairwise_isOrtho_of_iSup_eq_top' hpair hsup
  rw [Fin.sum_univ_succ] at hdim_sum
  have hsum_ge : 2 * (n - d) ≤ ∑ i : Fin (n - d), Module.finrank ℝ (V i.succ) := by
    calc
      2 * (n - d) = ∑ _ : Fin (n - d), 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ i : Fin (n - d), Module.finrank ℝ (V i.succ) :=
        Finset.sum_le_sum fun i _ ↦ (heven i).2
  omega

/-- Strict inequality in Section 4 (`\label{sec:discussion}`, lines 405–408): for `1 ≤ d` and
`3d < 2n`, `√(2n - d) < C(ℝ^d, n)`. -/
theorem strict_unbalancingConst_euclidean_of_three_mul_lt_two_mul
    {d n : ℕ} (hd : 1 ≤ d) (h3d2n : 3 * d < 2 * n) :
    Real.sqrt (2 * (n : ℝ) - (d : ℝ)) < unbalancingConst (EuclideanSpace ℝ (Fin d)) n := by
  have hdn : d ≤ n := by omega
  let E := EuclideanSpace ℝ (Fin d)
  let U : Set (Fin n → E) := Set.univ.pi fun _ : Fin n ↦ Metric.sphere (0 : E) 1
  have hU_compact : IsCompact U := isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1
  let u₀ : E := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp only [u₀]
    rw [PiLp.norm_single, norm_one]
  have hu₀_mem : u₀ ∈ Metric.sphere (0 : E) 1 := by simp [hu₀_norm]
  have hU_ne : U.Nonempty := ⟨fun _ ↦ u₀, fun _ _ ↦ hu₀_mem⟩
  let signVec : (Fin n → Bool) → (Fin n → ℝ) := fun b i ↦ if b i then 1 else -1
  have hsignVec_pm : ∀ (b : Fin n → Bool) (i : Fin n), signVec b i = 1 ∨ signVec b i = -1 :=
    fun b i ↦ by dsimp only [signVec]; split_ifs <;> simp
  have hex_bool : ∀ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
      ∃ b : Fin n → Bool, signVec b = ε := by
    intro ε hε
    refine ⟨fun i ↦ decide (ε i = 1), funext fun i ↦ ?_⟩
    rcases hε i with h | h
    · simp [signVec, h]
    · simp only [signVec, h, decide_eq_true_eq, ite_eq_right_iff]
      intro h1
      norm_num at h1
  let f : (Fin n → E) → ℝ := fun v ↦
    (Finset.univ : Finset (Fin n → Bool)).sup' Finset.univ_nonempty fun b ↦
      ‖∑ i, signVec b i • v i‖
  have hf_cont : Continuous f :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun b _ ↦ by fun_prop
  obtain ⟨v₀, hv₀U, hv₀_min⟩ := hU_compact.exists_isMinOn hU_ne hf_cont.continuousOn
  have hv₀_unit : ∀ i : Fin n, ‖v₀ i‖ = 1 := fun i ↦ by
    simpa using hv₀U i (Set.mem_univ i)
  have hbdd : BddAbove {c : ℝ | ∀ v : Fin n → E, (∀ i, ‖v i‖ = 1) →
      ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ c ≤ ‖∑ i, ε i • v i‖} := by
    refine ⟨(n : ℝ), fun c hc ↦ ?_⟩
    obtain ⟨ε, hε, hle⟩ := hc (fun _ ↦ u₀) (fun _ ↦ hu₀_norm)
    refine hle.trans ((norm_sum_le _ _).trans ?_)
    have hterm : ∀ i : Fin n, ‖ε i • u₀‖ = 1 := fun i ↦ by
      rcases hε i with h | h <;> simp [h, hu₀_norm]
    simp [hterm]
  have hfv₀_le_const : f v₀ ≤ unbalancingConst E n := by
    refine le_csSup hbdd fun v hv ↦ ?_
    have hvU : v ∈ U := fun i _ ↦ by simp [hv i]
    obtain ⟨b, _, hb_eq⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun b ↦ ‖∑ i, signVec b i • v i‖)
    refine ⟨signVec b, hsignVec_pm b, ?_⟩
    exact (hv₀_min hvU).trans_eq hb_eq
  have hsqrt_lt : Real.sqrt (2 * (n : ℝ) - (d : ℝ)) < f v₀ := by
    obtain ⟨ε₁, hε₁, hge₁⟩ := exists_signs_norm_sum_ge_euclidean hdn hv₀_unit
    obtain ⟨b₁, rfl⟩ := hex_bool ε₁ hε₁
    have hsqrt_le : Real.sqrt (2 * (n : ℝ) - (d : ℝ)) ≤ f v₀ :=
      hge₁.trans (Finset.le_sup' (fun b ↦ ‖∑ i, signVec b i • v₀ i‖) (Finset.mem_univ b₁))
    refine lt_of_le_of_ne hsqrt_le fun heq ↦ ?_
    have hle_all : ∀ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
        ‖∑ i, ε i • v₀ i‖ ≤ Real.sqrt (2 * (n : ℝ) - (d : ℝ)) := by
      intro ε hε
      obtain ⟨b, rfl⟩ := hex_bool ε hε
      exact (Finset.le_sup' (fun b ↦ ‖∑ i, signVec b i • v₀ i‖) (Finset.mem_univ b)).trans_eq
        heq.symm
    obtain ⟨s, _, hcfg⟩ := exists_switching_isExtremalDecompositionConfig hd hdn hv₀_unit hle_all
    have h2n3d := two_mul_le_three_mul_of_isExtremalDecompositionConfig hcfg
    omega
  exact hsqrt_lt.trans_le hfv₀_le_const

/-! ### Section 4 six-vector benchmark in `ℝ^3` -/

/-- The six unit vectors `(1, ±1, 0)/√2`, `(1, 0, ±1)/√2`, `(0, 1, ±1)/√2` in
`EuclideanSpace ℝ (Fin 3)` from Section 4 (`\label{sec:discussion}`, line 415) of
`arXiv:2609.31389`. -/
noncomputable def sixVectorsR3 : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0],
    WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0],
    WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹],
    WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹],
    WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹],
    WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]]

/-- Concrete verification of the Section 4 `(d, n) = (3, 6)` configuration
(`\label{sec:discussion}`, line 415): the six vectors `sixVectorsR3` are unit vectors in
`EuclideanSpace ℝ (Fin 3)`, every `±1` signed sum has squared norm at most `10`, and the
all-`+1` signed sum attains squared norm `10`. -/
theorem six_vectors_R3_max_signed_sum_sq_eq_ten :
    (∀ i : Fin 6, ‖sixVectorsR3 i‖ = 1) ∧
    (∀ ε : Fin 6 → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
      ‖∑ i : Fin 6, ε i • sixVectorsR3 i‖ ^ 2 ≤ 10) ∧
    ‖∑ i : Fin 6, (1 : ℝ) • sixVectorsR3 i‖ ^ 2 = 10 := by
  have hs2 : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hunit : ∀ i : Fin 6, ‖sixVectorsR3 i‖ = 1 := by
    intro i
    have hsq : ‖sixVectorsR3 i‖ ^ 2 = 1 := by
      fin_cases i <;>
        simp [sixVectorsR3, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] <;>
        linarith [hs2]
    nlinarith [norm_nonneg (sixVectorsR3 i)]
  have hsum_sq_formula : ∀ ε : Fin 6 → ℝ,
      ‖∑ i : Fin 6, ε i • sixVectorsR3 i‖ ^ 2 =
        ((ε 0 + ε 1 + ε 2 + ε 3) ^ 2 + (ε 0 - ε 1 + ε 4 + ε 5) ^ 2 +
          (ε 2 - ε 3 + ε 4 - ε 5) ^ 2) / 2 := by
    intro ε
    suffices hcoords : ‖∑ i : Fin 6, ε i • sixVectorsR3 i‖ ^ 2 =
        (ε 0 * (Real.sqrt 2)⁻¹ + ε 1 * (Real.sqrt 2)⁻¹ + ε 2 * (Real.sqrt 2)⁻¹ +
            ε 3 * (Real.sqrt 2)⁻¹) ^ 2 +
          (ε 0 * (Real.sqrt 2)⁻¹ + -(ε 1 * (Real.sqrt 2)⁻¹) +
            ε 4 * (Real.sqrt 2)⁻¹ + ε 5 * (Real.sqrt 2)⁻¹) ^ 2 +
          (ε 2 * (Real.sqrt 2)⁻¹ + -(ε 3 * (Real.sqrt 2)⁻¹) +
            ε 4 * (Real.sqrt 2)⁻¹ + -(ε 5 * (Real.sqrt 2)⁻¹)) ^ 2 by
      rw [hcoords]
      have hc0 : (ε 0 * (Real.sqrt 2)⁻¹ + ε 1 * (Real.sqrt 2)⁻¹ + ε 2 * (Real.sqrt 2)⁻¹ +
          ε 3 * (Real.sqrt 2)⁻¹) ^ 2 =
          (ε 0 + ε 1 + ε 2 + ε 3) ^ 2 * ((Real.sqrt 2)⁻¹) ^ 2 := by ring
      have hc1 : (ε 0 * (Real.sqrt 2)⁻¹ + -(ε 1 * (Real.sqrt 2)⁻¹) +
          ε 4 * (Real.sqrt 2)⁻¹ + ε 5 * (Real.sqrt 2)⁻¹) ^ 2 =
          (ε 0 - ε 1 + ε 4 + ε 5) ^ 2 * ((Real.sqrt 2)⁻¹) ^ 2 := by ring
      have hc2 : (ε 2 * (Real.sqrt 2)⁻¹ + -(ε 3 * (Real.sqrt 2)⁻¹) +
          ε 4 * (Real.sqrt 2)⁻¹ + -(ε 5 * (Real.sqrt 2)⁻¹)) ^ 2 =
          (ε 2 - ε 3 + ε 4 - ε 5) ^ 2 * ((Real.sqrt 2)⁻¹) ^ 2 := by ring
      rw [hc0, hc1, hc2, hs2]
      ring
    simp [Fin.sum_univ_six, sixVectorsR3, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  refine ⟨hunit, ?_, ?_⟩
  · intro ε hε
    rw [hsum_sq_formula]
    have h0sq : (ε 0) ^ 2 = 1 := by rcases hε 0 with h | h <;> simp [h]
    have h1sq : (ε 1) ^ 2 = 1 := by rcases hε 1 with h | h <;> simp [h]
    have h0abs : |ε 0| = 1 := by rcases hε 0 with h | h <;> simp [h]
    have h1abs : |ε 1| = 1 := by rcases hε 1 with h | h <;> simp [h]
    suffices h20 : (ε 0 + ε 1 + ε 2 + ε 3) ^ 2 + (ε 0 - ε 1 + ε 4 + ε 5) ^ 2 +
        (ε 2 - ε 3 + ε 4 - ε 5) ^ 2 ≤ 20 by linarith
    rcases hε 2 with h2 | h2 <;> rcases hε 3 with h3 | h3 <;>
      rcases hε 4 with h4 | h4 <;> rcases hε 5 with h5 | h5 <;>
      rw [h2, h3, h4, h5] <;>
      nlinarith [abs_nonneg (ε 0), abs_nonneg (ε 1),
        neg_abs_le (ε 0), le_abs_self (ε 0), neg_abs_le (ε 1), le_abs_self (ε 1)]
  · rw [hsum_sq_formula]
    norm_num

end Papers.arxiv_2609_31389
