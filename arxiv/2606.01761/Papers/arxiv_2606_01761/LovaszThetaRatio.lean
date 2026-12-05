module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Jie Ma, Oleg Pikhurko, "A note on
   the Ratio and Inertia Bounds for the $k$-Independence Number", arXiv:2606.01761,
   https://arxiv.org/abs/2606.01761. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2606_01761.SpectralPrelims

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Lovász $\vartheta(G^k)$ and the Abiad--Coutinho--Fiol Ratio Bound

This module proves Theorem~\ref{th:Theta<Ratio} and Theorem~\ref{thm:ACF-ratio} from
`paper.tex`, establishing $\vartheta(G^k) \le \mathcal{R}_k(G)$
and $\alpha_k(G) \le \mathcal{R}_k(G)$ for every regular finite simple graph $G$ and $k \ge 1$,
alongside concrete regular-graph non-vacuity and sharpness witnesses.

## Main declarations

- `Papers.arxiv_2606_01761.adjEigenvalues_zero_of_isRegularOfDegree`: for a $d$-regular
  nonempty finite simple graph, $\lambda_1(A_G) = d$.
- `Papers.arxiv_2606_01761.lovaszTheta_graphPower_le_polyRatioBound`: for a regular graph $G$ and
  any ratio-feasible polynomial $p \in \mathbb{R}_k[x]$, $\vartheta(G^k) \le \mathcal{R}^p_k(G)$.
- `Papers.arxiv_2606_01761.lovaszTheta_graphPower_le_acfRatioBound`:
  Theorem~\ref{th:Theta<Ratio}, $\vartheta(G^k) \le \mathcal{R}_k(G)$.
- `Papers.arxiv_2606_01761.distIndepNum_le_acfRatioBound`: Theorem~\ref{thm:ACF-ratio},
  $\alpha_k(G) \le \mathcal{R}_k(G)$.
- `Papers.arxiv_2606_01761.isRegularOfDegree_top_fin_three`,
  `Papers.arxiv_2606_01761.isRatioFeasiblePoly_top_fin_three_X`,
  `Papers.arxiv_2606_01761.distIndepNum_eq_acfRatioBound_top_fin_three`: concrete
  non-vacuity and tightness witness on $K_3$.

## Source correspondence

Corresponds to `paper.tex`:
- Section 1
- Section 2 (Proof of Theorem~\ref{th:Theta<Ratio})

## Formalization Notes

None.
-/

public section

open scoped Finset InnerProductSpace Matrix Polynomial

namespace Papers.arxiv_2606_01761

section RegularEigenbasis

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- For a $d$-regular nonempty finite simple graph $G$, the largest adjacency eigenvalue
$\lambda_1(A_G)$ equals $d$. -/
theorem adjEigenvalues_zero_of_isRegularOfDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = d := by
  have hnn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have hρ : (G.adjMatrix ℝ).realSpectralRadius = d :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one)
      (G.adjMatrix_mulVec_one_of_regular hreg)
  rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero, SimpleGraph.adjSpectralRadius_def, hρ]

/-- On a $d$-regular nonempty finite simple graph, there is an orthonormal eigenbasis `w` of
`G.adjMatrix ℝ` whose `0`-th vector is proportional to the all-ones vector and whose remaining
vectors are orthogonal to the all-ones vector with eigenvalues matching `G.adjEigenvalues`. -/
private lemma exists_orthonormalBasis_regular_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    ∃ w : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V),
      (∀ u : V, (w ⟨0, Fintype.card_pos⟩).ofLp u = (Real.sqrt (Fintype.card V))⁻¹) ∧
      (∀ i : Fin (Fintype.card V), 1 ≤ i.val → ∑ u : V, (w i).ofLp u = 0) ∧
      (∀ i : Fin (Fintype.card V),
        G.adjMatrix ℝ *ᵥ (w i).ofLp = G.adjEigenvalues i • (w i).ofLp) := by
  let n : ℕ := Fintype.card V
  let m : ℕ := n - 1
  have hn_pos : 0 < n := Fintype.card_pos
  have hmn : m + 1 = n := Nat.sub_add_cancel hn_pos
  let oneL : EuclideanSpace ℝ V := WithLp.toLp 2 (1 : V → ℝ)
  have hone_norm_sq : ‖oneL‖ ^ 2 = (n : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [oneL, n]
  have hone_norm : ‖oneL‖ = Real.sqrt n := by
    rw [← Real.sqrt_sq (norm_nonneg oneL), hone_norm_sq]
  have hone_ne : oneL ≠ 0 := by
    intro h0
    have h0' := congrArg (fun x : EuclideanSpace ℝ V ↦ ‖x‖) h0
    rw [norm_zero, hone_norm] at h0'
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    linarith
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin (G.adjMatrix ℝ)
  have hT_symm : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  have hT_one : T oneL = (d : ℝ) • oneL := by
    ext u
    have hrow := congrFun (G.adjMatrix_mulVec_one_of_regular hreg) u
    simpa [T, oneL, Matrix.toLpLin_apply] using hrow
  let S : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ oneL)ᗮ
  have hdimE : Module.finrank ℝ (EuclideanSpace ℝ V) = m + 1 := by
    rw [finrank_euclideanSpace]; exact hmn.symm
  have hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ V) = m + 1) := ⟨hdimE⟩
  have hdimS : Module.finrank ℝ S = m := Submodule.finrank_orthogonal_span_singleton hone_ne
  have hT_inv : ∀ x ∈ S, T x ∈ S := by
    intro x hx
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hx ⊢
    rw [hT_symm x oneL, hT_one, inner_smul_right, hx, mul_zero]
  let T_S : S →ₗ[ℝ] S := T.restrict hT_inv
  have hT_S_symm : T_S.IsSymmetric := fun x y ↦ by
    change ⟪T (x : EuclideanSpace ℝ V), (y : EuclideanSpace ℝ V)⟫_ℝ =
      ⟪(x : EuclideanSpace ℝ V), T (y : EuclideanSpace ℝ V)⟫_ℝ
    exact hT_symm x y
  let bS : OrthonormalBasis (Fin m) ℝ S := hT_S_symm.eigenvectorBasis hdimS
  let ν : Fin m → ℝ := hT_S_symm.eigenvalues hdimS
  let v₀ : EuclideanSpace ℝ V := (Real.sqrt n)⁻¹ • oneL
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      hone_norm, inv_mul_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)).ne']
  let e : Fin (m + 1) ≃ Fin n := finCongr hmn
  let vFun : Fin n → EuclideanSpace ℝ V := fun i ↦
    Fin.cases v₀ (fun j ↦ (bS j : EuclideanSpace ℝ V)) (e.symm i)
  have hv_orth : Orthonormal ℝ vFun := by
    rw [orthonormal_iff_ite]
    intro i k
    obtain ⟨i', rfl⟩ := e.surjective i
    obtain ⟨k', rfl⟩ := e.surjective k
    simp only [vFun, Equiv.symm_apply_apply]
    refine Fin.cases ?_ (fun j₁ ↦ ?_) i' <;> refine Fin.cases ?_ (fun j₂ ↦ ?_) k'
    · simp [hv₀_norm]
    · simp only [Fin.cases_zero, Fin.cases_succ, e.apply_eq_iff_eq,
        ite_eq_right (Fin.succ_ne_zero j₂).symm]
      have hj₂ : (bS j₂ : EuclideanSpace ℝ V) ∈ S := (bS j₂).2
      have hperp : ⟪oneL, (bS j₂ : EuclideanSpace ℝ V)⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp hj₂
      simp only [v₀, real_inner_smul_left, hperp, mul_zero]
    · simp only [Fin.cases_succ, Fin.cases_zero, e.apply_eq_iff_eq,
        ite_eq_right (Fin.succ_ne_zero j₁)]
      have hj₁ : (bS j₁ : EuclideanSpace ℝ V) ∈ S := (bS j₁).2
      have hperp : ⟪(bS j₁ : EuclideanSpace ℝ V), oneL⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp hj₁
      simp only [v₀, real_inner_smul_right, hperp, mul_zero]
    · simp only [Fin.cases_succ, Fin.succ_inj, e.apply_eq_iff_eq]
      have hb := orthonormal_iff_ite.mp bS.orthonormal j₁ j₂
      simpa [Submodule.coe_inner] using hb
  let w : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ V) :=
    OrthonormalBasis.mk hv_orth
      (hv_orth.linearIndependent.span_eq_top_of_card_eq_finrank'
        (by rw [Fintype.card_fin, finrank_euclideanSpace])).ge
  have hw_apply : ∀ i : Fin n, w i = vFun i :=
    fun i ↦ congrFun (OrthonormalBasis.coe_mk hv_orth _) i
  let μ : Fin n → ℝ := fun i ↦ Fin.cases (d : ℝ) ν (e.symm i)
  have hT_eig : ∀ i : Fin n, T (w i) = μ i • w i := by
    intro i
    obtain ⟨i', rfl⟩ := e.surjective i
    rw [hw_apply]
    simp only [vFun, μ, Equiv.symm_apply_apply]
    refine Fin.cases ?_ (fun j ↦ ?_) i'
    · change T v₀ = (d : ℝ) • v₀
      dsimp only [v₀]
      rw [map_smul, hT_one, smul_comm]
    · change T (bS j : EuclideanSpace ℝ V) = ν j • (bS j : EuclideanSpace ℝ V)
      have hbj := hT_S_symm.apply_eigenvectorBasis hdimS j
      exact congrArg Subtype.val hbj
  have hν_le : ∀ j : Fin m, ν j ≤ (d : ℝ) := by
    intro j
    have hbj_eig := congrArg Subtype.val (hT_S_symm.apply_eigenvectorBasis hdimS j)
    have hbj_norm : ‖(bS j : EuclideanSpace ℝ V)‖ = 1 := bS.norm_eq_one j
    have hdot_one : (bS j : EuclideanSpace ℝ V).ofLp ⬝ᵥ
        (bS j : EuclideanSpace ℝ V).ofLp = 1 := by
      have hsq := congrArg (· ^ 2) hbj_norm
      rw [PiLp.norm_sq_eq_of_L2] at hsq
      simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hsq
    have hray : (bS j : EuclideanSpace ℝ V).ofLp ⬝ᵥ
        (G.adjMatrix ℝ *ᵥ (bS j : EuclideanSpace ℝ V).ofLp) = ν j := by
      have hmv : G.adjMatrix ℝ *ᵥ (bS j : EuclideanSpace ℝ V).ofLp =
          ν j • (bS j : EuclideanSpace ℝ V).ofLp := by
        ext u
        exact congrArg (fun x : EuclideanSpace ℝ V ↦ x.ofLp u) hbj_eig
      rw [hmv, dotProduct_smul, smul_eq_mul, hdot_one, mul_one]
    have hupper := SimpleGraph.dotProduct_mulVec_le_eigenvalues₀_zero
      (G.isSymm_adjMatrix (α := ℝ)) (bS j : EuclideanSpace ℝ V).ofLp
    have hd_eq : (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        (d : ℝ) := by
      rw [← G.adjEigenvalues_def, adjEigenvalues_zero_of_isRegularOfDegree G hreg]
    rw [hray, hd_eq, hdot_one, mul_one] at hupper
    exact hupper
  have hμ_anti : Antitone μ := by
    intro a b hab
    obtain ⟨a', rfl⟩ := e.surjective a
    obtain ⟨b', rfl⟩ := e.surjective b
    have hab' : a' ≤ b' := Fin.le_def.mpr (by simpa [e] using hab)
    simp only [μ, Equiv.symm_apply_apply]
    rcases Fin.eq_zero_or_eq_succ a' with rfl | ⟨j₁, rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b' with rfl | ⟨j₂, rfl⟩
      · exact le_rfl
      · simpa using hν_le j₂
    · rcases Fin.eq_zero_or_eq_succ b' with rfl | ⟨j₂, rfl⟩
      · exact absurd hab' (Fin.not_le.mpr (Fin.succ_pos j₁))
      · simpa using hT_S_symm.eigenvalues_antitone hdimS (Fin.succ_le_succ_iff.mp hab')
  have heig_eq : hT_symm.eigenvalues finrank_euclideanSpace = μ :=
    hT_symm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace w hμ_anti hT_eig
  refine ⟨w, fun u ↦ ?_, fun i hi ↦ ?_, fun i ↦ ?_⟩
  · have h0 : e.symm ⟨0, hn_pos⟩ = 0 := by ext; rfl
    rw [hw_apply]
    simp only [vFun, h0, Fin.cases_zero, v₀, PiLp.smul_apply, smul_eq_mul, oneL, Pi.one_apply,
      mul_one, n]
  · obtain ⟨i', rfl⟩ := e.surjective i
    have hi' : 1 ≤ i'.val := by simpa [e] using hi
    rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨j, rfl⟩
    · simp at hi'
    · rw [hw_apply]
      simp only [vFun, Equiv.symm_apply_apply, Fin.cases_succ]
      have hj : (bS j : EuclideanSpace ℝ V) ∈ S := (bS j).2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hj
      simpa [oneL, PiLp.inner_apply, dotProduct] using hj
  · have hTw := hT_eig i
    have hμ_eq : μ i = G.adjEigenvalues i := by
      have hval := congrFun heig_eq i
      have hT_ev : hT_symm.eigenvalues finrank_euclideanSpace i = G.adjEigenvalues i := by
        rw [G.adjEigenvalues_def]
        rfl
      exact hval.symm.trans hT_ev
    rw [hμ_eq] at hTw
    ext u
    exact congrArg (fun x : EuclideanSpace ℝ V ↦ x.ofLp u) hTw

end RegularEigenbasis

section RatioBoundTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma aeval_mulVec_of_mulVec_eq_smul {A : Matrix V V ℝ} {v : V → ℝ} {r : ℝ}
    (hv : A *ᵥ v = r • v) (p : ℝ[X]) :
    Polynomial.aeval A p *ᵥ v = p.eval r • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, Matrix.add_mulVec, add_smul, hp, hq]
  | monomial m c =>
    have hpow : ∀ k : ℕ, (A ^ k) *ᵥ v = (r ^ k) • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul,
          ← pow_succ]
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mulVec, hpow, Polynomial.eval_monomial, smul_smul]

variable [Nonempty V]

/-- For a $d$-regular nonempty finite simple graph $G$, any $k \in \mathbb{N}$ (in particular
$k \ge 1$), and any ratio-feasible polynomial $p \in \mathbb{R}_k[x]$, it holds that
$\vartheta(G^k) \le \mathcal{R}^p_k(G)$. -/
theorem lovaszTheta_graphPower_le_polyRatioBound (G : SimpleGraph V) [DecidableRel G.Adj]
    {d k : ℕ} (hreg : G.IsRegularOfDegree d) (p : ℝ[X]) (hp : IsRatioFeasiblePoly G k p) :
    WithTop.some ((G.graphPower k).lovaszTheta) ≤ polyRatioBound G p := by
  obtain ⟨hp_deg, l, hlam, hlt⟩ := isRatioFeasiblePoly_iff.mp hp
  have hden_pos : 0 < p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) - l := sub_pos.mpr hlt
  let n : ℝ := (Fintype.card V : ℝ)
  let β : ℝ := n / (p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) - l)
  have hβ_pos : 0 < β := div_pos (Nat.cast_pos.mpr Fintype.card_pos) hden_pos
  let γ : ℝ := polyDiagMax G p
  let J : Matrix V V ℝ := Matrix.of (fun _ _ : V ↦ (1 : ℝ))
  let pA : Matrix V V ℝ := Polynomial.aeval (G.adjMatrix ℝ) p
  let X : Matrix V V ℝ := J - β • (pA - γ • (1 : Matrix V V ℝ))
  have hpA_symm : pA.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.IsHermitian.aeval G.isHermitian_adjMatrix_real p)
  have hX_symm : X.IsSymm := by
    have hJ : J.IsSymm := by ext i j; rfl
    exact hJ.sub ((hpA_symm.sub (Matrix.isSymm_one.smul γ)).smul β)
  have hX_mem : X ∈ lovaszThetaStarMatSet (G.graphPower k) := by
    refine mem_lovaszThetaStarMatSet_iff.mpr ⟨hX_symm, fun u v huv hna ↦ ?_, fun u ↦ ?_⟩
    · rw [SimpleGraph.graphPower_adj, not_and, not_le] at hna
      have hpA_uv : pA u v = 0 :=
        G.aeval_adjMatrix_apply_eq_zero_of_lt_edist (Polynomial.natDegree_le_of_degree_le hp_deg)
          (hna huv)
      simp [X, J, pA, hpA_uv, Matrix.one_apply_ne huv]
    · have hdiag_le : pA u u ≤ γ := aeval_adjMatrix_diag_le_polyDiagMax G p u
      have hnonneg : 0 ≤ β * (γ - pA u u) := mul_nonneg hβ_pos.le (sub_nonneg.mpr hdiag_le)
      simp only [X, J, pA, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith
  have hθ_le : (G.graphPower k).lovaszTheta ≤
      hX_symm.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    lovaszTheta_le_eigenvalues₀_of_mem_lovaszThetaStarMatSet hX_mem
  let R : ℝ := n * (γ - l) / (p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩) - l)
  obtain ⟨w, hw0, hw_orth, hw_eig⟩ := exists_orthonormalBasis_regular_adjMatrix G hreg
  let ξ : Fin (Fintype.card V) → ℝ := fun i ↦
    if i.val = 0 then n - β * (p.eval (G.adjEigenvalues i) - γ)
    else -β * (p.eval (G.adjEigenvalues i) - γ)
  have hX_eig : ∀ i : Fin (Fintype.card V),
      Matrix.toEuclideanLin X (w i) = ξ i • (w i) := by
    intro i
    have hpA_wi : pA *ᵥ (w i).ofLp = p.eval (G.adjEigenvalues i) • (w i).ofLp :=
      aeval_mulVec_of_mulVec_eq_smul (hw_eig i) p
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, Fintype.card_pos⟩ := Fin.ext hi0
      have hJ_wi : J *ᵥ (w i).ofLp = n • (w i).ofLp := by
        ext u
        simp only [J, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, Pi.smul_apply,
          smul_eq_mul, hi_eq, hw0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
      ext u
      have hrow : (X *ᵥ (w i).ofLp) u = (ξ i • (w i).ofLp) u := by
        have hJ_u := congrFun hJ_wi u
        have hpA_u := congrFun hpA_wi u
        simp only [X, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, ξ, hi0, ↓reduceIte] at hJ_u hpA_u ⊢
        rw [hJ_u, hpA_u]
        ring
      simpa [Matrix.toLpLin_apply] using hrow
    · have hi_ge : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr hi0
      have hsum0 : ∑ v : V, (w i).ofLp v = 0 := hw_orth i hi_ge
      have hJ_wi : J *ᵥ (w i).ofLp = 0 := by
        ext u
        simp [J, Matrix.mulVec, dotProduct, hsum0]
      ext u
      have hrow : (X *ᵥ (w i).ofLp) u = (ξ i • (w i).ofLp) u := by
        have hJ_u := congrFun hJ_wi u
        have hpA_u := congrFun hpA_wi u
        simp only [X, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, ξ, hi0, ↓reduceIte] at hJ_u hpA_u ⊢
        rw [hJ_u, hpA_u]
        simp only [Pi.zero_apply, zero_sub]
        ring
      simpa [Matrix.toLpLin_apply] using hrow
  have hξ_le : ∀ i : Fin (Fintype.card V), ξ i ≤ R := by
    intro i
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, Fintype.card_pos⟩ := Fin.ext hi0
      have hR_eq : n - β * (p.eval (G.adjEigenvalues i) - γ) = R := by
        rw [hi_eq]
        let p0 : ℝ := p.eval (G.adjEigenvalues ⟨0, Fintype.card_pos⟩)
        change n - (n / (p0 - l)) * (p0 - γ) = n * (γ - l) / (p0 - l)
        have hne : p0 - l ≠ 0 := hden_pos.ne'
        rw [div_mul_eq_mul_div, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
        ring
      simp only [ξ, hi0, ↓reduceIte, hR_eq, le_refl]
    · have hi_ge : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr hi0
      have hl_le : l ≤ p.eval (G.adjEigenvalues i) := by
        have hwt := polyEigRestMin_le_eval G p hi_ge
        rwa [hlam, WithTop.coe_le_coe] at hwt
      have hR_eq : -β * (l - γ) = R := by
        dsimp [β, R]
        ring
      simp only [ξ, hi0, ↓reduceIte, ← hR_eq]
      have hmul : β * (l - γ) ≤ β * (p.eval (G.adjEigenvalues i) - γ) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hl_le γ) hβ_pos.le
      linarith
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let hXH : X.IsHermitian := hX_symm.isHermitian
  let uL : EuclideanSpace ℝ V := hXH.eigenvectorBasis (e ⟨0, Fintype.card_pos⟩)
  have huL_norm : ‖uL‖ = 1 :=
    hXH.eigenvectorBasis.norm_eq_one (e ⟨0, Fintype.card_pos⟩)
  have huL_eig : Matrix.toEuclideanLin X uL =
      hXH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • uL := by
    ext v
    have hmul := hXH.mulVec_eigenvectorBasis (e ⟨0, Fintype.card_pos⟩)
    have hev : hXH.eigenvalues (e ⟨0, Fintype.card_pos⟩) =
        hXH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    rw [hev] at hmul
    exact congrFun hmul v
  have hinner_eq : RCLike.re ⟪Matrix.toEuclideanLin X uL, uL⟫_ℝ =
      hXH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [huL_eig, real_inner_smul_left, real_inner_self_eq_norm_sq, huL_norm]
    simp
  have huL_span : uL ∈ w.spanIndices Set.univ :=
    (OrthonormalBasis.mem_spanIndices_iff w).mpr fun i hi ↦ (hi (Set.mem_univ i)).elim
  have hinner_le : RCLike.re ⟪Matrix.toEuclideanLin X uL, uL⟫_ℝ ≤ R * ‖uL‖ ^ 2 :=
    LinearMap.re_inner_le_of_eigenbasis (Matrix.toEuclideanLin X) w hX_eig
      (s := Set.univ) (fun i _ ↦ hξ_le i) huL_span
  rw [hinner_eq, huL_norm, one_pow, mul_one] at hinner_le
  rw [polyRatioBound_eq_coe G hlam hlt]
  exact WithTop.coe_le_coe.mpr (hθ_le.trans hinner_le)

/-- For every nonempty regular finite simple graph $G$ and every $k \in \mathbb{N}$ (in
particular $k \ge 1$), it holds that $\vartheta(G^k) \le \mathcal{R}_k(G)$. -/
theorem lovaszTheta_graphPower_le_acfRatioBound (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (k : ℕ) :
    WithTop.some ((G.graphPower k).lovaszTheta) ≤ acfRatioBound G k :=
  (coe_le_acfRatioBound_iff G k ((G.graphPower k).lovaszTheta)).mpr fun p hp ↦
    lovaszTheta_graphPower_le_polyRatioBound G hreg p hp

/-- For every nonempty regular finite simple graph $G$ and every $k \in \mathbb{N}$ (in
particular $k \ge 1$), it holds that $\alpha_k(G) \le \mathcal{R}_k(G)$. -/
theorem distIndepNum_le_acfRatioBound (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (k : ℕ) :
    WithTop.some ((G.distIndepNum k : ℝ)) ≤ acfRatioBound G k := by
  have h1 : WithTop.some ((G.distIndepNum k : ℝ)) ≤
      WithTop.some ((G.graphPower k).lovaszTheta) := by
    rw [WithTop.coe_le_coe, G.distIndepNum_def]
    exact (G.graphPower k).indepNum_le_lovaszTheta
  exact h1.trans (lovaszTheta_graphPower_le_acfRatioBound G hreg k)

end RatioBoundTheorem

/-! ### Concrete Non-Vacuity and Tightness Witness on $K_3$ -/

section Witnesses

private lemma adjEigenvalues_top_fin_three_zero :
    (⊤ : SimpleGraph (Fin 3)).adjEigenvalues 0 = 2 := by
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := by
    intro v; fin_cases v <;> decide
  simpa using adjEigenvalues_zero_of_isRegularOfDegree (⊤ : SimpleGraph (Fin 3)) hreg

private lemma adjEigenvalues_top_fin_three_rest (i : Fin 3) (hi : 1 ≤ i.val) :
    (⊤ : SimpleGraph (Fin 3)).adjEigenvalues i = -1 := by
  have hchar : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C (-1)) ^ 2 := by
    have hdet : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).charmatrix =
        Matrix.of fun a b : Fin 3 ↦
          if a = b then Polynomial.X else (-1 : ℝ[X]) := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [Matrix.charmatrix_apply_eq]
      · simp [Matrix.charmatrix_apply_ne, hab]
    rw [Matrix.charpoly, hdet, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte,
      show (0 : Fin 3) = 1 ↔ False by decide, show (1 : Fin 3) = 0 ↔ False by decide,
      show (0 : Fin 3) = 2 ↔ False by decide, show (2 : Fin 3) = 0 ↔ False by decide,
      show (1 : Fin 3) = 2 ↔ False by decide, show (2 : Fin 3) = 1 ↔ False by decide]
    simp only [map_ofNat, map_neg, map_one]
    ring
  have hroots : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).charpoly.roots = {2, -1, -1} := by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 2)
      (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (-1)))),
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have heig_roots := (⊤ : SimpleGraph (Fin 3)).roots_charpoly_adjMatrix_real
  have hsum : ∑ j : Fin (Fintype.card (Fin 3)),
      (⊤ : SimpleGraph (Fin 3)).adjEigenvalues j = 0 :=
    (⊤ : SimpleGraph (Fin 3)).sum_adjEigenvalues_eq_zero
  have hprod : ∏ j : Fin (Fintype.card (Fin 3)),
      (⊤ : SimpleGraph (Fin 3)).adjEigenvalues j = 2 := by
    have hmult : Multiset.map (⊤ : SimpleGraph (Fin 3)).adjEigenvalues Finset.univ.val =
        ({2, -1, -1} : Multiset ℝ) := by
      rw [← hroots]
      exact heig_roots.symm
    have hmp := congrArg Multiset.prod hmult
    change ∏ j : Fin (Fintype.card (Fin 3)), (⊤ : SimpleGraph (Fin 3)).adjEigenvalues j =
      ({2, -1, -1} : Multiset ℝ).prod at hmp
    rw [hmp]
    norm_num
  have h0 : (⊤ : SimpleGraph (Fin 3)).adjEigenvalues 0 = 2 := adjEigenvalues_top_fin_three_zero
  have h12_sum : (⊤ : SimpleGraph (Fin 3)).adjEigenvalues 1 +
      (⊤ : SimpleGraph (Fin 3)).adjEigenvalues 2 = -2 := by
    let f : Fin 3 → ℝ := (⊤ : SimpleGraph (Fin 3)).adjEigenvalues
    have hs : ∑ j : Fin 3, f j = 0 := hsum
    rw [Fin.sum_univ_three] at hs
    have hf0 : f 0 = 2 := h0
    change f 1 + f 2 = -2
    linarith
  have h12_prod : (⊤ : SimpleGraph (Fin 3)).adjEigenvalues 1 *
      (⊤ : SimpleGraph (Fin 3)).adjEigenvalues 2 = 1 := by
    let f : Fin 3 → ℝ := (⊤ : SimpleGraph (Fin 3)).adjEigenvalues
    have hp : ∏ j : Fin 3, f j = 2 := hprod
    rw [Fin.prod_univ_three] at hp
    have hf0 : f 0 = 2 := h0
    change f 1 * f 2 = 1
    rw [hf0] at hp
    linarith
  have hsq : ((⊤ : SimpleGraph (Fin 3)).adjEigenvalues 1 -
      (⊤ : SimpleGraph (Fin 3)).adjEigenvalues 2) ^ 2 = 0 := by nlinarith
  have heq12 : (⊤ : SimpleGraph (Fin 3)).adjEigenvalues 1 =
      (⊤ : SimpleGraph (Fin 3)).adjEigenvalues 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have h1_val : (⊤ : SimpleGraph (Fin 3)).adjEigenvalues 1 = -1 := by linarith
  have h2_val : (⊤ : SimpleGraph (Fin 3)).adjEigenvalues 2 = -1 := by linarith
  fin_cases i
  · contradiction
  · exact h1_val
  · exact h2_val

/-- $K_3 = \top : \mathrm{SimpleGraph}\;(\mathrm{Fin}\;3)$ is $2$-regular. -/
theorem isRegularOfDegree_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := by
  intro v; fin_cases v <;> decide

/-- On $K_3$ with $k = 1$, the polynomial $p(x) = x$ satisfies `IsRatioFeasiblePoly`. -/
theorem isRatioFeasiblePoly_top_fin_three_X :
    IsRatioFeasiblePoly (⊤ : SimpleGraph (Fin 3)) 1 (Polynomial.X : ℝ[X]) := by
  rw [isRatioFeasiblePoly_iff]
  refine ⟨by simp, -1, ?_, ?_⟩
  · rw [polyEigRestMin_def]
    have hs : (Finset.univ.filter fun i : Fin (Fintype.card (Fin 3)) ↦ 1 ≤ i.val) = {1, 2} := by
      ext i; fin_cases i <;> decide
    rw [hs, Finset.inf_insert, Finset.inf_singleton]
    have h1 : (⊤ : SimpleGraph (Fin 3)).adjEigenvalues 1 = -1 :=
      adjEigenvalues_top_fin_three_rest 1 (by decide)
    have h2 : (⊤ : SimpleGraph (Fin 3)).adjEigenvalues 2 = -1 :=
      adjEigenvalues_top_fin_three_rest 2 (by decide)
    simp only [Polynomial.eval_X]
    rw [h1, h2, min_self]
  · simp only [Polynomial.eval_X]
    rw [show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin 3))) = 0 from rfl,
      adjEigenvalues_top_fin_three_zero]
    norm_num

/-- On $K_3$ with $k = 1$, $\alpha_1(K_3) = \vartheta(K_3) = \mathcal{R}_1(K_3) = 1$,
witnessing joint non-vacuity and sharpness of the ratio-bound inequalities. -/
theorem distIndepNum_eq_acfRatioBound_top_fin_three :
    WithTop.some (((⊤ : SimpleGraph (Fin 3)).distIndepNum 1 : ℕ) : ℝ) =
      acfRatioBound (⊤ : SimpleGraph (Fin 3)) 1 ∧
      WithTop.some (((⊤ : SimpleGraph (Fin 3)).graphPower 1).lovaszTheta) =
        acfRatioBound (⊤ : SimpleGraph (Fin 3)) 1 ∧
      acfRatioBound (⊤ : SimpleGraph (Fin 3)) 1 = WithTop.some (1 : ℝ) := by
  have hreg := isRegularOfDegree_top_fin_three
  have hfeas := isRatioFeasiblePoly_top_fin_three_X
  have hpoly : polyRatioBound (⊤ : SimpleGraph (Fin 3)) (Polynomial.X : ℝ[X]) =
      WithTop.some (1 : ℝ) := by
    have hlam : polyEigRestMin (⊤ : SimpleGraph (Fin 3)) (Polynomial.X : ℝ[X]) =
        WithTop.some (-1 : ℝ) := by
      rw [polyEigRestMin_def]
      have hs : (Finset.univ.filter fun i : Fin (Fintype.card (Fin 3)) ↦ 1 ≤ i.val) =
          {1, 2} := by ext i; fin_cases i <;> decide
      rw [hs, Finset.inf_insert, Finset.inf_singleton]
      have h1 : (⊤ : SimpleGraph (Fin 3)).adjEigenvalues 1 = -1 :=
        adjEigenvalues_top_fin_three_rest 1 (by decide)
      have h2 : (⊤ : SimpleGraph (Fin 3)).adjEigenvalues 2 = -1 :=
        adjEigenvalues_top_fin_three_rest 2 (by decide)
      simp only [Polynomial.eval_X]
      rw [h1, h2, min_self]
    have h0 : (⊤ : SimpleGraph (Fin 3)).adjEigenvalues ⟨0, Fintype.card_pos⟩ = 2 :=
      adjEigenvalues_top_fin_three_zero
    have hlt : (-1 : ℝ) < (Polynomial.X : ℝ[X]).eval
        ((⊤ : SimpleGraph (Fin 3)).adjEigenvalues ⟨0, Fintype.card_pos⟩) := by
      rw [Polynomial.eval_X, h0]
      norm_num
    rw [polyRatioBound_eq_coe _ hlam hlt]
    have hW : polyDiagMax (⊤ : SimpleGraph (Fin 3)) (Polynomial.X : ℝ[X]) = 0 := by
      refine le_antisymm ?_ ?_
      · rw [polyDiagMax_le_iff]
        intro u; simp
      · have hle := aeval_adjMatrix_diag_le_polyDiagMax (⊤ : SimpleGraph (Fin 3))
          (Polynomial.X : ℝ[X]) 0
        simpa using hle
    rw [hW, Polynomial.eval_X, h0]
    norm_num
  have hacf_le : acfRatioBound (⊤ : SimpleGraph (Fin 3)) 1 ≤ WithTop.some (1 : ℝ) :=
    (acfRatioBound_le_polyRatioBound _ hfeas).trans_eq hpoly
  have halpha : ((⊤ : SimpleGraph (Fin 3)).distIndepNum 1 : ℝ) = 1 := by
    rw [SimpleGraph.distIndepNum_top (by decide)]
    norm_num
  have hle_alpha : WithTop.some (1 : ℝ) ≤ acfRatioBound (⊤ : SimpleGraph (Fin 3)) 1 := by
    have h := distIndepNum_le_acfRatioBound (⊤ : SimpleGraph (Fin 3)) hreg 1
    rwa [halpha] at h
  have hacf_eq : acfRatioBound (⊤ : SimpleGraph (Fin 3)) 1 = WithTop.some (1 : ℝ) :=
    le_antisymm hacf_le hle_alpha
  have htheta : ((⊤ : SimpleGraph (Fin 3)).graphPower 1).lovaszTheta = 1 := by
    rw [SimpleGraph.graphPower_top le_rfl, SimpleGraph.lovaszTheta_top]
  refine ⟨?_, ?_, hacf_eq⟩
  · rw [halpha, hacf_eq]
  · rw [htheta, hacf_eq]

end Witnesses

end Papers.arxiv_2606_01761
