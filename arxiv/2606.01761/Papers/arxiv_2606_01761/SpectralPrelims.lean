module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Jie Ma, Oleg Pikhurko, "A note on
   the Ratio and Inertia Bounds for the $k$-Independence Number", arXiv:2606.01761,
   https://arxiv.org/abs/2606.01761. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2606_01761.Defs
public import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectral Preliminaries and Lovász $\vartheta$ Matrix Formulations

This module proves the Hermitian eigenvalue perturbation and rank-1 interlacing lemmas from
Section 2 of `paper.tex`, threshold-counting consequences of
descending interlacing, and the equivalence of `SimpleGraph.lovaszTheta` with the minimum
largest eigenvalue formulations over $\mathcal{L}_G$ and $\mathcal{L}^*_G$.

## Main declarations

- `Papers.arxiv_2606_01761.posSemidef_iff_eigenvalues₀_last_nonneg`: characterization of
  positive semidefiniteness via nonnegativity of $\lambda_n(X)$.
- `Papers.arxiv_2606_01761.eigenvalues₀_add_le_of_posSemidef`: PSD eigenvalue monotonicity
  $\lambda_i(X) \le \lambda_i(X + Y)$ (Corollary `cor: psd_perturbation`).
- `Papers.arxiv_2606_01761.interlacesDesc_add_of_posSemidef_rank_le_one`,
  `Papers.arxiv_2606_01761.interlacesDesc_add_of_posSemidef_rank_eq_one`: rank-1 PSD
  interlacing (Corollary `cor: rank1_interlace`).
- `Papers.arxiv_2606_01761.InterlacesDesc.card_eigenvalues₀_ge_le`,
  `Papers.arxiv_2606_01761.InterlacesDesc.card_eigenvalues₀_ge_le_add_one`: threshold-count
  comparison under descending interlacing.
- `Papers.arxiv_2606_01761.lovaszTheta_le_eigenvalues₀_of_mem_lovaszThetaMatSet`,
  `Papers.arxiv_2606_01761.lovaszTheta_le_eigenvalues₀_of_mem_lovaszThetaStarMatSet`,
  `Papers.arxiv_2606_01761.exists_mem_lovaszThetaMatSet_eigenvalues₀_eq_lovaszTheta`,
  `Papers.arxiv_2606_01761.lovaszTheta_eq_sInf_lovaszThetaMatSet`,
  `Papers.arxiv_2606_01761.lovaszTheta_eq_sInf_lovaszThetaStarMatSet`: equivalence of
  `SimpleGraph.lovaszTheta` with `\eqref{eq:Theta1}` and `\eqref{eq:Theta=Min}`.

## Source correspondence

Corresponds to `paper.tex`:
- Section 1 (`\eqref{eq:Theta1}`)
- Section 2 (`\label{cor: psd_perturbation}`,
  `\eqref{eq:Theta=Min}`)

## Formalization Notes

None.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2606_01761

/-! ### 1. Positive Semidefinite Perturbations and Rank-1 Interlacing -/

section EigenvalueInterlacing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A real Hermitian matrix on a nonempty finite type is positive semidefinite if and only if
its smallest eigenvalue $\lambda_n(X)$ is nonnegative. -/
theorem posSemidef_iff_eigenvalues₀_last_nonneg [Nonempty V] {X : Matrix V V ℝ}
    (hX : X.IsHermitian) :
    X.PosSemidef ↔
      0 ≤ hX.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  refine ⟨fun hpsd ↦ hpsd.eigenvalues₀_nonneg _, fun hlast ↦ ?_⟩
  rw [hX.posSemidef_iff_eigenvalues_nonneg]
  intro u
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hu : hX.eigenvalues u = hX.eigenvalues₀ (e.symm u) := by
    conv_lhs => rw [← e.apply_symm_apply u, hX.eigenvalues_apply_equivOfCardEq]
  rw [hu]
  exact hlast.trans (hX.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (e.symm u).is_lt))

/-- PSD perturbation monotonicity: if $Y$ is positive semidefinite, then
$\lambda_i(X) \le \lambda_i(X + Y)$ for every index $i$. -/
theorem eigenvalues₀_add_le_of_posSemidef {X Y : Matrix V V ℝ} (hX : X.IsHermitian)
    (hY : Y.PosSemidef) (i : Fin (Fintype.card V)) :
    hX.eigenvalues₀ i ≤ (hX.add hY.isHermitian).eigenvalues₀ i := by
  have hn : 0 < Fintype.card V := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hweyl := hX.le_eigenvalues₀_add hY.isHermitian (i := i) (j := last) (k := i)
    (by dsimp [last]; omega)
  have hlast : 0 ≤ hY.isHermitian.eigenvalues₀ last := hY.eigenvalues₀_nonneg last
  linarith

/-- If $Y$ is positive semidefinite of rank at most $1$, then $X + Y$ interlaces $X$ in descending
order. -/
theorem interlacesDesc_add_of_posSemidef_rank_le_one {X Y : Matrix V V ℝ} (hX : X.IsHermitian)
    (hY : Y.PosSemidef) (hr : Y.rank ≤ 1) :
    InterlacesDesc (hX.add hY.isHermitian) hX := by
  rw [interlacesDesc_iff]
  refine ⟨fun i ↦ eigenvalues₀_add_le_of_posSemidef hX hY i, fun i hi ↦ ?_⟩
  have hrank : ((X + Y) - X).rank ≤ 1 := by simpa only [add_sub_cancel_left] using hr
  exact (hX.add hY.isHermitian).eigenvalues₀_le_of_rank_sub_le hX hrank
    (i := i) (k := ⟨i.val + 1, hi⟩) le_rfl

/-- Rank-1 PSD interlacing: if $Y$ is positive semidefinite of rank $1$, then $X + Y$ interlaces $X$
in descending order. -/
theorem interlacesDesc_add_of_posSemidef_rank_eq_one {X Y : Matrix V V ℝ} (hX : X.IsHermitian)
    (hY : Y.PosSemidef) (hr : Y.rank = 1) :
    InterlacesDesc (hX.add hY.isHermitian) hX :=
  interlacesDesc_add_of_posSemidef_rank_le_one hX hY hr.le

/-- If $X$ interlaces $Y$ in descending order, then for every threshold $t \in \mathbb{R}$,
$|\{i \mid \lambda_i(Y) \ge t\}| \le |\{i \mid \lambda_i(X) \ge t\}|$. -/
theorem InterlacesDesc.card_eigenvalues₀_ge_le {X Y : Matrix V V ℝ} {hX : X.IsHermitian}
    {hY : Y.IsHermitian} (h : InterlacesDesc hX hY) (t : ℝ) :
    #{i : Fin (Fintype.card V) | t ≤ hY.eigenvalues₀ i} ≤
      #{i : Fin (Fintype.card V) | t ≤ hX.eigenvalues₀ i} := by
  have hle := (interlacesDesc_iff hX hY).mp h |>.1
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans (hle i)⟩

/-- If $X$ interlaces $Y$ in descending order, then for every threshold $t \in \mathbb{R}$,
$|\{i \mid \lambda_i(X) \ge t\}| \le |\{i \mid \lambda_i(Y) \ge t\}| + 1$. -/
theorem InterlacesDesc.card_eigenvalues₀_ge_le_add_one {X Y : Matrix V V ℝ} {hX : X.IsHermitian}
    {hY : Y.IsHermitian} (h : InterlacesDesc hX hY) (t : ℝ) :
    #{i : Fin (Fintype.card V) | t ≤ hX.eigenvalues₀ i} ≤
      #{i : Fin (Fintype.card V) | t ≤ hY.eigenvalues₀ i} + 1 := by
  have hshift := (interlacesDesc_iff hX hY).mp h |>.2
  let sX : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter fun i ↦ t ≤ hX.eigenvalues₀ i
  let sY : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter fun i ↦ t ≤ hY.eigenvalues₀ i
  have himg_sub : sX.image Fin.val ⊆ insert (0 : ℕ) (sY.image fun j ↦ j.val + 1) := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_filter] at hi
    by_cases hi0 : i.val = 0
    · rw [hi0]
      exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
      let j : Fin (Fintype.card V) := ⟨i.val - 1, by omega⟩
      have hsucc : j.val + 1 < Fintype.card V := by dsimp [j]; omega
      have hle_j : t ≤ hY.eigenvalues₀ j := by
        have hij : (⟨j.val + 1, hsucc⟩ : Fin (Fintype.card V)) = i := Fin.ext (by dsimp [j]; omega)
        calc t ≤ hX.eigenvalues₀ i := hi.2
          _ = hX.eigenvalues₀ ⟨j.val + 1, hsucc⟩ := by rw [hij]
          _ ≤ hY.eigenvalues₀ j := hshift j hsucc
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle_j⟩, by dsimp [j]; omega⟩
  calc sX.card = (sX.image Fin.val).card :=
        (Finset.card_image_of_injective sX Fin.val_injective).symm
    _ ≤ (insert (0 : ℕ) (sY.image fun j ↦ j.val + 1)).card := Finset.card_le_card himg_sub
    _ ≤ (sY.image fun j ↦ j.val + 1).card + 1 := Finset.card_insert_le _ _
    _ ≤ sY.card + 1 := Nat.add_le_add_right Finset.card_image_le 1

end EigenvalueInterlacing

/-! ### 2. Lovász $\vartheta$ Matrix Formulations -/

section LovaszThetaFormulations

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exists_unit_eigenvector_eigenvalues₀ {X : Matrix V V ℝ} (hX : X.IsSymm)
    (k : Fin (Fintype.card V)) :
    ∃ u : V → ℝ, u ⬝ᵥ u = 1 ∧ X *ᵥ u = hX.isHermitian.eigenvalues₀ k • u := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  refine ⟨(hX.isHermitian.eigenvectorBasis (e k)).ofLp, ?_, ?_⟩
  · have hsq := congrArg (· ^ 2) (hX.isHermitian.eigenvectorBasis.norm_eq_one (e k))
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_pow] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    simpa only [dotProduct, sq] using hsq
  · have h := hX.isHermitian.mulVec_eigenvectorBasis (e k)
    rwa [hX.isHermitian.eigenvalues_apply_equivOfCardEq] at h

variable [Nonempty V]

/-- Every matrix $X \in \mathcal{L}_G$ satisfies $\vartheta(G) \le \lambda_1(X)$. -/
theorem lovaszTheta_le_eigenvalues₀_of_mem_lovaszThetaMatSet {G : SimpleGraph V}
    {X : Matrix V V ℝ} (hX : X ∈ lovaszThetaMatSet G) :
    G.lovaszTheta ≤ hX.1.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rcases mem_lovaszThetaMatSet_iff.mp hX with ⟨hX_symm, hX_one⟩
  let μ : ℝ := hX_symm.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  let J : Matrix V V ℝ := Matrix.of (fun _ _ : V ↦ (1 : ℝ))
  let M : Matrix V V ℝ := (μ • (1 : Matrix V V ℝ) - X) + J
  have hM_sub_psd : (M - J).PosSemidef := by
    have hMJ_eq : M - J = μ • (1 : Matrix V V ℝ) - X := add_sub_cancel_right _ _
    rw [hMJ_eq]
    have hHerm : (μ • (1 : Matrix V V ℝ) - X).IsHermitian :=
      (Matrix.isHermitian_one.smul (IsSelfAdjoint.all μ)).sub hX_symm.isHermitian
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
    have hray := SimpleGraph.dotProduct_mulVec_le_eigenvalues₀_zero hX_symm x
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, star_trivial]
    linarith
  refine G.lovaszTheta_le_of_dual_certificate (M := M) (t := μ) (fun u ↦ ?_) (fun u v huv hna ↦ ?_)
    hM_sub_psd
  · simp only [M, J, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Matrix.of_apply, hX_one u u (Or.inl rfl)]
    linarith
  · simp only [M, J, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne huv, smul_zero, zero_sub, Matrix.of_apply, hX_one u v (Or.inr hna)]
    ring

/-- Every matrix $X \in \mathcal{L}^*_G$ satisfies $\vartheta(G) \le \lambda_1(X)$, proved by
replacing diagonal entries with $1$ to land in $\mathcal{L}_G$ and applying PSD perturbation. -/
theorem lovaszTheta_le_eigenvalues₀_of_mem_lovaszThetaStarMatSet {G : SimpleGraph V}
    {X : Matrix V V ℝ} (hX : X ∈ lovaszThetaStarMatSet G) :
    G.lovaszTheta ≤ hX.1.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rcases mem_lovaszThetaStarMatSet_iff.mp hX with ⟨hX_symm, hX_off, hX_diag⟩
  let X' : Matrix V V ℝ := Matrix.of fun i j : V ↦ if i = j then (1 : ℝ) else X i j
  have hX'_symm : X'.IsSymm := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [X']
    · have hji : j ≠ i := fun h ↦ hij h.symm
      simp only [X', Matrix.transpose_apply, Matrix.of_apply, hij, hji, ↓reduceIte]
      exact hX_symm.apply i j
  have hX'_mem : X' ∈ lovaszThetaMatSet G := by
    refine mem_lovaszThetaMatSet_iff.mpr ⟨hX'_symm, fun i j hij ↦ ?_⟩
    by_cases heq : i = j
    · simp [X', heq]
    · have hna : ¬ G.Adj i j := hij.resolve_left heq
      simp [X', heq, hX_off i j heq hna]
  let D : Matrix V V ℝ := Matrix.diagonal fun i : V ↦ X i i - 1
  have hD_psd : D.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isSymm_diagonal (fun i : V ↦ X i i - 1)).isHermitian fun x ↦ ?_
    simp only [D, dotProduct, Matrix.mulVec_diagonal, star_trivial]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    nlinarith [mul_self_nonneg (x i), hX_diag i]
  have hadd : X' + D = X := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [X', D]
    · simp [X', D, hij, Matrix.diagonal_apply_ne]
  have hlam := eigenvalues₀_add_le_of_posSemidef hX'_symm.isHermitian hD_psd ⟨0, Fintype.card_pos⟩
  have hcongr : ∀ {A B : Matrix V V ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian),
      hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rintro A _ rfl _ _; rfl
  exact (lovaszTheta_le_eigenvalues₀_of_mem_lovaszThetaMatSet hX'_mem).trans
    (hlam.trans_eq (hcongr hadd _ _))

/-- There exists $X \in \mathcal{L}_G$ attaining $\lambda_1(X) = \vartheta(G)$. -/
theorem exists_mem_lovaszThetaMatSet_eigenvalues₀_eq_lovaszTheta (G : SimpleGraph V) :
    ∃ (X : Matrix V V ℝ) (hX : X ∈ lovaszThetaMatSet G),
      hX.1.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = G.lovaszTheta := by
  obtain ⟨C, hC_psd, hC_diag, hC_off, hCJ_psd⟩ := G.exists_dual_certificate_eq_lovaszTheta
  let J : Matrix V V ℝ := Matrix.of (fun _ _ : V ↦ (1 : ℝ))
  let X : Matrix V V ℝ := G.lovaszTheta • (1 : Matrix V V ℝ) - C + J
  have hX_symm : X.IsSymm := by
    have hC_symm : C.IsSymm := Matrix.isHermitian_iff_isSymm.mp hC_psd.isHermitian
    have hJ_symm : J.IsSymm := by ext i j; rfl
    exact ((Matrix.isSymm_one.smul _).sub hC_symm).add hJ_symm
  have hX_mem : X ∈ lovaszThetaMatSet G := by
    refine mem_lovaszThetaMatSet_iff.mpr ⟨hX_symm, fun i j hij ↦ ?_⟩
    rcases hij with rfl | hna
    · simp [X, J, hC_diag i]
    · by_cases hij_eq : i = j
      · subst hij_eq; simp [X, J, hC_diag i]
      · simp [X, J, Matrix.one_apply_ne hij_eq, hC_off i j hij_eq hna]
  refine ⟨X, hX_mem, le_antisymm ?_ (lovaszTheta_le_eigenvalues₀_of_mem_lovaszThetaMatSet hX_mem)⟩
  obtain ⟨u, hu_norm, hu_eig⟩ :=
    exists_unit_eigenvector_eigenvalues₀ hX_mem.1 ⟨0, Fintype.card_pos⟩
  have hCJ_eq : C - J = G.lovaszTheta • (1 : Matrix V V ℝ) - X := by
    ext i j
    simp only [X, J, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul]
    ring
  have hnonneg : 0 ≤ u ⬝ᵥ ((C - J) *ᵥ u) := by
    simpa only [star_trivial] using hCJ_psd.dotProduct_mulVec_nonneg u
  rw [hCJ_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, hu_eig, dotProduct_smul, smul_eq_mul, smul_eq_mul, hu_norm, mul_one,
    mul_one] at hnonneg
  linarith

/-- Equivalence of `SimpleGraph.lovaszTheta` with the minimum largest eigenvalue over
$\mathcal{L}_G$: $\vartheta(G) = \min \{\lambda_1(X) \mid X \in \mathcal{L}_G\}$. -/
theorem lovaszTheta_eq_sInf_lovaszThetaMatSet (G : SimpleGraph V) :
    G.lovaszTheta =
      sInf {r : ℝ | ∃ (X : Matrix V V ℝ) (hX : X ∈ lovaszThetaMatSet G),
        r = hX.1.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩} := by
  obtain ⟨X₀, hX₀, hX₀_eq⟩ := exists_mem_lovaszThetaMatSet_eigenvalues₀_eq_lovaszTheta G
  refine le_antisymm ?_ ?_
  · exact le_csInf ⟨_, X₀, hX₀, rfl⟩ fun _ ⟨_, hX, hr⟩ ↦
      hr ▸ lovaszTheta_le_eigenvalues₀_of_mem_lovaszThetaMatSet hX
  · exact csInf_le ⟨G.lovaszTheta, fun _ ⟨_, hX, hr⟩ ↦
      hr ▸ lovaszTheta_le_eigenvalues₀_of_mem_lovaszThetaMatSet hX⟩ ⟨X₀, hX₀, hX₀_eq.symm⟩

/-- Equivalence of `SimpleGraph.lovaszTheta` with the minimum largest eigenvalue over
$\mathcal{L}^*_G$: $\vartheta(G) = \min \{\lambda_1(X) \mid X \in \mathcal{L}^*_G\}$. -/
theorem lovaszTheta_eq_sInf_lovaszThetaStarMatSet (G : SimpleGraph V) :
    G.lovaszTheta =
      sInf {r : ℝ | ∃ (X : Matrix V V ℝ) (hX : X ∈ lovaszThetaStarMatSet G),
        r = hX.1.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩} := by
  obtain ⟨X₀, hX₀, hX₀_eq⟩ := exists_mem_lovaszThetaMatSet_eigenvalues₀_eq_lovaszTheta G
  have hX₀_star := lovaszThetaMatSet_subset_lovaszThetaStarMatSet G hX₀
  refine le_antisymm ?_ ?_
  · exact le_csInf ⟨_, X₀, hX₀_star, rfl⟩ fun _ ⟨_, hX, hr⟩ ↦
      hr ▸ lovaszTheta_le_eigenvalues₀_of_mem_lovaszThetaStarMatSet hX
  · exact csInf_le ⟨G.lovaszTheta, fun _ ⟨_, hX, hr⟩ ↦
      hr ▸ lovaszTheta_le_eigenvalues₀_of_mem_lovaszThetaStarMatSet hX⟩ ⟨X₀, hX₀_star, hX₀_eq.symm⟩

end LovaszThetaFormulations

end Papers.arxiv_2606_01761
