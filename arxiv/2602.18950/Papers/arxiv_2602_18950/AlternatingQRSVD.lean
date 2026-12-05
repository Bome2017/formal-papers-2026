module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Maly, Korbinian Neuner, Samarth
   Vadia, "Efficient computation of the singular value decomposition with linear photonic
   circuits", arXiv:2602.18950 (v2), https://arxiv.org/abs/2602.18950. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18950.AlternatingQRSVDSeq

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Topology.Instances.Matrix

/-!
# Single-Limit Convergence of Alternating QR-SVD (Lemma 2.1)

Proves the unconditional single-limit convergence theorem (Lemma 2.1) for the alternating QR/LQ
singular value decomposition iteration (Algorithm 1) of Maly, Neuner, and Vadia
(`arXiv:2602.18950v2`) under standard Lean axioms, together with unconditional convergence on
invertible square matrices and concrete verification on `Matrix.of ![![2, 1], ![1, 1]]`.

## Main declarations

* `Papers.arxiv_2602_18950.lemma_2_1_qrSVD_convergence`: unconditional single-limit convergence
  of `(U, sigma, V)` in `Matrix.spectralNorm` whenever `sigma` converges, valid for arbitrary
  rectangular dimensions, repeated singular values, and rank deficiency.
* `Papers.arxiv_2602_18950.qrSVDSeq_sigma_converges_of_isUnit`: unconditional convergence of
  `(qrSVDSeq A t).sigma` in `Matrix.spectralNorm` for every invertible square matrix `A`.
* `Papers.arxiv_2602_18950.qrSVDSeq_converges_fin_two_example`: concrete non-vacuity verification
  of unconditional joint `(U, sigma, V)` convergence on `Matrix.of ![![2, 1], ![1, 1]]`.

## Source correspondence

* `main.tex` (`arXiv:2602.18950v2`), Section 2.1:
  Lemma 2.1 (lines 376–393).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2602_18950

/-! ### 1. SPD Power-QR Convergence on Positive-Diagonal Triangular Blocks -/

private lemma orthogonal_mul_self {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) : Uᵀ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
private lemma mul_orthogonal_self {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) : U * Uᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
private lemma isOrthonormalCols_of_mem_orthogonalGroup {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) : U.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr (orthogonal_mul_self hU)
private lemma tendsto_matrix_apply {ι : Type*} {l : Filter ι} {m n : ℕ}
    {F : ι → Matrix (Fin m) (Fin n) ℝ} {S : Matrix (Fin m) (Fin n) ℝ}
    (hF : Filter.Tendsto F l (nhds S)) (i : Fin m) (j : Fin n) :
    Filter.Tendsto (fun t ↦ F t i j) l (nhds (S i j)) :=
  ((continuous_apply_apply i j).tendsto S).comp hF
private lemma tendsto_matrix_transpose {ι : Type*} {l : Filter ι} {m n : ℕ}
    {F : ι → Matrix (Fin m) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hF : Filter.Tendsto F l (nhds A)) : Filter.Tendsto (fun t ↦ (F t)ᵀ) l (nhds Aᵀ) :=
  (continuous_id.matrix_transpose.tendsto A).comp hF
private lemma tendsto_matrix_mul {ι : Type*} {l : Filter ι} {m n p : ℕ}
    {F : ι → Matrix (Fin m) (Fin n) ℝ} {G : ι → Matrix (Fin n) (Fin p) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    (hF : Filter.Tendsto F l (nhds A)) (hG : Filter.Tendsto G l (nhds B)) :
    Filter.Tendsto (fun t ↦ F t * G t) l (nhds (A * B)) :=
  ((continuous_fst.matrix_mul continuous_snd).tendsto (A, B)).comp (hF.prodMk_nhds hG)
private noncomputable def eigMask {r : ℕ} (lam : Fin r → ℝ) (μ : ℝ) (y : Fin r → ℝ) : Fin r → ℝ :=
  have := Classical.propDecidable; fun i ↦ if lam i = μ then y i else 0
private lemma eigMask_zero_iff {r : ℕ} (lam : Fin r → ℝ) (μ : ℝ) (y : Fin r → ℝ) :
    eigMask lam μ y = 0 ↔ ∀ i, lam i = μ → y i = 0 := by
  classical simp only [funext_iff, eigMask, Pi.zero_apply]
  exact ⟨fun h i hi ↦ by simpa [hi] using h i, fun h i ↦ by split_ifs with hi <;> simp [h, hi]⟩
private lemma dotProduct_self_pos_of_ne_zero {r : ℕ} {v : Fin r → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hsum : v ⬝ᵥ v = ∑ x : Fin r, v x ^ 2 := by simp [dotProduct, sq]
  exact hsum ▸ lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

private lemma exists_good_col {r : ℕ} {U : Matrix (Fin r) (Fin r) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ) {lam : Fin r → ℝ} (hlam : ∀ i, 0 < lam i)
    (k : Fin r) (g : Fin r → Fin r → ℝ) (μ : Fin r → ℝ)
    (hg_diag : ∀ j < k, g j j = 1 ∧ ∀ i > j, g j i = 0)
    (hg_eig : ∀ j < k, 0 < μ j ∧ (∀ i, (Uᵀ *ᵥ g j) i ≠ 0 → lam i ≤ μ j) ∧
      eigMask lam (μ j) (Uᵀ *ᵥ g j) ≠ 0)
    (hg_orth : ∀ j₁ < k, ∀ j₂ < j₁,
      eigMask lam (μ j₂) (Uᵀ *ᵥ g j₂) ⬝ᵥ eigMask lam (μ j₁) (Uᵀ *ᵥ g j₁) = 0) :
    ∃ (gk : Fin r → ℝ) (μk : ℝ),
      (gk k = 1 ∧ ∀ i > k, gk i = 0) ∧
      (0 < μk ∧ (∀ i, (Uᵀ *ᵥ gk) i ≠ 0 → lam i ≤ μk) ∧ eigMask lam μk (Uᵀ *ᵥ gk) ≠ 0) ∧
      ∀ j < k, eigMask lam (μ j) (Uᵀ *ᵥ g j) ⬝ᵥ eigMask lam μk (Uᵀ *ᵥ gk) = 0 := by
  classical
  let mSet (h : Fin r → ℝ) : Finset (Fin r) :=
    Finset.univ.filter fun i ↦ ∃ l : Fin r, (Uᵀ *ᵥ h) l ≠ 0 ∧ lam i ≤ lam l
  suffices hrec : ∀ N : ℕ, ∀ h : Fin r → ℝ,
      (h k = 1 ∧ ∀ i > k, h i = 0) → (mSet h).card = N →
      ∃ (gk : Fin r → ℝ) (μk : ℝ),
        (gk k = 1 ∧ ∀ i > k, gk i = 0) ∧
        (0 < μk ∧ (∀ i, (Uᵀ *ᵥ gk) i ≠ 0 → lam i ≤ μk) ∧ eigMask lam μk (Uᵀ *ᵥ gk) ≠ 0) ∧
        ∀ j < k, eigMask lam (μ j) (Uᵀ *ᵥ g j) ⬝ᵥ eigMask lam μk (Uᵀ *ᵥ gk) = 0 by
    exact hrec _ (Pi.single (M := fun _ ↦ ℝ) k 1)
      ⟨by simp, fun i hi ↦ Pi.single_eq_of_ne hi.ne' 1⟩ rfl
  intro N; induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro h ⟨hhk, hh_gt⟩ hcard
    have hUt_ne : Uᵀ *ᵥ h ≠ 0 := fun h0 ↦ one_ne_zero <| hhk.symm.trans <| congrFun
      (by simpa [Matrix.mulVec_mulVec, mul_orthogonal_self hU] using congrArg (U *ᵥ ·) h0) k
    obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hUt_ne
    let supp := Finset.univ.filter fun l : Fin r ↦ (Uᵀ *ᵥ h) l ≠ 0
    have hsupp_ne : (supp.image lam).Nonempty :=
      Finset.Nonempty.image ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₀⟩⟩ lam
    let μ_top := (supp.image lam).max' hsupp_ne
    obtain ⟨l_top, hl_top_mem, hl_top_eq⟩ := Finset.mem_image.mp (Finset.max'_mem _ hsupp_ne)
    have hh_le : ∀ i, (Uᵀ *ᵥ h) i ≠ 0 → lam i ≤ μ_top := fun i hi ↦ Finset.le_max' _ (lam i)
      (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
    let J_top := Finset.univ.filter fun j : Fin r ↦ j < k ∧ μ j = μ_top
    let y : Fin r → Fin r → ℝ := fun j ↦ eigMask lam (μ j) (Uᵀ *ᵥ g j)
    let yh := eigMask lam μ_top (Uᵀ *ᵥ h)
    let h' : Fin r → ℝ := h - ∑ j ∈ J_top, ((y j ⬝ᵥ yh) / (y j ⬝ᵥ y j)) • g j
    have hh'_eq : ∀ i ≥ k, h' i = h i := fun i hik ↦ by
      simp only [h', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_zero fun j hj ↦ by
        have hjk := (Finset.mem_filter.mp hj).2.1
        rw [(hg_diag j hjk).2 i (lt_of_lt_of_le hjk hik), mul_zero], sub_zero]
    have hh'_tri : h' k = 1 ∧ ∀ i > k, h' i = 0 :=
      ⟨(hh'_eq k le_rfl).trans hhk, fun i hi ↦ (hh'_eq i hi.le).trans (hh_gt i hi)⟩
    have hh'_le : ∀ i, (Uᵀ *ᵥ h') i ≠ 0 → lam i ≤ μ_top := fun i hi ↦ by
      by_contra hgt; apply hi
      simp only [h', Matrix.mulVec_sub, Matrix.mulVec_sum, Matrix.mulVec_smul, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [show (Uᵀ *ᵥ h) i = 0 by by_contra hne; exact hgt (hh_le i hne),
        Finset.sum_eq_zero fun j hj ↦ ?_, sub_zero]
      rcases (Finset.mem_filter.mp hj).2 with ⟨hjk, hjμ⟩
      rw [show (Uᵀ *ᵥ g j) i = 0 by by_contra hne; exact hgt (hjμ ▸ (hg_eig j hjk).2.1 i hne),
        mul_zero]
    by_cases hp : eigMask lam μ_top (Uᵀ *ᵥ h') ≠ 0
    · refine ⟨h', μ_top, hh'_tri, ⟨lt_of_lt_of_eq (hlam l_top) hl_top_eq, hh'_le, hp⟩,
        fun j₀ hj₀ ↦ ?_⟩
      by_cases hjμ : μ j₀ = μ_top
      · have hexp : eigMask lam μ_top (Uᵀ *ᵥ h') =
            yh - ∑ j ∈ J_top, ((y j ⬝ᵥ yh) / (y j ⬝ᵥ y j)) • y j := by
          ext i; simp only [eigMask, h', yh, y, Matrix.mulVec_sub, Matrix.mulVec_sum,
            Matrix.mulVec_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs with hli
          · congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [(Finset.mem_filter.mp hj).2.2, hli]
          · symm; rw [sub_eq_zero, eq_comm]; exact Finset.sum_eq_zero fun j hj ↦ by
              simp [(Finset.mem_filter.mp hj).2.2, hli]
        rw [hexp, dotProduct_sub, dotProduct_sum, Finset.sum_eq_single j₀]
        · rw [dotProduct_smul, smul_eq_mul,
            div_mul_cancel₀ _ (dotProduct_self_pos_of_ne_zero (hg_eig j₀ hj₀).2.2).ne', sub_self]
        · intro j hj hne_j; rw [dotProduct_smul, smul_eq_mul]
          have hjk := (Finset.mem_filter.mp hj).2.1
          have ho : y j₀ ⬝ᵥ y j = 0 := (lt_or_gt_of_ne hne_j.symm).elim
            (hg_orth j hjk j₀) (fun hgt ↦ dotProduct_comm (y j₀) (y j) ▸ hg_orth j₀ hj₀ j hgt)
          rw [ho, mul_zero]
        · exact fun h_abs ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀, hjμ⟩) h_abs
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp only [eigMask]; by_cases h1 : lam i = μ j₀ <;> simp [h1, hjμ]
    · push Not at hp
      refine ih (mSet h').card (hcard ▸ Finset.card_lt_card ⟨fun i hi ↦ ?_, fun hsub ↦ ?_⟩)
        h' hh'_tri rfl
      · obtain ⟨l, hl_nz, hle_l⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l_top,
          (Finset.mem_filter.mp hl_top_mem).2, hle_l.trans (hl_top_eq ▸ hh'_le l hl_nz)⟩
      · obtain ⟨l, hl_nz, hle_l⟩ := (Finset.mem_filter.mp <| hsub <| Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, l_top, (Finset.mem_filter.mp hl_top_mem).2, le_rfl⟩).2
        linarith [lt_of_le_of_ne (hh'_le l hl_nz)
          fun heq ↦ hl_nz ((eigMask_zero_iff lam μ_top _).mp hp l heq)]

private lemma exists_unitriangular_spd_power_limit {r : ℕ} {C : Matrix (Fin r) (Fin r) ℝ}
    (hC : C.PosDef) :
    ∃ (G Q_inf : Matrix (Fin r) (Fin r) ℝ) (μ σ : Fin r → ℝ),
      G.IsUpperUnitriangular ∧ Q_inf ∈ Matrix.orthogonalGroup (Fin r) ℝ ∧
      (∀ k, 0 < μ k) ∧ (∀ k, 0 < σ k) ∧
      Filter.Tendsto (fun d : ℕ ↦ C ^ d * G * Matrix.diagonal (fun k ↦ (μ k)⁻¹ ^ d))
        Filter.atTop (nhds (Q_inf * Matrix.diagonal σ)) := by
  classical
  let U : Matrix (Fin r) (Fin r) ℝ := hC.1.eigenvectorUnitary
  have hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ := hC.1.eigenvectorUnitary.2
  let lam : Fin r → ℝ := hC.1.eigenvalues
  have hlam : ∀ i, 0 < lam i := hC.eigenvalues_pos
  have hC_eq : C = U * Matrix.diagonal lam * Uᵀ := by
    have hsp := hC.1.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hsp
    simpa [U, lam, Matrix.star_eq_conjTranspose] using hsp
  have hC_pow : ∀ d : ℕ, C ^ d = U * Matrix.diagonal (fun i ↦ lam i ^ d) * Uᵀ := fun d ↦ by
    induction d with
    | zero => simp [Matrix.diagonal_one, mul_orthogonal_self hU]
    | succ d ih =>
      rw [pow_succ, ih, hC_eq]
      calc (U * Matrix.diagonal (fun i ↦ lam i ^ d) * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ)
          = U * (Matrix.diagonal (fun i ↦ lam i ^ d) * (Uᵀ * U) * Matrix.diagonal lam) * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ lam i ^ (d + 1)) * Uᵀ := by
              rw [orthogonal_mul_self hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              simp [pow_succ]
  have hstep : ∀ m ≤ r, ∃ (g : Fin r → Fin r → ℝ) (μ : Fin r → ℝ),
      (∀ j : Fin r, (j : ℕ) < m → g j j = 1 ∧ ∀ i > j, g j i = 0) ∧
      (∀ j : Fin r, (j : ℕ) < m → 0 < μ j ∧ (∀ i, (Uᵀ *ᵥ g j) i ≠ 0 → lam i ≤ μ j) ∧
        eigMask lam (μ j) (Uᵀ *ᵥ g j) ≠ 0) ∧
      (∀ j₁ j₂ : Fin r, (j₁ : ℕ) < m → j₂ < j₁ →
        eigMask lam (μ j₂) (Uᵀ *ᵥ g j₂) ⬝ᵥ eigMask lam (μ j₁) (Uᵀ *ᵥ g j₁) = 0) := by
    intro m hm; induction m with
    | zero =>
      exact ⟨0, 1, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
        fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ _ h ↦ (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
      obtain ⟨g, μ, hdiag, heig, horth⟩ := ih (Nat.le_of_succ_le hm)
      let k : Fin r := ⟨m, hm⟩
      obtain ⟨gk, μk, hgk_d, hgk_e, hgk_o⟩ := exists_good_col hU hlam k g μ
        (fun j hj ↦ hdiag j hj) (fun j hj ↦ heig j hj) (fun j₁ hj₁ j₂ hj₂ ↦ horth j₁ j₂ hj₁ hj₂)
      have hlt : ∀ {j : Fin r}, (j : ℕ) < m + 1 → j ≠ k → (j : ℕ) < m := fun hj hne ↦
        lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) fun heq ↦ hne (Fin.ext heq)
      refine ⟨fun j ↦ if j = k then gk else g j, fun j ↦ if j = k then μk else μ j,
        fun j hj ↦ ?_, fun j hj ↦ ?_, fun j₁ j₂ hj₁ hj₂ ↦ ?_⟩
      · by_cases hjk : j = k
        · subst hjk; simpa using hgk_d
        · simpa [hjk] using hdiag j (hlt hj hjk)
      · by_cases hjk : j = k
        · subst hjk; simpa using hgk_e
        · simpa [hjk] using heig j (hlt hj hjk)
      · by_cases h1 : j₁ = k
        · subst h1; simpa [hj₂.ne] using hgk_o j₂ hj₂
        · have hj₁m := hlt hj₁ h1
          have h2 : j₂ ≠ k := (lt_of_lt_of_le hj₂ (Nat.le_of_lt hj₁m)).ne
          simpa [h1, h2] using horth j₁ j₂ hj₁m hj₂
  obtain ⟨g, μ, hdiag, heig, horth⟩ := hstep r le_rfl
  let G : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i k ↦ g k i
  let y : Fin r → Fin r → ℝ := fun k ↦ eigMask lam (μ k) (Uᵀ *ᵥ g k)
  let Y_inf : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i k ↦ y k i
  have hy_pos : ∀ k, 0 < y k ⬝ᵥ y k := fun k ↦ dotProduct_self_pos_of_ne_zero (heig k k.2).2.2
  let σ : Fin r → ℝ := fun k ↦ Real.sqrt (y k ⬝ᵥ y k)
  have hσ_pos : ∀ k, 0 < σ k := fun k ↦ Real.sqrt_pos.mpr (hy_pos k)
  let Y_orth : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i k ↦ y k i / σ k
  have hY_orth : Y_orth ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
    have hdiv : (∑ i : Fin r, (y j i / σ j) * (y k i / σ k)) = (y j ⬝ᵥ y k) / (σ j * σ k) := by
      simp [dotProduct, div_mul_div_comm, ← Finset.sum_div]
    by_cases hjk : j = k
    · subst hjk; simp only [Y_orth, Matrix.transpose_apply, Matrix.of_apply, ↓reduceIte]
      rw [hdiv, ← sq, Real.sq_sqrt (hy_pos j).le]; exact div_self (hy_pos j).ne'
    · have ho : y j ⬝ᵥ y k = 0 := (lt_or_gt_of_ne hjk).elim
        (horth k j k.2) (fun hgt ↦ dotProduct_comm (y j) (y k) ▸ horth j k j.2 hgt)
      simp [Y_orth, hjk, hdiv, ho]
  let Q_inf := U * Y_orth
  have hG_uni : G.IsUpperUnitriangular := (Matrix.isUpperUnitriangular_def G).mpr
    ⟨fun i k hik ↦ (hdiag k k.2).2 i hik, fun k ↦ (hdiag k k.2).1⟩
  refine ⟨G, Q_inf, μ, σ, hG_uni, Submonoid.mul_mem _ hU hY_orth,
    fun k ↦ (heig k k.2).1, hσ_pos, ?_⟩
  have hW_eq : Q_inf * Matrix.diagonal σ = U * Y_inf := by
    rw [show Q_inf * Matrix.diagonal σ = U * (Y_orth * Matrix.diagonal σ) from
      Matrix.mul_assoc _ _ _]
    congr 1; ext i k; simp [Y_orth, Y_inf, Matrix.mul_diagonal, div_mul_cancel₀ _ (hσ_pos k).ne']
  let Y_seq : ℕ → Matrix (Fin r) (Fin r) ℝ :=
    fun d ↦ Matrix.of fun l k ↦ (lam l / μ k) ^ d * (Uᵀ *ᵥ g k) l
  have hfac : (fun d : ℕ ↦ C ^ d * G * Matrix.diagonal (fun k ↦ (μ k)⁻¹ ^ d)) =
      fun d ↦ U * Y_seq d := funext fun d ↦ by
    have hmid : Matrix.diagonal (fun a ↦ lam a ^ d) * (Uᵀ * G) *
        Matrix.diagonal (fun j ↦ (μ j)⁻¹ ^ d) = Y_seq d := by
      ext l j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [show (Uᵀ * G) l j = (Uᵀ *ᵥ g j) l by
        simp [G, Matrix.mul_apply, Matrix.mulVec, dotProduct]]
      simp [Y_seq, div_eq_mul_inv, mul_pow]; ring
    rw [hC_pow d]; simp only [Matrix.mul_assoc] at hmid ⊢; rw [hmid]
  rw [hW_eq, hfac]; refine tendsto_matrix_mul tendsto_const_nhds ?_
  have hpi : Filter.Tendsto (fun d (l k : Fin r) ↦ Y_seq d l k)
      Filter.atTop (nhds fun l k ↦ Y_inf l k) := by
    rw [tendsto_pi_nhds]; intro l; rw [tendsto_pi_nhds]; intro k
    have hμk : 0 < μ k := (heig k k.2).1
    simp only [Y_seq, Y_inf, y, eigMask, Matrix.of_apply]
    by_cases hgl : (Uᵀ *ᵥ g k) l = 0
    · simp [hgl]
    · by_cases hlμ : lam l = μ k
      · simp [hlμ, div_self hμk.ne']
      · simpa [hlμ] using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hlam l).le hμk.le)
          ((div_lt_one hμk).mpr (lt_of_le_of_ne ((heig k k.2).2.1 l hgl) hlμ))).mul_const _
  exact ((continuous_matrix fun l k ↦ (continuous_apply k).comp (continuous_apply l)).tendsto
    _).comp hpi
private def orthProd {r : ℕ} (F : ℕ → Matrix (Fin r) (Fin r) ℝ) : ℕ → Matrix (Fin r) (Fin r) ℝ
  | 0 => 1
  | d + 1 => orthProd F d * F d
private lemma orthProd_mem_orthogonalGroup {r : ℕ} {F : ℕ → Matrix (Fin r) (Fin r) ℝ}
    (hF : ∀ d, F d ∈ Matrix.orthogonalGroup (Fin r) ℝ) (d : ℕ) :
    orthProd F d ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
  induction d with
  | zero => exact Submonoid.one_mem _ | succ d ih => exact Submonoid.mul_mem _ ih (hF d)
private lemma tendsto_isUpperTriangular_posDiag {r : ℕ} {F : ℕ → Matrix (Fin r) (Fin r) ℝ}
    {X : Matrix (Fin r) (Fin r) ℝ} (hF_tri : ∀ k, (F k).IsUpperTriangular)
    (hF_pos : ∀ k a, 0 < F k a a) (hlim : Filter.Tendsto F Filter.atTop (nhds X))
    (hdet : X.det ≠ 0) : X.IsUpperTriangular ∧ ∀ a, 0 < X a a := by
  have hX_tri : X.IsUpperTriangular := fun i j hij ↦ by
    have ht := tendsto_matrix_apply hlim i j
    rw [show (fun k ↦ F k i j) = fun _ ↦ 0 from funext fun k ↦ hF_tri k hij] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  rw [Matrix.det_of_isUpperTriangular hX_tri] at hdet
  exact ⟨hX_tri, fun a ↦ lt_of_le_of_ne
    (ge_of_tendsto (tendsto_matrix_apply hlim a a) (Filter.Eventually.of_forall fun k ↦
      (hF_pos k a).le)) ((Finset.prod_ne_zero_iff.mp hdet a (Finset.mem_univ a)).symm)⟩
private lemma posDiag_orthProd_converges {r : ℕ} {M L Qt Q : ℕ → Matrix (Fin r) (Fin r) ℝ}
    (hQt : ∀ d, Qt d ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (hQ : ∀ d, Q d ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (hM_tri : ∀ d, (M d).IsUpperTriangular) (hL_tri : ∀ d, (L d)ᵀ.IsUpperTriangular)
    (hM_pos : ∀ d a, 0 < M d a a) (hL_pos : ∀ d a, 0 < L d a a)
    (h1 : ∀ d, (M d)ᵀ = Qt d * (L d)ᵀ) (h2 : ∀ d, L d = Q d * M (d + 1)) :
    (∃ Q_inf ∈ Matrix.orthogonalGroup (Fin r) ℝ,
      Filter.Tendsto (orthProd Qt) Filter.atTop (nhds Q_inf)) ∧
    (∀ d, (orthProd Qt d)ᵀ * ((M 0)ᵀ * M 0) * orthProd Qt d = (M d)ᵀ * M d) ∧
    (∀ d, M d * Qt d = L d) := by
  let C := (M 0)ᵀ * M 0
  have hM0_det : (M 0).det ≠ 0 := (Matrix.det_of_isUpperTriangular (hM_tri 0)).symm ▸
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ (hM_pos 0 a).ne'
  have hC_pos : C.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by simp [C, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial], fun x hx ↦ by
      have hMx : M 0 *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM0_det)]
          using congrArg ((M 0)⁻¹ *ᵥ ·) h0
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact dotProduct_self_pos_of_ne_zero hMx⟩
  have hM_qt : ∀ d, M d * Qt d = L d := fun d ↦ by
    have htr := congrArg Matrix.transpose (h1 d)
    rw [Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose] at htr
    rw [htr, Matrix.mul_assoc, orthogonal_mul_self (hQt d), Matrix.mul_one]
  have hsim : ∀ d, (orthProd Qt d)ᵀ * C * orthProd Qt d = (M d)ᵀ * M d := fun d ↦ by
    induction d with
    | zero => simp [orthProd, C]
    | succ d ih =>
      calc (orthProd Qt d * Qt d)ᵀ * C * (orthProd Qt d * Qt d)
          = (Qt d)ᵀ * ((orthProd Qt d)ᵀ * C * orthProd Qt d) * Qt d := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = (M d * Qt d)ᵀ * (M d * Qt d) := by
              rw [ih, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = (M (d + 1))ᵀ * ((Q d)ᵀ * Q d) * M (d + 1) := by
              rw [hM_qt d, h2 d, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = (M (d + 1))ᵀ * M (d + 1) := by rw [orthogonal_mul_self (hQ d), Matrix.mul_one]
  have hpow : ∀ d, ∃ T : Matrix (Fin r) (Fin r) ℝ,
      T.IsUpperTriangular ∧ (∀ a, 0 < T a a) ∧ C ^ d = orthProd Qt d * T := fun d ↦ by
    induction d with
    | zero => exact ⟨1, Matrix.blockTriangular_one, fun _ ↦ by simp, by simp [orthProd]⟩
    | succ d ih =>
      obtain ⟨T, hT_tri, hT_pos, hT_eq⟩ := ih
      have hCP : C * orthProd Qt d = orthProd Qt (d + 1) * ((L d)ᵀ * M d) := by
        calc C * orthProd Qt d
            = orthProd Qt d * ((orthProd Qt d)ᵀ * C * orthProd Qt d) := by
                simp only [← Matrix.mul_assoc,
                  mul_orthogonal_self (orthProd_mem_orthogonalGroup hQt d), Matrix.one_mul]
          _ = orthProd Qt (d + 1) * ((L d)ᵀ * M d) := by
                rw [hsim d, h1 d]; simp [orthProd, Matrix.mul_assoc]
      refine ⟨(L d)ᵀ * M d * T, ((hL_tri d).mul (hM_tri d)).mul hT_tri, fun a ↦ ?_, ?_⟩
      · rw [Matrix.mul_apply_diag_of_isUpperTriangular ((hL_tri d).mul (hM_tri d)) hT_tri,
          Matrix.mul_apply_diag_of_isUpperTriangular (hL_tri d) (hM_tri d)]
        exact mul_pos (mul_pos (hL_pos d a) (hM_pos d a)) (hT_pos a)
      · rw [pow_succ', hT_eq, ← Matrix.mul_assoc, hCP, Matrix.mul_assoc, Matrix.mul_assoc]
  obtain ⟨G, Q_inf, μ, σ, hG_uni, hQ_inf, hμ_pos, hσ_pos, hlim⟩ :=
    exists_unitriangular_spd_power_limit hC_pos
  refine ⟨⟨Q_inf, hQ_inf, Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_⟩, hsim, hM_qt⟩
  obtain ⟨P_star, hP_star, ms, hms_mono, hms_lim⟩ :=
    TauCeti.Matrix.isCompact_unitaryGroup.tendsto_subseq
      fun k ↦ orthProd_mem_orthogonalGroup hQt (ns k)
  refine ⟨ms, ?_⟩
  suffices hP_eq : P_star = Q_inf by rwa [← hP_eq]
  let φ := ns ∘ ms
  let R_seq : ℕ → Matrix (Fin r) (Fin r) ℝ :=
    fun d ↦ Classical.choose (hpow d) * G * Matrix.diagonal (fun k ↦ (μ k)⁻¹ ^ d)
  have hR_tri : ∀ d, (R_seq d).IsUpperTriangular ∧ ∀ a, 0 < R_seq d a a := fun d ↦ by
    rcases Classical.choose_spec (hpow d) with ⟨hT_tri, hT_pos, _⟩
    have hD_tri : (Matrix.diagonal fun k ↦ (μ k)⁻¹ ^ d).IsUpperTriangular :=
      Matrix.blockTriangular_diagonal _
    have hTG_tri := hT_tri.mul hG_uni.isUpperTriangular
    refine ⟨hTG_tri.mul hD_tri, fun a ↦ ?_⟩
    change 0 < (Classical.choose (hpow d) * G * Matrix.diagonal (fun k ↦ (μ k)⁻¹ ^ d)) a a
    rw [Matrix.mul_apply_diag_of_isUpperTriangular hTG_tri hD_tri,
      Matrix.mul_apply_diag_of_isUpperTriangular hT_tri hG_uni.isUpperTriangular,
      hG_uni.apply_diag a, Matrix.diagonal_apply_eq]
    exact mul_pos (by linarith [hT_pos a]) (pow_pos (inv_pos.mpr (hμ_pos a)) d)
  have hR_eq : ∀ d, R_seq d =
      (orthProd Qt d)ᵀ * (C ^ d * G * Matrix.diagonal (fun k ↦ (μ k)⁻¹ ^ d)) := fun d ↦ by
    rw [(Classical.choose_spec (hpow d)).2.2]
    simp only [R_seq, ← Matrix.mul_assoc,
      orthogonal_mul_self (orthProd_mem_orthogonalGroup hQt d), Matrix.one_mul]
  let R_star := P_starᵀ * (Q_inf * Matrix.diagonal σ)
  have hR_lim : Filter.Tendsto (fun k ↦ R_seq (φ k)) Filter.atTop (nhds R_star) := by
    rw [funext fun k ↦ hR_eq (φ k)]
    exact tendsto_matrix_mul (tendsto_matrix_transpose hms_lim)
      (hlim.comp (hns.comp hms_mono.tendsto_atTop))
  have hP_star_mul : P_star * R_star = Q_inf * Matrix.diagonal σ := by
    simp only [R_star, ← Matrix.mul_assoc, mul_orthogonal_self hP_star, Matrix.one_mul]
  have hdet_nz : R_star.det ≠ 0 := right_ne_zero_of_mul <| by
    rw [← Matrix.det_mul, Matrix.mul_assoc (Q_infᵀ), hP_star_mul, ← Matrix.mul_assoc,
      orthogonal_mul_self hQ_inf, Matrix.one_mul, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hσ_pos k).ne'
  rcases tendsto_isUpperTriangular_posDiag (fun k ↦ (hR_tri (φ k)).1)
    (fun k a ↦ (hR_tri (φ k)).2 a) hR_lim hdet_nz with ⟨hR_star_tri, hR_star_pos⟩
  exact (Matrix.thin_qr_unique
    (Matrix.IsUnitaryCols.of_mem_unitaryGroup hP_star) hR_star_tri hR_star_pos hP_star_mul.symm
    (Matrix.IsUnitaryCols.of_mem_unitaryGroup hQ_inf) (Matrix.blockTriangular_diagonal σ)
    (fun a ↦ by simpa using hσ_pos a) rfl).1

/-! ### 2. Active-Block Lifting and Full Single-Limit Lemma 2.1 -/

private lemma submatrix_mul_of_idx {d₁ d₂ d₃ r : ℕ} {Idx : Finset ℕ}
    {emb : Fin r ↪o ℕ} (hrange : Set.range emb = (Idx : Set ℕ))
    (f₁ : Fin r → Fin d₁) (f₂ : Fin r → Fin d₂) (f₃ : Fin r → Fin d₃)
    (hf₂ : ∀ b, (f₂ b : ℕ) = emb b) (P : Matrix (Fin d₁) (Fin d₂) ℝ)
    (B : Matrix (Fin d₂) (Fin d₃) ℝ)
    (hout : ∀ (a c : Fin r) (l : Fin d₂), (l : ℕ) ∉ Idx → P (f₁ a) l * B l (f₃ c) = 0) :
    (P * B).submatrix f₁ f₃ = P.submatrix f₁ f₂ * B.submatrix f₂ f₃ := by
  ext a c; rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_subset (Finset.filter_subset (fun l : Fin d₂ ↦ (l : ℕ) ∈ Idx) _) fun l _ hl ↦
      hout a c l fun hm ↦ hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)]
  symm; refine Finset.sum_bij (fun (b : Fin r) _ ↦ f₂ b)
    (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hm : emb b ∈ (Idx : Set ℕ) := hrange ▸ Set.mem_range_self b; simpa [hf₂ b] using hm⟩)
    (fun b₁ _ b₂ _ h ↦ emb.injective (by rw [← hf₂ b₁, ← hf₂ b₂, h]))
    (fun l hl ↦ by
      obtain ⟨b, hb⟩ : (l : ℕ) ∈ Set.range emb := hrange.symm ▸ (Finset.mem_filter.mp hl).2
      exact ⟨b, Finset.mem_univ _, Fin.ext (by rw [hf₂ b, hb])⟩) (fun _ _ ↦ rfl)

private lemma submatrix_mem_orthogonalGroup {p r : ℕ} {Idx : Finset ℕ} {emb : Fin r ↪o ℕ}
    (hrange : Set.range emb = (Idx : Set ℕ)) (fEmb : Fin r → Fin p)
    (hfEmb : ∀ a, (fEmb a : ℕ) = emb a) {U : Matrix (Fin p) (Fin p) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hout : ∀ i j : Fin p, ((i : ℕ) ∉ Idx ∨ (j : ℕ) ∉ Idx) → U i j = if i = j then 1 else 0) :
    U.submatrix fEmb fEmb ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  have hmul := submatrix_mul_of_idx hrange fEmb fEmb fEmb hfEmb Uᵀ U fun a _ l hl ↦ by
    have hne : l ≠ fEmb a := by
      rintro rfl
      have hm : emb a ∈ (Idx : Set ℕ) := hrange ▸ Set.mem_range_self a
      exact hl (by simpa [hfEmb a] using hm)
    rw [Matrix.transpose_apply, hout l (fEmb a) (Or.inl hl),
      ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
  ext a b; simpa [Matrix.one_apply, show (fEmb a = fEmb b) ↔ a = b from
    ⟨fun h ↦ emb.injective (by rw [← hfEmb a, ← hfEmb b, h]), fun h ↦ h ▸ rfl⟩] using
    congrFun (congrFun (hmul.symm.trans (congrArg (·.submatrix fEmb fEmb)
      (orthogonal_mul_self hU))) a) b

private lemma tendsto_of_even_odd_shift {X : Type*} [TopologicalSpace X]
    {x : ℕ → X} {L : X} (t₀ : ℕ)
    (heven : Filter.Tendsto (fun d ↦ x (t₀ + 2 * d)) Filter.atTop (nhds L))
    (hodd : Filter.Tendsto (fun d ↦ x (t₀ + 2 * d + 1)) Filter.atTop (nhds L)) :
    Filter.Tendsto x Filter.atTop (nhds L) := by
  rw [Filter.tendsto_iff_forall_eventually_mem]; intro s hs
  obtain ⟨D₀, hD₀⟩ := Filter.eventually_atTop.mp (heven.eventually hs)
  obtain ⟨D₁, hD₁⟩ := Filter.eventually_atTop.mp (hodd.eventually hs)
  refine Filter.eventually_atTop.mpr ⟨t₀ + 2 * max D₀ D₁, fun t ht ↦ ?_⟩
  let d := (t - t₀) / 2; have hd : max D₀ D₁ ≤ d := by omega
  rcases Nat.mod_two_eq_zero_or_one (t - t₀) with hmod | hmod
  · rw [show t = t₀ + 2 * d by omega]; exact hD₀ d ((le_max_left _ _).trans hd)
  · rw [show t = t₀ + 2 * d + 1 by omega]; exact hD₁ d ((le_max_right _ _).trans hd)

private lemma orthProd_tendsto_of_identity_outside_idx {p r : ℕ} {Idx : Finset ℕ}
    {emb : Fin r ↪o ℕ} (hrange : Set.range emb = (Idx : Set ℕ))
    (fEmb : Fin r → Fin p) (hfEmb : ∀ a, (fEmb a : ℕ) = emb a)
    {F : ℕ → Matrix (Fin p) (Fin p) ℝ} {Q_lim : Matrix (Fin r) (Fin r) ℝ}
    (hF : ∀ d (i j : Fin p), ((i : ℕ) ∉ Idx ∨ (j : ℕ) ∉ Idx) →
      F d i j = if i = j then 1 else 0)
    (hsub_lim : Filter.Tendsto (orthProd fun d ↦ (F d).submatrix fEmb fEmb)
      Filter.atTop (nhds Q_lim)) :
    ∃ P_lim : Matrix (Fin p) (Fin p) ℝ, Filter.Tendsto (orthProd F) Filter.atTop (nhds P_lim) := by
  have hout : ∀ d (i j : Fin p), ((i : ℕ) ∉ Idx ∨ (j : ℕ) ∉ Idx) →
      orthProd F d i j = if i = j then 1 else 0 := fun d ↦ by
    induction d with
    | zero => intro i j _; simp [orthProd, Matrix.one_apply]
    | succ d ih =>
      intro i j hij; simp only [orthProd, Matrix.mul_apply]; rcases hij with hi | hj
      · rw [Finset.sum_eq_single i]
        · simp [ih i i (Or.inl hi), hF d i j (Or.inl hi)]
        · intro l _ hli; simp [ih i l (Or.inl hi), hli.symm]
        · exact fun h ↦ absurd (Finset.mem_univ i) h
      · rw [Finset.sum_eq_single j]
        · simp [hF d j j (Or.inr hj), ih i j (Or.inr hj)]
        · intro l _ hlj; simp [hF d l j (Or.inr hj), hlj]
        · exact fun h ↦ absurd (Finset.mem_univ j) h
  have hsub_eq : ∀ d, (orthProd F d).submatrix fEmb fEmb =
      orthProd (fun k ↦ (F k).submatrix fEmb fEmb) d := fun d ↦ by
    induction d with
    | zero =>
      ext a b; simp [orthProd, Matrix.one_apply, show (fEmb a = fEmb b) ↔ a = b from
        ⟨fun h ↦ emb.injective (by rw [← hfEmb a, ← hfEmb b, h]), fun h ↦ h ▸ rfl⟩]
    | succ d ih =>
      rw [show orthProd F (d + 1) = orthProd F d * F d from rfl,
        submatrix_mul_of_idx hrange fEmb fEmb fEmb hfEmb (orthProd F d) (F d) fun a _ l hl ↦ by
          have hne : fEmb a ≠ l := by
            rintro rfl
            have hm : emb a ∈ (Idx : Set ℕ) := hrange ▸ Set.mem_range_self a
            exact hl (by simpa [hfEmb a] using hm)
          rw [hout d (fEmb a) l (Or.inr hl), ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul],
        ih]; rfl
  rw [← funext hsub_eq] at hsub_lim
  have hentry : ∀ i j : Fin p, ∃ c : ℝ,
      Filter.Tendsto (fun d ↦ orthProd F d i j) Filter.atTop (nhds c) := fun i j ↦ by
    by_cases hij : (i : ℕ) ∈ Idx ∧ (j : ℕ) ∈ Idx
    · obtain ⟨a, ha⟩ : (i : ℕ) ∈ Set.range emb := hrange.symm ▸ hij.1
      obtain ⟨b, hb⟩ : (j : ℕ) ∈ Set.range emb := hrange.symm ▸ hij.2
      have hai : fEmb a = i := Fin.ext (by rw [hfEmb a, ha])
      have hbj : fEmb b = j := Fin.ext (by rw [hfEmb b, hb])
      exact ⟨Q_lim a b, by simpa [Matrix.submatrix_apply, hai, hbj] using
        tendsto_matrix_apply hsub_lim a b⟩
    · refine ⟨if i = j then 1 else 0, ?_⟩
      rw [funext fun d ↦ hout d i j (not_and_or.mp hij)]; exact tendsto_const_nhds
  refine ⟨Matrix.of fun i j ↦ Classical.choose (hentry i j), ?_⟩
  exact ((continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)).tendsto
    _).comp (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
      Classical.choose_spec (hentry i j))

/-- Full single-limit convergence theorem for alternating QR-SVD: for any rectangular matrix
`A : Matrix (Fin m) (Fin n) ℝ`, if `(qrSVDSeq A t).sigma` converges in `Matrix.spectralNorm`, then
there exists an SVD representation `A = U * Sig * Vᵀ` such that `(qrSVDSeq A t).U`,
`(qrSVDSeq A t).sigma`, and `(qrSVDSeq A t).V` jointly converge to `(U, Sig, V)` in
`Matrix.spectralNorm`. -/
theorem lemma_2_1_qrSVD_convergence {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin m) (Fin n) ℝ}
    (hconv : ∀ ε > 0, ∃ k_ε : ℕ, ∀ t ≥ k_ε, ((qrSVDSeq A t).sigma - S).spectralNorm ≤ ε) :
    ∃ (U : Matrix (Fin m) (Fin m) ℝ) (Sig : Matrix (Fin m) (Fin n) ℝ)
      (V : Matrix (Fin n) (Fin n) ℝ),
      IsSVDRep A U Sig V ∧
      ∀ ε > 0, ∃ k_ε : ℕ, ∀ t ≥ k_ε,
        max ((qrSVDSeq A t).U - U).spectralNorm
          (max ((qrSVDSeq A t).sigma - Sig).spectralNorm
            ((qrSVDSeq A t).V - V).spectralNorm) ≤ ε := by
  have hS := tendsto_matrix_atTop_iff_spectralNorm.mpr hconv
  obtain ⟨K, hstab⟩ := qrSVDSeq_support_stabilizes hS
  let t₀ := 2 * (K + 1); let Idx := activeDiagIdx S; let r := Idx.card
  let emb : Fin r ↪o ℕ := Idx.orderEmbOfFin rfl
  have hrange : Set.range emb = (Idx : Set ℕ) := Finset.range_orderEmbOfFin Idx rfl
  have hemb_lt : ∀ a : Fin r, emb a < min m n := fun a ↦
    ((hstab 0).1 (emb a) (Finset.orderEmbOfFin_mem Idx rfl a)).1
  let rowEmb : Fin r → Fin m := fun a ↦ ⟨emb a, lt_of_lt_of_le (hemb_lt a) (min_le_left m n)⟩
  let colEmb : Fin r → Fin n := fun a ↦ ⟨emb a, lt_of_lt_of_le (hemb_lt a) (min_le_right m n)⟩
  let Qt_full : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun d ↦ (algQRDecomposition (qrSVDSeq A (t₀ + 2 * d)).sigmaᵀ).1
  let Q_full : ℕ → Matrix (Fin m) (Fin m) ℝ :=
    fun d ↦ (algQRDecomposition (qrSVDSeq A (t₀ + 2 * d + 1)).sigma).1
  have hQt_out : ∀ d (i j : Fin n), ((i : ℕ) ∉ Idx ∨ (j : ℕ) ∉ Idx) →
      Qt_full d i j = if i = j then 1 else 0 := fun d ↦
    (algQRDecomposition_zero_outside_support fun a b hab ↦ (hstab (2 * d)).2 b a hab.symm).1
  have hQ_out : ∀ d (i j : Fin m), ((i : ℕ) ∉ Idx ∨ (j : ℕ) ∉ Idx) →
      Q_full d i j = if i = j then 1 else 0 := fun d ↦
    (algQRDecomposition_zero_outside_support (by
      have h2 := (hstab (2 * d + 1)).2
      rwa [show 2 * (K + 1) + (2 * d + 1) = t₀ + 2 * d + 1 by dsimp [t₀]; ring] at h2)).1
  let M : ℕ → Matrix (Fin r) (Fin r) ℝ :=
    fun d ↦ ((qrSVDSeq A (t₀ + 2 * d)).sigma).submatrix rowEmb colEmb
  let L : ℕ → Matrix (Fin r) (Fin r) ℝ :=
    fun d ↦ ((qrSVDSeq A (t₀ + 2 * d + 1)).sigma).submatrix rowEmb colEmb
  let Qt : ℕ → Matrix (Fin r) (Fin r) ℝ := fun d ↦ (Qt_full d).submatrix colEmb colEmb
  let Q : ℕ → Matrix (Fin r) (Fin r) ℝ := fun d ↦ (Q_full d).submatrix rowEmb rowEmb
  have hQt_orth : ∀ d, Qt d ∈ Matrix.orthogonalGroup (Fin r) ℝ := fun d ↦
    submatrix_mem_orthogonalGroup hrange colEmb (fun _ ↦ rfl)
      (algQRDecomposition_Q_mem_orthogonalGroup _) (hQt_out d)
  have hQ_orth : ∀ d, Q d ∈ Matrix.orthogonalGroup (Fin r) ℝ := fun d ↦
    submatrix_mem_orthogonalGroup hrange rowEmb (fun _ ↦ rfl)
      (algQRDecomposition_Q_mem_orthogonalGroup _) (hQ_out d)
  have hM_tri : ∀ d, (M d).IsUpperTriangular := fun d a b hab ↦ by
    change (qrSVDSeq A (t₀ + 2 * d)).sigma (rowEmb a) (colEmb b) = 0
    rw [show t₀ + 2 * d = 2 * (K + d) + 2 by dsimp [t₀]; ring]
    exact Matrix.isUpperTrapezoidal_iff.mp (qrSVDSeq_even_succ_isUpperTrapezoidal A (K + d))
      (rowEmb a) (colEmb b) (emb.strictMono hab)
  have hL_tri : ∀ d, (L d)ᵀ.IsUpperTriangular := fun d a b hab ↦ by
    change (qrSVDSeq A (t₀ + 2 * d + 1)).sigma (rowEmb b) (colEmb a) = 0
    rw [show t₀ + 2 * d + 1 = 2 * (K + 1 + d) + 1 by dsimp [t₀]; ring]
    exact Matrix.isLowerTrapezoidal_iff.mp (qrSVDSeq_odd_isLowerTrapezoidal A (K + 1 + d))
      (rowEmb b) (colEmb a) (emb.strictMono hab)
  have hM_pos : ∀ d a, 0 < M d a a := fun d a ↦ by
    have hp := ((hstab (2 * d)).1 (emb a) (Finset.orderEmbOfFin_mem Idx rfl a)).2
    rw [diagEntry_of_lt _ (hemb_lt a)] at hp; simpa [M, rowEmb, colEmb] using hp
  have hL_pos : ∀ d a, 0 < L d a a := fun d a ↦ by
    have hp := ((hstab (2 * d + 1)).1 (emb a) (Finset.orderEmbOfFin_mem Idx rfl a)).2
    rw [show 2 * (K + 1) + (2 * d + 1) = t₀ + 2 * d + 1 by dsimp [t₀]; ring,
      diagEntry_of_lt _ (hemb_lt a)] at hp; simpa [L, rowEmb, colEmb] using hp
  have h1 : ∀ d, (M d)ᵀ = Qt d * (L d)ᵀ := fun d ↦ by
    have hfull := algQRDecomposition_mul (qrSVDSeq A (t₀ + 2 * d)).sigmaᵀ
    have hodd_eq : (qrSVDSeq A (t₀ + 2 * d + 1)).sigmaᵀ =
        (algQRDecomposition (qrSVDSeq A (t₀ + 2 * d)).sigmaᵀ).2 := by
      rw [show t₀ + 2 * d + 1 = 2 * (K + 1 + d) + 1 by dsimp [t₀]; ring, qrSVDSeq_odd]
      simp [show 2 * (K + 1 + d) = t₀ + 2 * d by dsimp [t₀]; ring]
    rw [← hodd_eq] at hfull
    exact (congrArg (·.submatrix colEmb rowEmb) hfull.symm).trans <|
      submatrix_mul_of_idx hrange colEmb colEmb rowEmb (fun _ ↦ rfl) (Qt_full d) _ fun a _ l hl ↦ by
        have hne : colEmb a ≠ l := fun h ↦ hl (h ▸ Finset.orderEmbOfFin_mem Idx rfl a)
        rw [hQt_out d _ l (Or.inr hl), ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
  have h2 : ∀ d, L d = Q d * M (d + 1) := fun d ↦ by
    have hfull := algQRDecomposition_mul (qrSVDSeq A (t₀ + 2 * d + 1)).sigma
    have hev_eq : (qrSVDSeq A (t₀ + 2 * (d + 1))).sigma =
        (algQRDecomposition (qrSVDSeq A (t₀ + 2 * d + 1)).sigma).2 := by
      rw [show t₀ + 2 * (d + 1) = 2 * (K + 1 + d) + 2 by dsimp [t₀]; ring, qrSVDSeq_even_succ]
      simp [show 2 * (K + 1 + d) + 1 = t₀ + 2 * d + 1 by dsimp [t₀]; ring]
    rw [← hev_eq] at hfull
    exact (congrArg (·.submatrix rowEmb colEmb) hfull.symm).trans <|
      submatrix_mul_of_idx hrange rowEmb rowEmb colEmb (fun _ ↦ rfl) (Q_full d) _ fun a _ l hl ↦ by
        have hne : rowEmb a ≠ l := fun h ↦ hl (h ▸ Finset.orderEmbOfFin_mem Idx rfl a)
        rw [hQ_out d _ l (Or.inr hl), ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
  obtain ⟨⟨Q_inf, _, hQt_lim⟩, _⟩ :=
    posDiag_orthProd_converges hQt_orth hQ_orth hM_tri hL_tri hM_pos hL_pos h1 h2
  obtain ⟨⟨Q'_inf, _, hQ_lim⟩, _⟩ := posDiag_orthProd_converges (M := fun d ↦ (L d)ᵀ)
    (L := fun d ↦ (M (d + 1))ᵀ) (Qt := Q) (Q := fun d ↦ Qt (d + 1)) hQ_orth
    (fun d ↦ hQt_orth (d + 1)) hL_tri (fun d ↦ by simpa using hM_tri (d + 1))
    (fun d a ↦ hL_pos d a) (fun d a ↦ hM_pos (d + 1) a)
    (fun d ↦ by simpa using h2 d) (fun d ↦ h1 (d + 1))
  obtain ⟨P_lim, hP_lim⟩ := orthProd_tendsto_of_identity_outside_idx hrange colEmb (fun _ ↦ rfl)
    hQt_out hQt_lim
  obtain ⟨P'_lim, hP'_lim⟩ := orthProd_tendsto_of_identity_outside_idx hrange rowEmb (fun _ ↦ rfl)
    hQ_out hQ_lim
  have hUV_steps : ∀ d : ℕ,
      (qrSVDSeq A (t₀ + 2 * d)).U = (qrSVDSeq A t₀).U * orthProd Q_full d ∧
      (qrSVDSeq A (t₀ + 2 * d + 1)).U = (qrSVDSeq A t₀).U * orthProd Q_full d ∧
      (qrSVDSeq A (t₀ + 2 * d)).V = (qrSVDSeq A t₀).V * orthProd Qt_full d ∧
      (qrSVDSeq A (t₀ + 2 * d + 1)).V = (qrSVDSeq A t₀).V * orthProd Qt_full (d + 1) := fun d ↦ by
    induction d with
    | zero =>
      have hodd := qrSVDSeq_odd A (K + 1)
      simp [t₀, orthProd, Qt_full] at hodd ⊢; simp [hodd]
    | succ d ih =>
      rcases ih with ⟨_, hU_od, _, hV_od⟩
      have hev : qrSVDSeq A (t₀ + 2 * (d + 1)) =
          let st := qrSVDSeq A (t₀ + 2 * d + 1); let qr := algQRDecomposition st.sigma
          ⟨st.U * qr.1, qr.2, st.V⟩ := by
        rw [show t₀ + 2 * (d + 1) = 2 * (K + 1 + d) + 2 by dsimp [t₀]; ring, qrSVDSeq_even_succ]
        simp [show 2 * (K + 1 + d) + 1 = t₀ + 2 * d + 1 by dsimp [t₀]; ring]
      have hod : qrSVDSeq A (t₀ + 2 * (d + 1) + 1) =
          let st := qrSVDSeq A (t₀ + 2 * (d + 1)); let qr := algQRDecomposition st.sigmaᵀ
          ⟨st.U, qr.2ᵀ, st.V * qr.1⟩ := by
        rw [show t₀ + 2 * (d + 1) + 1 = 2 * (K + 2 + d) + 1 by dsimp [t₀]; ring, qrSVDSeq_odd]
        simp [show 2 * (K + 2 + d) = t₀ + 2 * (d + 1) by dsimp [t₀]; ring]
      exact ⟨by simp [hev, hU_od, orthProd, Q_full, Matrix.mul_assoc],
        by simp [hod, hev, hU_od, orthProd, Q_full, Matrix.mul_assoc],
        by simp [hev, hV_od], by simp [hod, hev, hV_od, orthProd, Qt_full, Matrix.mul_assoc]⟩
  let U_lim := (qrSVDSeq A t₀).U * P'_lim; let V_lim := (qrSVDSeq A t₀).V * P_lim
  have hU_tend : Filter.Tendsto (fun t ↦ (qrSVDSeq A t).U) Filter.atTop (nhds U_lim) :=
    tendsto_of_even_odd_shift t₀
      (by simpa [funext fun d ↦ (hUV_steps d).1] using
        tendsto_matrix_mul tendsto_const_nhds hP'_lim)
      (by simpa [funext fun d ↦ (hUV_steps d).2.1] using
        tendsto_matrix_mul tendsto_const_nhds hP'_lim)
  have hV_tend : Filter.Tendsto (fun t ↦ (qrSVDSeq A t).V) Filter.atTop (nhds V_lim) :=
    tendsto_of_even_odd_shift t₀
      (by simpa [funext fun d ↦ (hUV_steps d).2.2.1] using
        tendsto_matrix_mul tendsto_const_nhds hP_lim)
      (by simpa [funext fun d ↦ (hUV_steps d).2.2.2] using
        tendsto_matrix_mul tendsto_const_nhds ((Filter.tendsto_add_atTop_iff_nat 1).mpr hP_lim))
  have hK_cpt : IsCompact ((Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) ×ˢ
      (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))) :=
    TauCeti.Matrix.isCompact_unitaryGroup.prod TauCeti.Matrix.isCompact_unitaryGroup
  rcases mem_uvSet_iff.mp (qrSVDSeq_clusterPt_mem_uvSet hS Filter.tendsto_id
    (hK_cpt.isClosed.mem_of_tendsto (hU_tend.prodMk_nhds hV_tend)
      (Filter.Eventually.of_forall fun t ↦
        ⟨qrSVDSeq_U_mem_orthogonalGroup A t, qrSVDSeq_V_mem_orthogonalGroup A t⟩))
    (hU_tend.prodMk_nhds hV_tend)) with ⟨hU_mem, hV_mem, hA_eq⟩
  refine ⟨U_lim, S, V_lim,
    isSVDRep_iff.mpr ⟨hU_mem, hV_mem, (qrSVDSeq_limit_isRectDiagonal hS).1,
      (qrSVDSeq_limit_isRectDiagonal hS).2, hA_eq⟩, fun ε hε ↦ ?_⟩
  obtain ⟨k₁, hk₁⟩ := tendsto_matrix_atTop_iff_spectralNorm.mp hU_tend ε hε
  obtain ⟨k₂, hk₂⟩ := hconv ε hε
  obtain ⟨k₃, hk₃⟩ := tendsto_matrix_atTop_iff_spectralNorm.mp hV_tend ε hε
  exact ⟨max k₁ (max k₂ k₃), fun t ht ↦ max_le (hk₁ t ((le_max_left _ _).trans ht))
    (max_le (hk₂ t (((le_max_left _ _).trans (le_max_right _ _)).trans ht))
      (hk₃ t (((le_max_right _ _).trans (le_max_right _ _)).trans ht)))⟩

/-- Tail version of `lemma_2_1_qrSVD_convergence` starting at half-step `t + 2`
(`Σ^{(1)}, Σ^{(3/2)}, Σ^{(2)}, …`). -/
theorem lemma_2_1_qrSVD_convergence_from_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin m) (Fin n) ℝ}
    (hconv : ∀ ε > 0, ∃ k_ε : ℕ, ∀ t ≥ k_ε, ((qrSVDSeq A (t + 2)).sigma - S).spectralNorm ≤ ε) :
    ∃ (U : Matrix (Fin m) (Fin m) ℝ) (Sig : Matrix (Fin m) (Fin n) ℝ)
      (V : Matrix (Fin n) (Fin n) ℝ),
      IsSVDRep A U Sig V ∧
      ∀ ε > 0, ∃ k_ε : ℕ, ∀ t ≥ k_ε,
        max ((qrSVDSeq A (t + 2)).U - U).spectralNorm
          (max ((qrSVDSeq A (t + 2)).sigma - Sig).spectralNorm
            ((qrSVDSeq A (t + 2)).V - V).spectralNorm) ≤ ε := by
  obtain ⟨U, Sig, V, hSVD, hlim⟩ := lemma_2_1_qrSVD_convergence A
    (tendsto_matrix_atTop_iff_spectralNorm.mp
      ((Filter.tendsto_add_atTop_iff_nat 2).mp (tendsto_matrix_atTop_iff_spectralNorm.mpr hconv)))
  exact ⟨U, Sig, V, hSVD, fun ε hε ↦
    let ⟨k, hk⟩ := hlim ε hε; ⟨k, fun t ht ↦ hk (t + 2) (by omega)⟩⟩

/-! ### 3. Unconditional Convergence on Invertible Square Matrices and Concrete Witness -/

/-- For every invertible square matrix `A : Matrix (Fin n) (Fin n) ℝ`, the sequence
`(qrSVDSeq A t).sigma` converges unconditionally in `Matrix.spectralNorm`. -/
theorem qrSVDSeq_sigma_converges_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ,
      ∀ ε > 0, ∃ k_ε : ℕ, ∀ t ≥ k_ε, ((qrSVDSeq A t).sigma - S).spectralNorm ≤ ε := by
  have hAdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hsig_det : ∀ t, (qrSVDSeq A t).sigma.det ≠ 0 := fun t ↦ by
    have hrec := congrArg Matrix.det (qrSVDSeq_reconstruct A t)
    rw [Matrix.det_mul, Matrix.det_mul] at hrec
    exact right_ne_zero_of_mul (left_ne_zero_of_mul (hrec ▸ hAdet))
  let M : ℕ → Matrix (Fin n) (Fin n) ℝ := fun d ↦ (qrSVDSeq A (2 + 2 * d)).sigma
  let L : ℕ → Matrix (Fin n) (Fin n) ℝ := fun d ↦ (qrSVDSeq A (2 + 2 * d + 1)).sigma
  let Qt : ℕ → Matrix (Fin n) (Fin n) ℝ := fun d ↦ (algQRDecomposition (M d)ᵀ).1
  let Q : ℕ → Matrix (Fin n) (Fin n) ℝ := fun d ↦ (algQRDecomposition (L d)).1
  have hM_tri : ∀ d, (M d).IsUpperTriangular := fun d ↦ by
    rw [← Matrix.isUpperTrapezoidal_iff_isUpperTriangular]; dsimp [M]
    rw [show 2 + 2 * d = 2 * d + 2 by ring]; exact qrSVDSeq_even_succ_isUpperTrapezoidal A d
  have hL_tri : ∀ d, (L d)ᵀ.IsUpperTriangular := fun d ↦ by
    rw [← Matrix.isUpperTrapezoidal_iff_isUpperTriangular, ← isLowerTrapezoidal_transpose_iff,
      Matrix.transpose_transpose]; dsimp [L]
    rw [show 2 + 2 * d + 1 = 2 * (1 + d) + 1 by ring]
    exact qrSVDSeq_odd_isLowerTrapezoidal A (1 + d)
  have hM_pos : ∀ d a, 0 < M d a a := fun d a ↦ by
    have hdet := (Matrix.det_of_isUpperTriangular (hM_tri d)) ▸ hsig_det (2 + 2 * d)
    exact lt_of_le_of_ne (qrSVDSeq_diag_nonneg A (by omega) a a rfl)
      ((Finset.prod_ne_zero_iff.mp hdet a (Finset.mem_univ a)).symm)
  have hL_pos : ∀ d a, 0 < L d a a := fun d a ↦ by
    have hdet := (Matrix.det_of_isUpperTriangular (hL_tri d)) ▸
      (Matrix.det_transpose (L d)).symm ▸ hsig_det (2 + 2 * d + 1)
    exact lt_of_le_of_ne (qrSVDSeq_diag_nonneg A (by omega) a a rfl)
      ((Finset.prod_ne_zero_iff.mp hdet a (Finset.mem_univ a)).symm)
  have hQt_orth : ∀ d, Qt d ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    fun _ ↦ algQRDecomposition_Q_mem_orthogonalGroup _
  have hQ_orth : ∀ d, Q d ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    fun _ ↦ algQRDecomposition_Q_mem_orthogonalGroup _
  have h1 : ∀ d, (M d)ᵀ = Qt d * (L d)ᵀ := fun d ↦ by
    rw [show (L d)ᵀ = (algQRDecomposition (M d)ᵀ).2 by
      simp [L, M, show 2 + 2 * d + 1 = 2 * (1 + d) + 1 by ring, qrSVDSeq_odd,
        show 2 * (1 + d) = 2 + 2 * d by ring]]
    exact (algQRDecomposition_mul (M d)ᵀ).symm
  have h2 : ∀ d, L d = Q d * M (d + 1) := fun d ↦ by
    rw [show M (d + 1) = (algQRDecomposition (L d)).2 by
      simp [M, L, show 2 + 2 * (d + 1) = 2 * (1 + d) + 2 by ring, qrSVDSeq_even_succ,
        show 2 * (1 + d) + 1 = 2 + 2 * d + 1 by ring]]
    exact (algQRDecomposition_mul (L d)).symm
  obtain ⟨⟨Q_inf, hQ_inf, hP_lim⟩, hsim, hM_qt⟩ :=
    posDiag_orthProd_converges hQt_orth hQ_orth hM_tri hL_tri hM_pos hL_pos h1 h2
  let G_inf := Q_infᵀ * ((M 0)ᵀ * M 0) * Q_inf
  have hG_lim : Filter.Tendsto (fun d ↦ (M d)ᵀ * M d) Filter.atTop (nhds G_inf) := by
    rw [← funext hsim]
    exact tendsto_matrix_mul (tendsto_matrix_mul (tendsto_matrix_transpose hP_lim)
      tendsto_const_nhds) hP_lim
  have hQ_det : Q_inf.det ≠ 0 := right_ne_zero_of_mul <| by
    rw [← Matrix.det_mul, orthogonal_mul_self hQ_inf, Matrix.det_one]; exact one_ne_zero
  have hG_det : G_inf.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hQ_det (mul_ne_zero (hsig_det 2) (hsig_det 2))) hQ_det
  have hM_bdd : ∀ d, M d ∈ Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℝ) A.spectralNorm := by
    intro d; rw [Metric.mem_closedBall, dist_zero_right, ← Matrix.spectralNorm_eq_l2OpNorm]
    rw [← qrSVDSeq_reconstruct A (2 + 2 * d), (isOrthonormalCols_of_mem_orthogonalGroup
      (qrSVDSeq_V_mem_orthogonalGroup A _)).spectralNorm_mul_transpose_right,
      (isOrthonormalCols_of_mem_orthogonalGroup
        (qrSVDSeq_U_mem_orthogonalGroup A _)).spectralNorm_mul_left]
  have hcluster : ∀ {φ : ℕ → ℕ}, Filter.Tendsto φ Filter.atTop Filter.atTop →
      ∀ {X : Matrix (Fin n) (Fin n) ℝ}, Filter.Tendsto (M ∘ φ) Filter.atTop (nhds X) →
      X.IsUpperTriangular ∧ (∀ a, 0 < X a a) ∧ Xᵀ * X = G_inf := by
    intro φ hφ X hX
    have hX_gram : Xᵀ * X = G_inf :=
      tendsto_nhds_unique (tendsto_matrix_mul (tendsto_matrix_transpose hX) hX) (hG_lim.comp hφ)
    have hX_det : X.det ≠ 0 := right_ne_zero_of_mul
      (by rw [← Matrix.det_mul, hX_gram]; exact hG_det)
    rcases tendsto_isUpperTriangular_posDiag (fun k ↦ hM_tri (φ k)) (fun k ↦ hM_pos (φ k))
      hX hX_det with ⟨h1', h2'⟩
    exact ⟨h1', h2', hX_gram⟩
  obtain ⟨M_star, _, φ₀, hφ₀_mono, hφ₀_lim⟩ :=
    (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℝ) A.spectralNorm).tendsto_subseq hM_bdd
  rcases hcluster hφ₀_mono.tendsto_atTop hφ₀_lim with ⟨hMs_tri, hMs_pos, hMs_gram⟩
  have hM_lim : Filter.Tendsto M Filter.atTop (nhds M_star) := by
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨X, _, ms, hms_mono, hms_lim⟩ :=
      (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℝ) A.spectralNorm).tendsto_subseq
        fun k ↦ hM_bdd (ns k)
    rcases hcluster (hns.comp hms_mono.tendsto_atTop) hms_lim with ⟨hX_tri, hX_pos, hX_gram⟩
    have htr_eq : Xᵀ = M_starᵀ := Matrix.IsLowerTriangular.eq_of_mul_transpose_self_eq
      (fun _ _ h ↦ hX_tri h) (fun _ _ h ↦ hMs_tri h) hX_pos hMs_pos
      (by simpa using hX_gram.trans hMs_gram.symm)
    rw [← Matrix.transpose_transpose M_star, ← htr_eq, Matrix.transpose_transpose]
    exact ⟨ms, hms_lim⟩
  have hQt_one : Filter.Tendsto Qt Filter.atTop (nhds 1) := by
    rw [funext fun d ↦ show Qt d = (orthProd Qt d)ᵀ * orthProd Qt (d + 1) by
      simp [orthProd, ← Matrix.mul_assoc,
        orthogonal_mul_self (orthProd_mem_orthogonalGroup hQt_orth d)],
      ← orthogonal_mul_self hQ_inf]
    exact tendsto_matrix_mul (tendsto_matrix_transpose hP_lim)
      ((Filter.tendsto_add_atTop_iff_nat 1).mpr hP_lim)
  exact ⟨M_star, tendsto_matrix_atTop_iff_spectralNorm.mp <| tendsto_of_even_odd_shift 2 hM_lim
    (by simpa [funext hM_qt] using tendsto_matrix_mul hM_lim hQt_one)⟩

/-- Concrete non-vacuity verification on the invertible non-diagonal `2 × 2` matrix
`Matrix.of ![![2, 1], ![1, 1]]`: `qrSVDSeq` converges unconditionally in `U`, `sigma`, and `V` to
an exact SVD representation. -/
theorem qrSVDSeq_converges_fin_two_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 1]]
    ¬ IsRectDiagonal A ∧
      ∃ (U Sig V : Matrix (Fin 2) (Fin 2) ℝ),
        IsSVDRep A U Sig V ∧
        ∀ ε > 0, ∃ k_ε : ℕ, ∀ t ≥ k_ε,
          max ((qrSVDSeq A t).U - U).spectralNorm
            (max ((qrSVDSeq A t).sigma - Sig).spectralNorm
              ((qrSVDSeq A t).V - V).spectralNorm) ≤ ε := by
  intro A
  have hdet : A.det ≠ 0 := by rw [Matrix.det_fin_two]; norm_num [A]
  obtain ⟨S, hS⟩ := qrSVDSeq_sigma_converges_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet))
  exact ⟨fun h ↦ one_ne_zero (isRectDiagonal_iff.mp h 0 1 (by decide)),
    lemma_2_1_qrSVD_convergence A hS⟩

end Papers.arxiv_2602_18950
