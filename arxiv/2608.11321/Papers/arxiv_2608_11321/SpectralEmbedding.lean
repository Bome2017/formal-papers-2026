module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lucas S. Sibemberg,
   Alexander Van Werde, "Spectral graph clustering with inhomogeneous latent geometry",
   arXiv:2608.11321 (v1), https://arxiv.org/abs/2608.11321. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11321.GramApprox
public import Papers.arxiv_2608_11321.DBSCAN
public import TauCeti.Analysis.InnerProductSpace.Spectral.Eigenframe

/-!
# Limiting Spectral Embeddings and Sample Eigenmatrices

Spectral set rescaling, eigenvalue counting, Procrustes distance, and limiting sample
eigenmatrices `Ψ_B` and `Ψ̃_B` for Avrachenkov, Sibemberg, and Van Werde, *Spectral graph
clustering with inhomogeneous latent geometry* (`arXiv:2608.11321v1`), Sections 3 and 5
(eqs. `eq: Def_psi`, `eq:Procruste`, `eq:GiddyWisp`, `eq:Procruste2`):

* `scaleSet`, `eigCountIn`, `unitNormCol`, `hatPsiMat`, `procrustesDist`: spectral set rescaling,
  eigenvalue counting, unit column normalization, spectral embedding matrices, and orthogonal
  Procrustes distance.
* `BlockEigenData.sampleEigenMat`, `MultiClusterModel.sampleEigenMat`,
  `TwoClusterModel.sampleEigenMat` (and `sampleEmbedding`): limiting sample eigenmatrices `Ψ_B`
  and `Ψ̃_B` formed from normalized sampled eigenfunctions.

All results in this module are proved under standard Lean axioms.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2608_11321

/-! ### 1. Rescaling, Eigenvalue Counting, Normalization, and Procrustes Distance -/

section Helpers

/-- Rescale a real set by `c`, mapping `B ↦ c · B`. -/
def scaleSet (c : ℝ) (B : Set ℝ) : Set ℝ :=
  (fun y ↦ c * y) '' B

lemma scaleSet_def (c : ℝ) (B : Set ℝ) : scaleSet c B = (fun y ↦ c * y) '' B := by rfl

@[simp]
lemma mem_scaleSet_iff {c : ℝ} {B : Set ℝ} {x : ℝ} :
    x ∈ scaleSet c B ↔ ∃ y ∈ B, c * y = x := by rfl

lemma mem_scaleSet_iff_of_pos {c : ℝ} (hc : 0 < c) {B : Set ℝ} {x : ℝ} :
    x ∈ scaleSet c B ↔ c⁻¹ * x ∈ B := by
  refine ⟨?_, fun hx ↦ ⟨c⁻¹ * x, hx, mul_inv_cancel_left₀ hc.ne' x⟩⟩
  rintro ⟨y, hy, rfl⟩
  rwa [inv_mul_cancel_left₀ hc.ne']

lemma mem_scaleSet_inv_iff_of_pos {c : ℝ} (hc : 0 < c) {B : Set ℝ} {x : ℝ} :
    c⁻¹ * x ∈ B ↔ x ∈ scaleSet c B :=
  (mem_scaleSet_iff_of_pos hc).symm

lemma measurableSet_scaleSet_of_pos {c : ℝ} (hc : 0 < c) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (scaleSet c B) := by
  have heq : scaleSet c B = (fun x : ℝ ↦ c⁻¹ * x) ⁻¹' B := by
    ext x; exact mem_scaleSet_iff_of_pos hc
  rw [heq]
  exact hB.preimage (measurable_const.mul measurable_id)

/-- Number of eigenvalues of a symmetric real matrix `A` lying in `Λ` (0 if not symmetric). -/
noncomputable def eigCountIn {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Λ : Set ℝ) : ℕ := by
  classical
  exact if hA : A.IsSymm then
    (Finset.univ.filter fun j : Fin n ↦
      (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues j ∈ Λ).card
  else 0

lemma eigCountIn_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Λ : Set ℝ) :
    eigCountIn A Λ = by
      classical
      exact if hA : A.IsSymm then
        (Finset.univ.filter fun j : Fin n ↦
          (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues j ∈ Λ).card
      else 0 := by rfl

lemma eigCountIn_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (Λ : Set ℝ) [DecidablePred (· ∈ Λ)] :
    eigCountIn A Λ =
      (Finset.univ.filter fun j : Fin n ↦
        (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues j ∈ Λ).card := by
  classical
  rw [eigCountIn_def]
  split_ifs
  congr 1; ext j; simp

lemma eigCountIn_smul_inv_eq_scaleSet {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {c : ℝ} (hc : 0 < c) (B : Set ℝ) :
    eigCountIn (c⁻¹ • A) B = eigCountIn A (scaleSet c B) := by
  classical
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hHc : (c⁻¹ • A).IsHermitian := hH.smul (IsSelfAdjoint.all c⁻¹)
  have hAc : (c⁻¹ • A).IsSymm := Matrix.isHermitian_iff_isSymm.mp hHc
  rw [eigCountIn_of_isSymm hAc, eigCountIn_of_isSymm hA]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have heig : hHc.eigenvalues j = c⁻¹ * hH.eigenvalues j := by
    rw [eigenvalues_eq_eigenvalues_fin_equiv hHc j, eigenvalues_eq_eigenvalues_fin_equiv hH j,
      eigenvalues_fin_smul_of_pos hH (inv_pos.mpr hc)]
  rw [heig, mem_scaleSet_iff_of_pos hc]

/-- Rescale a vector to unit Euclidean norm, preserving `0`. -/
noncomputable def unitNormCol {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if ‖u‖ = 0 then 0 else ‖u‖⁻¹ • u

lemma unitNormCol_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    unitNormCol u = by classical exact if ‖u‖ = 0 then 0 else ‖u‖⁻¹ • u := by rfl

@[simp]
lemma unitNormCol_zero {n : ℕ} : unitNormCol (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  classical
  simp [unitNormCol]

lemma unitNormCol_of_ne_zero {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    unitNormCol u = ‖u‖⁻¹ • u := by
  classical
  rw [unitNormCol_def, ite_eq_right_iff.mpr fun h ↦ (norm_ne_zero_iff.mpr hu h).elim]

lemma unitNormCol_smul_pos {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : 0 < c) :
    unitNormCol (c • u) = unitNormCol u := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hcu : c • u ≠ 0 := smul_ne_zero hc.ne' hu
    rw [unitNormCol_of_ne_zero hcu, unitNormCol_of_ne_zero hu, norm_smul,
      Real.norm_of_nonneg hc.le, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne',
      mul_one]

lemma norm_sub_unitNormCol_le {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    ‖u - unitNormCol u‖ ≤ |‖u‖ ^ 2 - 1| := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hn_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    rw [unitNormCol_of_ne_zero hu, show u - ‖u‖⁻¹ • u = (1 - ‖u‖⁻¹) • u by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs]
    conv_lhs => rhs; rw [← abs_of_pos hn_pos]
    rw [← abs_mul, sub_mul, one_mul, inv_mul_cancel₀ hn_pos.ne']
    have hfac : |‖u‖ ^ 2 - 1| = |‖u‖ - 1| * |‖u‖ + 1| := by rw [← abs_mul]; congr 1; ring
    have hge1 : (1 : ℝ) ≤ |‖u‖ + 1| := by
      rw [abs_of_nonneg (by positivity)]; linarith [norm_nonneg u]
    rw [hfac]
    exact le_mul_of_one_le_right (abs_nonneg _) hge1

/-- Matrix `Ψ̂_B` of size `n × m` whose rows are the spectral embedding vectors `V_hat w`. -/
def hatPsiMat {n m : ℕ} (V_hat : Fin n → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun w i ↦ V_hat w i

lemma hatPsiMat_def {n m : ℕ} (V_hat : Fin n → EuclideanSpace ℝ (Fin m)) :
    hatPsiMat V_hat = Matrix.of fun w i ↦ V_hat w i := by rfl

@[simp]
lemma hatPsiMat_apply {n m : ℕ} (V_hat : Fin n → EuclideanSpace ℝ (Fin m))
    (w : Fin n) (i : Fin m) : hatPsiMat V_hat w i = V_hat w i := by rfl

lemma isSpectralEmbedding_to_orderedEigenframe {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {hA : A.IsSymm} {c : ℝ} (hc : 0 < c) {B : Set ℝ}
    {V_hat : Fin n → EuclideanSpace ℝ (Fin m)}
    (hV : IsSpectralEmbedding A hA (scaleSet c B) m V_hat) :
    ∃ (e : Fin m ↪ Fin n) (u : Fin m → EuclideanSpace ℝ (Fin n)),
      hatPsiMat V_hat = matOfCols u ∧
      Set.range e =
        {k : Fin n | (Matrix.isSymmetric_toEuclideanLin_iff.mpr
          ((Matrix.isHermitian_iff_isSymm.mpr hA).smul (IsSelfAdjoint.all c⁻¹))).eigenvalues
            finrank_euclideanSpace_fin k ∈ B} ∧
      LinearMap.IsSymmetric.IsOrderedEigenframe
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr
          ((Matrix.isHermitian_iff_isSymm.mpr hA).smul (IsSelfAdjoint.all c⁻¹)))
        finrank_euclideanSpace_fin e u := by
  rcases isSpectralEmbedding_iff.mp hV with ⟨e₀, u, hr₀, hu_orth, hu_eig, hu_V⟩
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let hHc : (c⁻¹ • A).IsHermitian := hH.smul (IsSelfAdjoint.all c⁻¹)
  let hA_symm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHc
  let e : Fin m ↪ Fin n := e₀.trans (finEigEquiv n).toEmbedding
  have heig : ∀ j : Fin n, hHc.eigenvalues j = c⁻¹ * hH.eigenvalues j := fun j ↦ by
    rw [eigenvalues_eq_eigenvalues_fin_equiv hHc j, eigenvalues_eq_eigenvalues_fin_equiv hH j,
      eigenvalues_fin_smul_of_pos hH (inv_pos.mpr hc)]
  have hfin : ∀ k : Fin n, hA_symm.eigenvalues finrank_euclideanSpace_fin k =
      hHc.eigenvalues ((finEigEquiv n).symm k) := fun k ↦ by
    rw [eigenvalues_eq_eigenvalues_fin_equiv hHc ((finEigEquiv n).symm k)]
    simp only [Equiv.apply_symm_apply]
  refine ⟨e, u, by ext w i; simp [hu_V w i], ?_, ?_⟩
  · ext k
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : e₀ i ∈ Set.range e₀ := ⟨i, rfl⟩
      rw [hr₀, Set.mem_ofPred_eq, mem_scaleSet_iff_of_pos hc] at hi
      have he_eq : e i = finEigEquiv n (e₀ i) := rfl
      rw [he_eq, hfin, Equiv.symm_apply_apply, heig]
      exact hi
    · intro hk
      rw [hfin, heig, mem_scaleSet_inv_iff_of_pos hc] at hk
      have hmem : (finEigEquiv n).symm k ∈ Set.range e₀ := by rwa [hr₀]
      rcases hmem with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      change finEigEquiv n (e₀ i) = k
      rw [hi, Equiv.apply_symm_apply]
  · rw [LinearMap.IsSymmetric.isOrderedEigenframe_iff]
    refine ⟨hu_orth, fun i ↦ ?_⟩
    have hlin : (c⁻¹ • A).toEuclideanLin (u i) = c⁻¹ • (A.toEuclideanLin (u i)) := by
      rw [Matrix.toEuclideanLin.map_smul, LinearMap.smul_apply]
    have hfin_i : hA_symm.eigenvalues finrank_euclideanSpace_fin (e i) = hHc.eigenvalues (e₀ i) :=
      (eigenvalues_eq_eigenvalues_fin_equiv hHc (e₀ i)).symm
    rw [hlin, hu_eig i, smul_smul, ← heig (e₀ i), ← hfin_i]
    simp

/-- Orthogonal Procrustes distance `inf_{O ∈ O(m)} ‖A O - B‖_F`. -/
noncomputable def procrustesDist {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  sInf {d : ℝ | ∃ O ∈ Matrix.orthogonalGroup (Fin m) ℝ, d = frobeniusNorm (A * O - B)}

lemma procrustesDist_def {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ) :
    procrustesDist A B =
      sInf {d : ℝ | ∃ O ∈ Matrix.orthogonalGroup (Fin m) ℝ, d = frobeniusNorm (A * O - B)} := by
  rfl

lemma exists_procrustesDist_eq {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ) :
    ∃ O ∈ Matrix.orthogonalGroup (Fin m) ℝ, procrustesDist A B = frobeniusNorm (A * O - B) := by
  obtain ⟨O, hO, hmin⟩ := exists_isMinOn_frobeniusNorm_orthogonalGroup n m A B
  refine ⟨O, hO, IsLeast.csInf_eq ⟨⟨O, hO, rfl⟩, ?_⟩⟩
  rintro d ⟨O', hO', rfl⟩
  exact hmin O' hO'

lemma procrustesDist_nonneg {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ procrustesDist A B := by
  obtain ⟨O, _, hO⟩ := exists_procrustesDist_eq A B
  rw [hO]
  exact frobeniusNorm_nonneg _

lemma procrustesDist_le {n m : ℕ} {A B : Matrix (Fin n) (Fin m) ℝ}
    {O : Matrix (Fin m) (Fin m) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    procrustesDist A B ≤ frobeniusNorm (A * O - B) := by
  refine csInf_le ⟨0, ?_⟩ ⟨O, hO, rfl⟩
  rintro d ⟨O', _, rfl⟩
  exact frobeniusNorm_nonneg _

lemma procrustesDist_lt_iff {n m : ℕ} {A B : Matrix (Fin n) (Fin m) ℝ} {ε : ℝ} :
    procrustesDist A B < ε ↔
      ∃ O ∈ Matrix.orthogonalGroup (Fin m) ℝ, frobeniusNorm (A * O - B) < ε := by
  refine ⟨fun h ↦ ?_, fun ⟨O, hO, hlt⟩ ↦ (procrustesDist_le hO).trans_lt hlt⟩
  obtain ⟨O, hO, hmin⟩ := exists_procrustesDist_eq A B
  exact ⟨O, hO, hmin ▸ h⟩

end Helpers

/-! ### 2. Limiting Sample Eigenmatrices and Spectral Embeddings -/

namespace BlockEigenData

variable {d k : ℕ} {M : MultiClusterModel d k} (D : BlockEigenData M)

/-- Finite set of block-kernel eigenpair indices whose limiting eigenvalue lies in `B`. -/
noncomputable def eigPairFinset {B : Set ℝ} (h0 : (0 : ℝ) ∉ closure B) :
    Finset (Fin k × M.kernelEigenIdx) :=
  (D.finite_eigPair_mem h0).toFinset

lemma eigPairFinset_def {B : Set ℝ} (h0 : (0 : ℝ) ∉ closure B) :
    D.eigPairFinset h0 = (D.finite_eigPair_mem h0).toFinset := by rfl

@[simp]
lemma mem_eigPairFinset {B : Set ℝ} (h0 : (0 : ℝ) ∉ closure B)
    {p : Fin k × M.kernelEigenIdx} :
    p ∈ D.eigPairFinset h0 ↔ D.eigPair p ∈ B := by
  simp [eigPairFinset, Set.Finite.mem_toFinset]

/-- Canonical enumeration of `{p | D.eigPair p ∈ B}` by `Fin (M.spectralCount B)`. -/
noncomputable def eigPairIdx {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B) :
    Fin (M.spectralCount B) ≃ {p : Fin k × M.kernelEigenIdx // D.eigPair p ∈ B} :=
  let e1 : {p : Fin k × M.kernelEigenIdx // D.eigPair p ∈ B} ≃ D.eigPairFinset h0 :=
    ⟨fun p ↦ ⟨p.1, (D.mem_eigPairFinset h0).mpr p.2⟩,
      fun p ↦ ⟨p.1, (D.mem_eigPairFinset h0).mp p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e2 : D.eigPairFinset h0 ≃ Fin (M.spectralCount B) :=
    (D.eigPairFinset h0).equivFinOfCardEq (D.card_filter_eigPair_eq_spectralCount hB h0)
  (e1.trans e2).symm

lemma eigPairIdx_mem {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (j : Fin (M.spectralCount B)) : D.eigPair (D.eigPairIdx hB h0 j).1 ∈ B :=
  (D.eigPairIdx hB h0 j).2

/-- Unit-normalized sampled eigenfunction vector `(ψ_p)_v ∝ Ψ_p(z_v)`. -/
noncomputable def sampleEigenCol (p : Fin k × M.kernelEigenIdx) (n : ℕ)
    (z : Fin n → M.X × Fin k) : EuclideanSpace ℝ (Fin n) :=
  unitNormCol (WithLp.toLp 2 fun v ↦ D.contEigenfun p (z v))

lemma sampleEigenCol_def (p : Fin k × M.kernelEigenIdx) (n : ℕ) (z : Fin n → M.X × Fin k) :
    D.sampleEigenCol p n z = unitNormCol (WithLp.toLp 2 fun v ↦ D.contEigenfun p (z v)) := by
  rfl

@[simp]
lemma sampleEigenCol_apply (p : Fin k × M.kernelEigenIdx) (n : ℕ) (z : Fin n → M.X × Fin k) :
    D.sampleEigenCol p n z = unitNormCol (WithLp.toLp 2 fun v ↦ D.contEigenfun p (z v)) := by
  rfl

lemma sampleEigenCol_eq_unitNormCol_evalMat {r n : ℕ} (hn : 1 ≤ n)
    (f : Fin r ↪ Fin k × M.kernelEigenIdx) (j : Fin r) (z : Fin n → M.X × Fin k) :
    D.sampleEigenCol (f j) n z = unitNormCol (colVec (D.evalMat f n z) j) := by
  have hc : 0 < Real.sqrt (n : ℝ)⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr (by exact_mod_cast hn))
  have hcol : colVec (D.evalMat f n z) j =
      Real.sqrt (n : ℝ)⁻¹ • (WithLp.toLp 2 fun v ↦ D.contEigenfun (f j) (z v)) := by
    ext v; simp
  rw [hcol, unitNormCol_smul_pos _ hc, sampleEigenCol_def]

/-- Limiting `n × ν̃(B)` matrix of normalized sampled eigenfunctions (`eq: Def_psi` /
`eq:GiddyWisp`). -/
noncomputable def sampleEigenMat {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.X × Fin k) : Matrix (Fin n) (Fin (M.spectralCount B)) ℝ :=
  matOfCols fun j ↦ D.sampleEigenCol (D.eigPairIdx hB h0 j).1 n z

lemma sampleEigenMat_def {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.X × Fin k) :
    D.sampleEigenMat hB h0 n z =
      matOfCols fun j ↦ D.sampleEigenCol (D.eigPairIdx hB h0 j).1 n z := by rfl

@[simp]
lemma sampleEigenMat_apply {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.X × Fin k) (v : Fin n) (j : Fin (M.spectralCount B)) :
    D.sampleEigenMat hB h0 n z v j =
      D.sampleEigenCol (D.eigPairIdx hB h0 j).1 n z v := by
  simp [sampleEigenMat]

/-- Limiting vertex spectral embedding `V_v` into `EuclideanSpace ℝ (Fin (M.spectralCount B))`. -/
noncomputable def sampleEmbedding {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.X × Fin k) (v : Fin n) :
    EuclideanSpace ℝ (Fin (M.spectralCount B)) :=
  WithLp.toLp 2 fun j ↦ D.sampleEigenMat hB h0 n z v j

lemma sampleEmbedding_def {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.X × Fin k) :
    D.sampleEmbedding hB h0 n z = fun v ↦
      WithLp.toLp 2 fun j ↦ D.sampleEigenMat hB h0 n z v j := by rfl

@[simp]
lemma sampleEmbedding_apply {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.X × Fin k) (v : Fin n) (j : Fin (M.spectralCount B)) :
    D.sampleEmbedding hB h0 n z v j = D.sampleEigenMat hB h0 n z v j := by rfl

@[simp]
lemma hatPsiMat_sampleEmbedding_eq {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.X × Fin k) :
    hatPsiMat (D.sampleEmbedding hB h0 n z) = D.sampleEigenMat hB h0 n z := by
  ext v j; simp

end BlockEigenData

namespace MultiClusterModel

variable {d k : ℕ} (M : MultiClusterModel d k)

lemma spectralMeasure_toReal_eq_spectralCount {B : Set ℝ} (hB : MeasurableSet B)
    (h0 : (0 : ℝ) ∉ closure B) :
    (M.spectralMeasure B).toReal = (M.spectralCount B : ℝ) := by
  rw [M.spectralMeasure_apply_eq_card hB h0, M.spectralCount_eq_card hB h0,
    ENNReal.toReal_natCast]

/-- Limiting `n × ν̃(B)` sample eigenmatrix `Ψ̃_B` (`eq:GiddyWisp` / `eq:Procruste2`). -/
noncomputable def sampleEigenMat {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.X × Fin k) : Matrix (Fin n) (Fin (M.spectralCount B)) ℝ :=
  M.blockEigenData.sampleEigenMat hB h0 n z

lemma sampleEigenMat_def {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.X × Fin k) :
    M.sampleEigenMat hB h0 n z = M.blockEigenData.sampleEigenMat hB h0 n z := by rfl

@[simp]
lemma sampleEigenMat_apply {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.X × Fin k) (v : Fin n) (j : Fin (M.spectralCount B)) :
    M.sampleEigenMat hB h0 n z v j =
      M.blockEigenData.sampleEigenMat hB h0 n z v j := by rfl

/-- Limiting vertex spectral embedding `V_w` for `MultiClusterModel` (`main.tex:1329`). -/
noncomputable def sampleEmbedding {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.X × Fin k) (v : Fin n) :
    EuclideanSpace ℝ (Fin (M.spectralCount B)) :=
  M.blockEigenData.sampleEmbedding hB h0 n z v

lemma sampleEmbedding_def {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.X × Fin k) :
    M.sampleEmbedding hB h0 n z = M.blockEigenData.sampleEmbedding hB h0 n z := by rfl

@[simp]
lemma sampleEmbedding_apply {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.X × Fin k) (v : Fin n) (j : Fin (M.spectralCount B)) :
    M.sampleEmbedding hB h0 n z v j =
      M.blockEigenData.sampleEmbedding hB h0 n z v j := by rfl

@[simp]
lemma hatPsiMat_sampleEmbedding_eq {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.X × Fin k) :
    hatPsiMat (M.sampleEmbedding hB h0 n z) = M.sampleEigenMat hB h0 n z := by
  ext v j; simp

end MultiClusterModel

namespace TwoClusterModel

variable {d : ℕ} (M : TwoClusterModel d)

lemma blockEigenData_contEigenfun_zero (i : M.toMultiCluster.kernelEigenIdx)
    (x : M.toMultiCluster.X) (s : Fin 2) :
    M.blockEigenData.contEigenfun (0, i) (x, s) =
      M.toMultiCluster.contRep (M.toMultiCluster.kernelEigenvalues i)
        (M.toMultiCluster.kernelEigenbasis i) x := by
  simp [BlockEigenData.contEigenfun_apply]

lemma blockEigenData_contEigenfun_one (i : M.toMultiCluster.kernelEigenIdx)
    (x : M.toMultiCluster.X) (s : Fin 2) :
    M.blockEigenData.contEigenfun (1, i) (x, s) =
      (if s = 0 then (1 : ℝ) else -1) *
        M.toMultiCluster.contRep (M.toMultiCluster.kernelEigenvalues i)
          (M.toMultiCluster.kernelEigenbasis i) x := by
  fin_cases s <;> simp [BlockEigenData.contEigenfun_apply]

/-- Limiting `n × ν(B)` sample eigenmatrix `Ψ_B` with columns `ψ_i^+` and `ψ_i^-`
(`eq: Def_psi` / `eq:Procruste`). -/
noncomputable def sampleEigenMat {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.toMultiCluster.X × Fin 2) :
    Matrix (Fin n) (Fin (M.toMultiCluster.spectralCount B)) ℝ :=
  M.blockEigenData.sampleEigenMat hB h0 n z

lemma sampleEigenMat_def {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.toMultiCluster.X × Fin 2) :
    M.sampleEigenMat hB h0 n z = M.blockEigenData.sampleEigenMat hB h0 n z := by rfl

@[simp]
lemma sampleEigenMat_apply {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.toMultiCluster.X × Fin 2) (v : Fin n)
    (j : Fin (M.toMultiCluster.spectralCount B)) :
    M.sampleEigenMat hB h0 n z v j =
      M.blockEigenData.sampleEigenMat hB h0 n z v j := by rfl

/-- Limiting vertex spectral embedding `V_w` for `TwoClusterModel` (`main.tex:596`). -/
noncomputable def sampleEmbedding {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.toMultiCluster.X × Fin 2) (v : Fin n) :
    EuclideanSpace ℝ (Fin (M.toMultiCluster.spectralCount B)) :=
  M.blockEigenData.sampleEmbedding hB h0 n z v

lemma sampleEmbedding_def {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.toMultiCluster.X × Fin 2) :
    M.sampleEmbedding hB h0 n z = M.blockEigenData.sampleEmbedding hB h0 n z := by rfl

@[simp]
lemma sampleEmbedding_apply {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.toMultiCluster.X × Fin 2) (v : Fin n)
    (j : Fin (M.toMultiCluster.spectralCount B)) :
    M.sampleEmbedding hB h0 n z v j =
      M.blockEigenData.sampleEmbedding hB h0 n z v j := by rfl

@[simp]
lemma hatPsiMat_sampleEmbedding_eq {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ closure B)
    (n : ℕ) (z : Fin n → M.toMultiCluster.X × Fin 2) :
    hatPsiMat (M.sampleEmbedding hB h0 n z) = M.sampleEigenMat hB h0 n z := by
  ext v j; simp

end TwoClusterModel

end Papers.arxiv_2608_11321
