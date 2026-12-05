module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vance Faber, Jarek Liesen, Jörg Liesen,
   Petr Tichý, "On the cyclic limiting behavior of the restarted Arnoldi algorithm for real
   symmetric matrices with restart length $s=2$", arXiv:2610.16492,
   https://arxiv.org/abs/2610.16492. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2610_16492.PolynomialConvergence
public import Papers.arxiv_2610_16492.SequenceAnalysis

/-!
# Active Eigenvalue Stabilization, Limit Eigenvalue Support, and Grade-Three Convergence

Develops Sections 3 and 4 of *On the cyclic limiting behavior of the restarted Arnoldi algorithm
for real symmetric matrices with restart length $s = 2$*
(`arnoldi_s2_new.tex`):

1. **Strict residual height and stabilization** (`strict_residualSq_lt_limit`,
   `activeEigenvalues_restartedArnoldiSeq_antitone`, `exists_stabilized_activeEigenvalues`):
   non-stationary residuals satisfy $H_k < H_{k+1} < H$, and active eigenvalue sets stabilize at
   $S_{\mathrm{tail}}$.
2. **Spectral coordinates** (`eigenProjection_restartedArnoldiSeq_eq`,
   `restartedArnoldiSeq_tail_expansion`, `inner_activeUnitEigenvector_restartedArnoldiSeq_succ`,
   `inner_activeUnitEigenvector_restartedArnoldiSeq_add_two`,
   `clusterPt_restartedArnoldiSeq_tail_expansion`): expansions and recurrences in the fixed
   orthonormal active unit eigenvectors of $v_0$.
3. **Limit active eigenvalues and grade-three convergence**
   (`activeEigenvalues_clusterPt_subset_limitActive`,
   `finite_even_clusterPts_krylovBreakdownIdx_eq_three`,
   `tendsto_restartedArnoldiSeq_of_limitActive_card_eq_three`): every parity cluster point has
   active support in $S = \{\mu \in S_{\mathrm{tail}} : Q_*(\mu) = H\}$ with $3 \le |S| \le 4$,
   even grade-$3$ cluster points are finite, and $|S| = 3$ implies convergence of $(v_{2j})$ and
   $(v_{2j+1})$.

## Main declarations

- `strict_residualSq_lt_limit`, `activeEigenvalues_restartedArnoldiSeq_antitone`,
  `exists_stabilized_activeEigenvalues`, `exists_aeval_restartedArnoldiSeq`,
  `restartedArnoldiSeq_mem_span_activeUnitEigenvector`,
  `eigenProjection_restartedArnoldiSeq_eq`,
  `inner_activeUnitEigenvector_restartedArnoldiSeq_ne_zero_iff`,
  `restartedArnoldiSeq_eq_sum_activeEigenvalues_init`, `restartedArnoldiSeq_tail_expansion`,
  `krylovPolyInner_restartedArnoldiSeq_eq_sum`,
  `inner_activeUnitEigenvector_restartedArnoldiSeq_succ`,
  `inner_activeUnitEigenvector_restartedArnoldiSeq_add_two`,
  `clusterPt_restartedArnoldiSeq_tail_expansion`,
  `clusterPt_restartedArnoldiSeq_subset_expansion`.
- `limitActiveEigenvalues`, `limitActiveEigenvalues_def`, `mem_limitActiveEigenvalues_iff`,
  `limitActiveEigenvalues_subset`, `activeEigenvalues_clusterPt_subset_limitActive`,
  `tendsto_inner_activeUnitEigenvector_zero_of_notMem`,
  `finite_even_clusterPts_krylovBreakdownIdx_eq_three`,
  `tendsto_restartedArnoldiSeq_of_limitActive_card_eq_three`.

## Source correspondence

- `arnoldi_s2_new.tex`, Section `\label{sec:active}`:
  - `\eqref{eq:strict-height}`: `strict_residualSq_lt_limit`.
  - `\eqref{eq:spectral-coordinates}`, active stabilization, recurrences, and cluster expansions:
    `activeEigenvalues_restartedArnoldiSeq_antitone`, `exists_stabilized_activeEigenvalues`,
    `exists_aeval_restartedArnoldiSeq`, `restartedArnoldiSeq_mem_span_activeUnitEigenvector`,
    `eigenProjection_restartedArnoldiSeq_eq`,
    `inner_activeUnitEigenvector_restartedArnoldiSeq_ne_zero_iff`,
    `restartedArnoldiSeq_eq_sum_activeEigenvalues_init`, `restartedArnoldiSeq_tail_expansion`,
    `krylovPolyInner_restartedArnoldiSeq_eq_sum`,
    `inner_activeUnitEigenvector_restartedArnoldiSeq_succ`,
    `inner_activeUnitEigenvector_restartedArnoldiSeq_add_two`,
    `clusterPt_restartedArnoldiSeq_tail_expansion`,
    `clusterPt_restartedArnoldiSeq_subset_expansion`.
  - Section 3 unlabelled Lemma ($S := \{\mu_j : Q_*(\mu_j) = H\}$, $3 \le |S| \le 4$):
    `limitActiveEigenvalues`, `limitActiveEigenvalues_def`, `mem_limitActiveEigenvalues_iff`,
    `limitActiveEigenvalues_subset`, `activeEigenvalues_clusterPt_subset_limitActive`,
    `tendsto_inner_activeUnitEigenvector_zero_of_notMem`.
- `arnoldi_s2_new.tex`, Section `\label{sec:S3}`:
  - `finite_even_clusterPts_krylovBreakdownIdx_eq_three`,
    `tendsto_restartedArnoldiSeq_of_limitActive_card_eq_three`.
-/

public section

namespace Papers.arxiv_2610_16492
open Filter Matrix Polynomial Topology
open scoped Matrix InnerProductSpace

/-! ### 1. Strict Residual Height and Active Eigenvalue Stabilization -/

section Stabilization
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Strict height inequalities `\eqref{eq:strict-height}`: if $H_{k+1} \ne H_k$ for all $k$, then
$H_k < H_{k+1}$ and $H_k < H$ for every $k \in \mathbb{N}$. -/
theorem strict_residualSq_lt_limit {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    {H : ℝ} (hH : Tendsto (A.restartedArnoldiResidualSq 2 v₀) atTop (𝓝 H))
    (hne : ∀ k : ℕ, A.restartedArnoldiResidualSq 2 v₀ (k + 1) ≠
      A.restartedArnoldiResidualSq 2 v₀ k) :
    (∀ k : ℕ, A.restartedArnoldiResidualSq 2 v₀ k < A.restartedArnoldiResidualSq 2 v₀ (k + 1)) ∧
    (∀ k : ℕ, A.restartedArnoldiResidualSq 2 v₀ k < H) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hmono := hAh.restartedArnoldiResidualSq_mono (by omega) hv₀_norm hv₀_grade
  have hlt := fun k ↦ lt_of_le_of_ne
    (hAh.restartedArnoldiResidualSq_le_succ (by omega) hv₀_norm hv₀_grade k) (hne k).symm
  exact ⟨hlt, fun k ↦ (hlt k).trans_le
    (ge_of_tendsto hH (eventually_atTop.mpr ⟨k + 1, fun _ hm ↦ hmono hm⟩))⟩

/-- Active eigenvalues along the two-step restarted Arnoldi sequence are antitone in `k`. -/
theorem activeEigenvalues_restartedArnoldiSeq_antitone {A : Matrix I I ℝ} (hA : A.IsSymm)
    (v₀ : EuclideanSpace ℝ I) : Antitone (fun k : ℕ ↦
      (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ k)) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [A.restartedArnoldiSeq_succ_eq_smul 2 v₀ k]
  by_cases hc : (Real.sqrt (A.restartedArnoldiResidualSq 2 v₀ k))⁻¹ = 0
  · simp [hc]
  · rw [hAh.activeEigenvalues_smul_of_ne_zero _ hc]; exact hAh.activeEigenvalues_aeval_subset _ _

private lemma exists_stabilized_of_antitone_finset {α : Type*} :
    ∀ (n : ℕ) (S : ℕ → Finset α), Antitone S → (S 0).card ≤ n → ∃ K : ℕ, ∀ k ≥ K, S k = S K
  | 0, S, hant, h0 => ⟨0, fun k hk ↦ by
      have hc0 : (S 0).card = 0 := Nat.eq_zero_of_le_zero h0
      have hck : (S k).card = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.card_le_card (hant hk)).trans_eq hc0)
      rw [Finset.card_eq_zero.mp hck, Finset.card_eq_zero.mp hc0]⟩
  | n + 1, S, hant, h0 => by
    by_cases hall : ∀ k : ℕ, S k = S 0
    · exact ⟨0, fun k _ ↦ hall k⟩
    · push Not at hall; obtain ⟨k₁, hk₁_ne⟩ := hall
      have hlt : (S k₁).card < (S 0).card :=
        Finset.card_lt_card (ssubset_of_subset_of_ne (hant (Nat.zero_le k₁)) hk₁_ne)
      obtain ⟨K', hK'⟩ := exists_stabilized_of_antitone_finset n (fun m ↦ S (k₁ + m))
        (fun _ _ hab ↦ hant (Nat.add_le_add_left hab k₁)) (by rw [Nat.add_zero]; omega)
      refine ⟨k₁ + K', fun k hk ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right k₁ K').trans hk)
      exact hK' m (by omega)

/-- The active eigenvalue sets along `A.restartedArnoldiSeq 2 v₀` eventually stabilize. -/
theorem exists_stabilized_activeEigenvalues {A : Matrix I I ℝ} (hA : A.IsSymm)
    (v₀ : EuclideanSpace ℝ I) :
    let hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
    ∃ K_stab : ℕ, ∀ k ≥ K_stab, hAh.activeEigenvalues (A.restartedArnoldiSeq 2 v₀ k) =
      hAh.activeEigenvalues (A.restartedArnoldiSeq 2 v₀ K_stab) :=
  exists_stabilized_of_antitone_finset _ _ (activeEigenvalues_restartedArnoldiSeq_antitone hA v₀)
    le_rfl
end Stabilization

/-! ### 2. Spectral Coordinates in Fixed Initial Active Unit Eigenvectors -/

section SpectralCoordinates
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Every iterate `A.restartedArnoldiSeq 2 v₀ k` equals `P(A) v₀` for some real polynomial `P`. -/
theorem exists_aeval_restartedArnoldiSeq (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    ∃ P : ℝ[X], A.restartedArnoldiSeq 2 v₀ k = aeval A.toEuclideanLin P v₀ := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨(Real.sqrt (A.restartedArnoldiResidualSq 2 v₀ k))⁻¹ •
      (A.restartedArnoldiPoly 2 v₀ k * P), ?_⟩
    rw [A.restartedArnoldiSeq_succ_eq_smul 2 v₀ k, hP, map_smul, LinearMap.smul_apply, map_mul,
      Module.End.mul_eq_comp, LinearMap.comp_apply]

private lemma isSymmetric_aeval_real {A : Matrix I I ℝ} (hAh : A.IsHermitian) (P : ℝ[X]) :
    (aeval A.toEuclideanLin P).IsSymmetric := by
  have hsym := isSymmetric_toEuclideanLin_iff.mpr hAh
  have hpow : ∀ n : ℕ, (A.toEuclideanLin ^ n).IsSymmetric := fun n ↦ by
    induction n with
    | zero => intro a b; simp
    | succ n ih =>
      intro a b; rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, hsym]
      simpa only [mul_apply_eq_comp] using congr_arg (⟪a, ·⟫_ℝ)
        (LinearMap.congr_fun (Commute.pow_left (Commute.refl A.toEuclideanLin) n) b).symm
  induction P using Polynomial.induction_on' with
  | add f g hf hg => intro x y; simp [inner_add_left, inner_add_right, hf x y, hg x y]
  | monomial n c =>
    intro x y; simp [Algebra.algebraMap_eq_smul_one, inner_smul_left, inner_smul_right, hpow n x y]

private lemma eigenProjection_sum {A : Matrix I I ℝ} (hAh : A.IsHermitian) (μ : ℝ)
    {α : Type*} (s : Finset α) (f : α → EuclideanSpace ℝ I) :
    hAh.eigenProjection μ (∑ a ∈ s, f a) = ∑ a ∈ s, hAh.eigenProjection μ (f a) := by
  classical
  induction s using Finset.induction_on <;> simp_all

private lemma eigenProjection_eigenProjection {A : Matrix I I ℝ} (hAh : A.IsHermitian)
    (μ ν : ℝ) (v : EuclideanSpace ℝ I) :
    hAh.eigenProjection μ (hAh.eigenProjection ν v) =
      if μ = ν then hAh.eigenProjection μ v else 0 := by
  classical
  have horth_ne : ∀ {α β : ℝ}, α ≠ β → hAh.eigenProjection α (hAh.eigenProjection β v) = 0 :=
    fun {α β} hne ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [← real_inner_self_eq_norm_sq, ← hAh.inner_eigenProjection_left]
      exact hAh.inner_eigenProjection_of_ne hne _ v
  split_ifs with h
  · subst h
    by_cases hμ : μ ∈ hAh.spectrumFinset
    · conv_rhs => rw [← hAh.sum_eigenProjection (hAh.eigenProjection μ v)]
      exact (Finset.sum_eq_single μ (fun α _ hαμ ↦ horth_ne hαμ) (absurd hμ)).symm
    · simp [hAh.eigenProjection_eq_zero_of_notMem hμ]
  · exact horth_ne h

private lemma eigenProjection_aeval_eq {A : Matrix I I ℝ} (hAh : A.IsHermitian) (μ : ℝ)
    (P : ℝ[X]) (v : EuclideanSpace ℝ I) :
    hAh.eigenProjection μ (aeval A.toEuclideanLin P v) = P.eval μ • hAh.eigenProjection μ v := by
  classical
  rw [hAh.aeval_toEuclideanLin_eq_sum_eigenProjection P v, eigenProjection_sum]
  by_cases hμ : μ ∈ hAh.spectrumFinset
  · rw [Finset.sum_eq_single μ (fun ν _ hνμ ↦ by simp [eigenProjection_eigenProjection, hνμ.symm])
      (absurd hμ)]
    simp [eigenProjection_eigenProjection]
  · rw [hAh.eigenProjection_eq_zero_of_notMem hμ, smul_zero]
    exact Finset.sum_eq_zero fun ν _ ↦ hAh.eigenProjection_eq_zero_of_notMem hμ _

private lemma activeUnitEigenvector_eq_zero_of_notMem {A : Matrix I I ℝ} (hAh : A.IsHermitian)
    {v₀ : EuclideanSpace ℝ I} {μ : ℝ} (hμ : μ ∉ hAh.activeEigenvalues v₀) :
    hAh.activeUnitEigenvector v₀ μ = 0 := by
  rw [hAh.activeUnitEigenvector_def,
    not_ne_iff.mp (mt (hAh.mem_activeEigenvalues_iff v₀ μ).mpr hμ), smul_zero]

private lemma eigenProjection_eq_inner_activeUnitEigenvector_of_aeval {A : Matrix I I ℝ}
    (hAh : A.IsHermitian) (v₀ : EuclideanSpace ℝ I) (P : ℝ[X]) (μ : ℝ) :
    hAh.eigenProjection μ (aeval A.toEuclideanLin P v₀) =
      ⟪hAh.activeUnitEigenvector v₀ μ, aeval A.toEuclideanLin P v₀⟫_ℝ •
        hAh.activeUnitEigenvector v₀ μ := by
  by_cases hμ : μ ∈ hAh.activeEigenvalues v₀
  · have hnorm_ne : ‖hAh.eigenProjection μ v₀‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((hAh.mem_activeEigenvalues_iff v₀ μ).mp hμ)
    have hproj_v0 : hAh.eigenProjection μ v₀ =
        ‖hAh.eigenProjection μ v₀‖ • hAh.activeUnitEigenvector v₀ μ := by
      rw [hAh.activeUnitEigenvector_def, smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul]
    have hinner : ⟪hAh.activeUnitEigenvector v₀ μ, aeval A.toEuclideanLin P v₀⟫_ℝ =
        P.eval μ * ‖hAh.eigenProjection μ v₀‖ := by
      rw [← isSymmetric_aeval_real hAh P, hAh.aeval_toEuclideanLin_activeUnitEigenvector,
        inner_smul_left, starRingEnd_apply, star_trivial,
        hAh.inner_activeUnitEigenvector_eq_norm_eigenProjection]
    rw [eigenProjection_aeval_eq, hproj_v0, smul_smul, hinner]
  · rw [eigenProjection_aeval_eq,
      not_ne_iff.mp (mt (hAh.mem_activeEigenvalues_iff v₀ μ).mpr hμ), smul_zero,
      activeUnitEigenvector_eq_zero_of_notMem hAh hμ, inner_zero_left, zero_smul]

/-- For every step `k` and scalar `μ`, the `μ`-eigenprojection of `v_k` equals `⟪u μ, v_k⟫_ℝ • u μ`
where `u := (isHermitian_iff_isSymm.mpr hA).activeUnitEigenvector v₀`. -/
theorem eigenProjection_restartedArnoldiSeq_eq {A : Matrix I I ℝ} (hA : A.IsSymm)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) (μ : ℝ) :
    let hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
    hAh.eigenProjection μ (A.restartedArnoldiSeq 2 v₀ k) =
      ⟪hAh.activeUnitEigenvector v₀ μ, A.restartedArnoldiSeq 2 v₀ k⟫_ℝ •
        hAh.activeUnitEigenvector v₀ μ := by
  obtain ⟨P, hP⟩ := exists_aeval_restartedArnoldiSeq A v₀ k; dsimp only; rw [hP]
  exact eigenProjection_eq_inner_activeUnitEigenvector_of_aeval
    (isHermitian_iff_isSymm.mpr hA) v₀ P μ

private lemma inner_activeUnitEigenvector_ne_zero_iff_of_eigenProjection {A : Matrix I I ℝ}
    (hAh : A.IsHermitian) {v₀ w : EuclideanSpace ℝ I}
    (hw : ∀ μ : ℝ, hAh.eigenProjection μ w =
      ⟪hAh.activeUnitEigenvector v₀ μ, w⟫_ℝ • hAh.activeUnitEigenvector v₀ μ) (μ : ℝ) :
    ⟪hAh.activeUnitEigenvector v₀ μ, w⟫_ℝ ≠ 0 ↔ μ ∈ hAh.activeEigenvalues w := by
  rw [hAh.mem_activeEigenvalues_iff, hw]
  by_cases hμ : μ ∈ hAh.activeEigenvalues v₀
  · have hu_ne : hAh.activeUnitEigenvector v₀ μ ≠ 0 := fun h0 ↦
      zero_ne_one ((norm_zero (E := EuclideanSpace ℝ I)).symm.trans
        (h0 ▸ hAh.norm_activeUnitEigenvector_eq_one hμ))
    exact ⟨fun hc ↦ smul_ne_zero hc hu_ne, fun hne hc ↦ hne (by simp [hc])⟩
  · simp [activeUnitEigenvector_eq_zero_of_notMem hAh hμ]

private lemma activeEigenvalues_subset_init_of_eigenProjection {A : Matrix I I ℝ}
    (hAh : A.IsHermitian) {v₀ w : EuclideanSpace ℝ I}
    (hw : ∀ μ : ℝ, hAh.eigenProjection μ w =
      ⟪hAh.activeUnitEigenvector v₀ μ, w⟫_ℝ • hAh.activeUnitEigenvector v₀ μ) :
    hAh.activeEigenvalues w ⊆ hAh.activeEigenvalues v₀ := fun μ hμ ↦ by
  by_contra hnot
  have hc := (inner_activeUnitEigenvector_ne_zero_iff_of_eigenProjection hAh hw μ).mpr hμ
  rw [activeUnitEigenvector_eq_zero_of_notMem hAh hnot, inner_zero_left] at hc; exact hc rfl

private lemma eq_sum_of_eigenProjection {A : Matrix I I ℝ} (hAh : A.IsHermitian)
    {v₀ w : EuclideanSpace ℝ I}
    (hw : ∀ μ : ℝ, hAh.eigenProjection μ w =
      ⟪hAh.activeUnitEigenvector v₀ μ, w⟫_ℝ • hAh.activeUnitEigenvector v₀ μ)
    {T : Finset ℝ} (hT : hAh.activeEigenvalues w ⊆ T) :
    w = ∑ μ ∈ T, ⟪hAh.activeUnitEigenvector v₀ μ, w⟫_ℝ • hAh.activeUnitEigenvector v₀ μ := by
  classical
  conv_lhs =>
    rw [← hAh.sum_eigenProjection w, ← Finset.sum_subset
      (hAh.activeEigenvalues_subset_spectrumFinset w) fun μ _ hnot ↦
        not_ne_iff.mp (mt (hAh.mem_activeEigenvalues_iff w μ).mpr hnot),
      Finset.sum_congr rfl fun μ _ ↦ hw μ]
  exact Finset.sum_subset hT fun μ _ hnot ↦ by
    rw [not_ne_iff.mp (mt
      (inner_activeUnitEigenvector_ne_zero_iff_of_eigenProjection hAh hw μ).mp hnot), zero_smul]

private lemma krylovPolyInner_eq_sum_of_eigenProjection {A : Matrix I I ℝ} (hAh : A.IsHermitian)
    {v₀ w : EuclideanSpace ℝ I}
    (hw : ∀ μ : ℝ, hAh.eigenProjection μ w =
      ⟪hAh.activeUnitEigenvector v₀ μ, w⟫_ℝ • hAh.activeUnitEigenvector v₀ μ)
    {T : Finset ℝ} (hT : hAh.activeEigenvalues w ⊆ T) (f g : ℝ[X]) :
    A.krylovPolyInner w f g =
      ∑ μ ∈ T, f.eval μ * g.eval μ * ⟪hAh.activeUnitEigenvector v₀ μ, w⟫_ℝ ^ 2 := by
  classical
  have hsub := activeEigenvalues_subset_init_of_eigenProjection hAh hw
  rw [krylovPolyInner_def, hAh.inner_aeval_toEuclideanLin_eq_sum]
  trans ∑ μ ∈ hAh.activeEigenvalues w, f.eval μ * g.eval μ * ‖hAh.eigenProjection μ w‖ ^ 2
  · exact (Finset.sum_subset (hAh.activeEigenvalues_subset_spectrumFinset w) fun μ _ hnot ↦ by
      simp [not_ne_iff.mp (mt (hAh.mem_activeEigenvalues_iff w μ).mpr hnot)]).symm
  trans ∑ μ ∈ hAh.activeEigenvalues w,
      f.eval μ * g.eval μ * ⟪hAh.activeUnitEigenvector v₀ μ, w⟫_ℝ ^ 2
  · exact Finset.sum_congr rfl fun μ hμ ↦ by
      rw [hw μ, norm_smul, Real.norm_eq_abs, hAh.norm_activeUnitEigenvector_eq_one (hsub hμ),
        mul_one, sq_abs]
  · exact Finset.sum_subset hT fun μ _ hnot ↦ by
      simp [not_ne_iff.mp (mt
        (inner_activeUnitEigenvector_ne_zero_iff_of_eigenProjection hAh hw μ).mp hnot)]

private lemma sum_sq_inner_eq_norm_sq_of_eigenProjection {A : Matrix I I ℝ} (hAh : A.IsHermitian)
    {v₀ w : EuclideanSpace ℝ I}
    (hw : ∀ μ : ℝ, hAh.eigenProjection μ w =
      ⟪hAh.activeUnitEigenvector v₀ μ, w⟫_ℝ • hAh.activeUnitEigenvector v₀ μ)
    {T : Finset ℝ} (hT : hAh.activeEigenvalues w ⊆ T) :
    ∑ μ ∈ T, ⟪hAh.activeUnitEigenvector v₀ μ, w⟫_ℝ ^ 2 = ‖w‖ ^ 2 := by
  have h1 := krylovPolyInner_eq_sum_of_eigenProjection hAh hw hT 1 1
  simp only [Polynomial.eval_one, one_mul, krylovPolyInner_self_eq_norm_sq, map_one,
    one_apply_eq_self] at h1
  exact h1.symm

/-- For every step `k` and scalar `μ`, `⟪u μ, v_k⟫_ℝ ≠ 0` iff `μ` is active in `v_k`. -/
theorem inner_activeUnitEigenvector_restartedArnoldiSeq_ne_zero_iff {A : Matrix I I ℝ}
    (hA : A.IsSymm) (v₀ : EuclideanSpace ℝ I) (k : ℕ) (μ : ℝ) :
    let hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
    ⟪hAh.activeUnitEigenvector v₀ μ, A.restartedArnoldiSeq 2 v₀ k⟫_ℝ ≠ 0 ↔
      μ ∈ hAh.activeEigenvalues (A.restartedArnoldiSeq 2 v₀ k) :=
  inner_activeUnitEigenvector_ne_zero_iff_of_eigenProjection (isHermitian_iff_isSymm.mpr hA)
    (eigenProjection_restartedArnoldiSeq_eq hA v₀ k) μ

/-- Spectral expansion `\eqref{eq:spectral-coordinates}` of `v_k` over the active eigenvalues of
`v₀`. -/
theorem restartedArnoldiSeq_eq_sum_activeEigenvalues_init {A : Matrix I I ℝ} (hA : A.IsSymm)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    let hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
    A.restartedArnoldiSeq 2 v₀ k =
      ∑ μ ∈ hAh.activeEigenvalues v₀,
        ⟪hAh.activeUnitEigenvector v₀ μ, A.restartedArnoldiSeq 2 v₀ k⟫_ℝ •
          hAh.activeUnitEigenvector v₀ μ :=
  eq_sum_of_eigenProjection (isHermitian_iff_isSymm.mpr hA)
    (eigenProjection_restartedArnoldiSeq_eq hA v₀ k)
    (activeEigenvalues_subset_init_of_eigenProjection (isHermitian_iff_isSymm.mpr hA)
      (eigenProjection_restartedArnoldiSeq_eq hA v₀ k))

/-- Every iterate `v_k` lies in the subspace spanned by the initial active unit eigenvectors. -/
theorem restartedArnoldiSeq_mem_span_activeUnitEigenvector {A : Matrix I I ℝ} (hA : A.IsSymm)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    let hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
    A.restartedArnoldiSeq 2 v₀ k ∈
      Submodule.span ℝ (hAh.activeUnitEigenvector v₀ '' (hAh.activeEigenvalues v₀ : Set ℝ)) := by
  dsimp only; rw [restartedArnoldiSeq_eq_sum_activeEigenvalues_init hA v₀ k]
  exact Submodule.sum_mem _ fun μ hμ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, hμ, rfl⟩)

/-- Spectral expansion of `A.krylovPolyInner (v_k) f g` over any `T` containing the active
eigenvalues of `v_k`. -/
theorem krylovPolyInner_restartedArnoldiSeq_eq_sum {A : Matrix I I ℝ} (hA : A.IsSymm)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) {T : Finset ℝ}
    (hT : (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ k) ⊆ T)
    (f g : ℝ[X]) :
    let u := (isHermitian_iff_isSymm.mpr hA).activeUnitEigenvector v₀
    A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) f g =
      ∑ μ ∈ T, f.eval μ * g.eval μ * ⟪u μ, A.restartedArnoldiSeq 2 v₀ k⟫_ℝ ^ 2 :=
  krylovPolyInner_eq_sum_of_eigenProjection (isHermitian_iff_isSymm.mpr hA)
    (eigenProjection_restartedArnoldiSeq_eq hA v₀ k) hT f g

/-- Tail spectral coordinate representation `\eqref{eq:spectral-coordinates}` over `S_tail` for
`k ≥ K_stab`. -/
theorem restartedArnoldiSeq_tail_expansion {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    {K_stab : ℕ} {S_tail : Finset ℝ}
    (hS_tail : ∀ m ≥ K_stab,
      (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ m) = S_tail)
    {k : ℕ} (hk : K_stab ≤ k) :
    let hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
    let u := hAh.activeUnitEigenvector v₀
    let v := A.restartedArnoldiSeq 2 v₀
    S_tail ⊆ hAh.activeEigenvalues v₀ ∧ v k = ∑ μ ∈ S_tail, ⟪u μ, v k⟫_ℝ • u μ ∧
    (∑ μ ∈ S_tail, ⟪u μ, v k⟫_ℝ ^ 2 = 1) ∧ (∀ μ ∈ S_tail, ⟪u μ, v k⟫_ℝ ≠ 0) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hw := eigenProjection_restartedArnoldiSeq_eq hA v₀ k
  have hact_k : hAh.activeEigenvalues (A.restartedArnoldiSeq 2 v₀ k) = S_tail := hS_tail k hk
  have hnorm_sq := sum_sq_inner_eq_norm_sq_of_eigenProjection hAh hw hact_k.le
  rw [hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade k, one_pow] at hnorm_sq
  refine ⟨hact_k ▸ activeEigenvalues_subset_init_of_eigenProjection hAh hw,
    eq_sum_of_eigenProjection hAh hw hact_k.le, hnorm_sq, fun μ hμ ↦ ?_⟩
  exact (inner_activeUnitEigenvector_restartedArnoldiSeq_ne_zero_iff hA v₀ k μ).mpr (hact_k ▸ hμ)

/-- Single-step spectral coordinate recurrence
$\nu_{k+1, \mu} = \frac{p_k(\mu)}{\sqrt{H_k}} \nu_{k, \mu}$ in the fixed basis `u`. -/
theorem inner_activeUnitEigenvector_restartedArnoldiSeq_succ {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀) (k : ℕ) (μ : ℝ) :
    let u := (isHermitian_iff_isSymm.mpr hA).activeUnitEigenvector v₀
    ⟪u μ, A.restartedArnoldiSeq 2 v₀ (k + 1)⟫_ℝ =
      (A.restartedArnoldiPoly 2 v₀ k).eval μ /
        Real.sqrt (A.restartedArnoldiResidualSq 2 v₀ k) *
        ⟪u μ, A.restartedArnoldiSeq 2 v₀ k⟫_ℝ := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hsqrt_ne : Real.sqrt (A.restartedArnoldiResidualSq 2 v₀ k) ≠ 0 :=
    (Real.sqrt_pos.mpr (hAh.restartedArnoldiResidualSq_pos (by omega) hv₀_grade k)).ne'
  dsimp only
  rw [mul_comm (_ / _), ← mul_div_assoc, eq_div_iff hsqrt_ne,
    A.restartedArnoldiSeq_succ_eq_smul 2 v₀ k, inner_smul_right,
    ← isSymmetric_aeval_real hAh (A.restartedArnoldiPoly 2 v₀ k),
    hAh.aeval_toEuclideanLin_activeUnitEigenvector, inner_smul_left,
    starRingEnd_apply, star_trivial, mul_right_comm, inv_mul_cancel₀ hsqrt_ne, one_mul, mul_comm]

/-- Two-step spectral coordinate recurrence
$\nu_{k+2, \mu} = \frac{q_k(\mu)}{\sqrt{H_k H_{k+1}}} \nu_{k, \mu}$ where $q_k = p_{k+1} p_k$. -/
theorem inner_activeUnitEigenvector_restartedArnoldiSeq_add_two {A : Matrix I I ℝ}
    (hA : A.IsSymm) {v₀ : EuclideanSpace ℝ I} (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    (k : ℕ) (μ : ℝ) :
    let u := (isHermitian_iff_isSymm.mpr hA).activeUnitEigenvector v₀
    ⟪u μ, A.restartedArnoldiSeq 2 v₀ (k + 2)⟫_ℝ =
      (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k).eval μ /
        Real.sqrt (A.restartedArnoldiResidualSq 2 v₀ k *
          A.restartedArnoldiResidualSq 2 v₀ (k + 1)) *
        ⟪u μ, A.restartedArnoldiSeq 2 v₀ k⟫_ℝ := by
  have hHk_pos :=
    (isHermitian_iff_isSymm.mpr hA).restartedArnoldiResidualSq_pos (by omega) hv₀_grade k
  dsimp only
  rw [show k + 2 = (k + 1) + 1 by ring,
    inner_activeUnitEigenvector_restartedArnoldiSeq_succ hA hv₀_grade (k + 1) μ,
    inner_activeUnitEigenvector_restartedArnoldiSeq_succ hA hv₀_grade k μ,
    Polynomial.eval_mul, Real.sqrt_mul hHk_pos.le]
  ring

private lemma eigenProjection_clusterPt_eq {A : Matrix I I ℝ} (hA : A.IsSymm)
    (v₀ : EuclideanSpace ℝ I) (r : ℕ) {vStar : EuclideanSpace ℝ I}
    (hvStar : MapClusterPt vStar atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j + r)))
    (μ : ℝ) :
    let hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
    hAh.eigenProjection μ vStar =
      ⟪hAh.activeUnitEigenvector v₀ μ, vStar⟫_ℝ • hAh.activeUnitEigenvector v₀ μ := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  let u := hAh.activeUnitEigenvector v₀
  exact (isClosed_eq (hAh.continuous_eigenProjection μ)
    ((innerSL ℝ (u μ)).smulRight (u μ)).continuous).mem_of_mapClusterPt hvStar
    (Eventually.of_forall fun j ↦ eigenProjection_restartedArnoldiSeq_eq hA v₀ (2 * j + r) μ)

/-- Spectral expansion, unit squared-coordinate sum, and polynomial inner-product formula for any
parity cluster point `vStar` over any finite set `T` containing its active eigenvalues. -/
theorem clusterPt_restartedArnoldiSeq_subset_expansion {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    (r : ℕ) {vStar : EuclideanSpace ℝ I}
    (hvStar : MapClusterPt vStar atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j + r)))
    {T : Finset ℝ} (hT : (isHermitian_iff_isSymm.mpr hA).activeEigenvalues vStar ⊆ T) :
    let u := (isHermitian_iff_isSymm.mpr hA).activeUnitEigenvector v₀
    vStar = ∑ μ ∈ T, ⟪u μ, vStar⟫_ℝ • u μ ∧ (∑ μ ∈ T, ⟪u μ, vStar⟫_ℝ ^ 2 = 1) ∧
    (∀ f g : ℝ[X], A.krylovPolyInner vStar f g =
      ∑ μ ∈ T, f.eval μ * g.eval μ * ⟪u μ, vStar⟫_ℝ ^ 2) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  obtain ⟨H, -, hH, -⟩ :=
    hAh.exists_tendsto_restartedArnoldiResidualSq (by omega) hv₀_norm hv₀_grade
  have hvStar_norm :=
    (hAh.restartedArnoldi_clusterPt_spec (by omega) hv₀_norm hv₀_grade r hvStar hH).1
  have hw := eigenProjection_clusterPt_eq hA v₀ r hvStar
  have hnorm_sq := sum_sq_inner_eq_norm_sq_of_eigenProjection hAh hw hT
  rw [hvStar_norm, one_pow] at hnorm_sq
  exact ⟨eq_sum_of_eigenProjection hAh hw hT, hnorm_sq,
    krylovPolyInner_eq_sum_of_eigenProjection hAh hw hT⟩

/-- Cluster-point spectral coordinate representation over `S_tail`. -/
theorem clusterPt_restartedArnoldiSeq_tail_expansion {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    {K_stab : ℕ} {S_tail : Finset ℝ}
    (hS_tail : ∀ m ≥ K_stab,
      (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ m) = S_tail)
    (r : ℕ) {vStar : EuclideanSpace ℝ I}
    (hvStar : MapClusterPt vStar atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j + r))) :
    let hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
    let u := hAh.activeUnitEigenvector v₀
    hAh.activeEigenvalues vStar ⊆ S_tail ∧ vStar = ∑ μ ∈ S_tail, ⟪u μ, vStar⟫_ℝ • u μ ∧
    (∑ μ ∈ S_tail, ⟪u μ, vStar⟫_ℝ ^ 2 = 1) ∧
    (∀ μ : ℝ, ⟪u μ, vStar⟫_ℝ ≠ 0 ↔ μ ∈ hAh.activeEigenvalues vStar) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hsub : hAh.activeEigenvalues vStar ⊆ S_tail :=
    hAh.activeEigenvalues_mapClusterPt_subset hvStar
      (eventually_atTop.mpr ⟨K_stab, fun j hj ↦ by rw [hS_tail (2 * j + r) (by omega)]⟩)
  obtain ⟨hv_sum, hv_sq, -⟩ :=
    clusterPt_restartedArnoldiSeq_subset_expansion hA hv₀_norm hv₀_grade r hvStar hsub
  exact ⟨hsub, hv_sum, hv_sq,
    inner_activeUnitEigenvector_ne_zero_iff_of_eigenProjection hAh
      (eigenProjection_clusterPt_eq hA v₀ r hvStar)⟩

end SpectralCoordinates

/-! ### 3. Common Limit Active Eigenvalue Set $S$ and Cardinality Bounds $3 \le |S| \le 4$ -/

section LimitActiveEigenvalues
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The subset $S = \{\mu \in S_{\mathrm{tail}} : Q_*(\mu) = H\}$ of stabilized active eigenvalues
at which the limiting double-step polynomial $Q_*$ equals the limiting squared residual $H$. -/
noncomputable def limitActiveEigenvalues (S_tail : Finset ℝ) (QStar : ℝ[X]) (H : ℝ) : Finset ℝ :=
  @Finset.filter ℝ (fun μ ↦ QStar.eval μ = H) (Classical.decPred _) S_tail

/-- Definitional expansion of `Papers.«arxiv-2610.16492».limitActiveEigenvalues`. -/
theorem limitActiveEigenvalues_def (S_tail : Finset ℝ) (QStar : ℝ[X]) (H : ℝ) :
    limitActiveEigenvalues S_tail QStar H =
      @Finset.filter ℝ (fun μ ↦ QStar.eval μ = H) (Classical.decPred _) S_tail := by rfl

/-- Membership characterization for `Papers.«arxiv-2610.16492».limitActiveEigenvalues`. -/
@[simp, grind =] theorem mem_limitActiveEigenvalues_iff {S_tail : Finset ℝ} {QStar : ℝ[X]}
    {H μ : ℝ} : μ ∈ limitActiveEigenvalues S_tail QStar H ↔ μ ∈ S_tail ∧ QStar.eval μ = H := by
  rw [limitActiveEigenvalues_def,
    @Finset.mem_filter ℝ (fun μ ↦ QStar.eval μ = H) (Classical.decPred _)]
/-- `limitActiveEigenvalues S_tail QStar H` is a subset of `S_tail`. -/
theorem limitActiveEigenvalues_subset (S_tail : Finset ℝ) (QStar : ℝ[X]) (H : ℝ) :
    limitActiveEigenvalues S_tail QStar H ⊆ S_tail := fun _ h ↦
  (mem_limitActiveEigenvalues_iff.mp h).1

private lemma monic_natDegree_two_of_tendsto_coeff {p : ℕ → ℝ[X]} {pL : ℝ[X]}
    (hp_monic : ∀ k, (p k).Monic) (hp_deg : ∀ k, (p k).natDegree = 2)
    (hpL_deg : pL ∈ Polynomial.degreeLE ℝ 3)
    (hcoeff : ∀ j, Tendsto (fun k ↦ (p k).coeff j) atTop (𝓝 (pL.coeff j))) :
    pL.Monic ∧ pL.natDegree = 2 := by
  have hc2 : pL.coeff 2 = 1 := tendsto_nhds_unique
    ((show (fun k ↦ (p k).coeff 2) = fun _ ↦ 1 from funext fun k ↦ by
      have hm := (hp_monic k).leadingCoeff; rwa [Polynomial.leadingCoeff, hp_deg k] at hm) ▸
      hcoeff 2) tendsto_const_nhds
  have hc3 : pL.coeff 3 = 0 := tendsto_nhds_unique
    ((show (fun k ↦ (p k).coeff 3) = fun _ ↦ 0 from funext fun k ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hp_deg k]; omega)) ▸ hcoeff 3)
    tendsto_const_nhds
  have hdeg : pL.natDegree = 2 := le_antisymm (Polynomial.natDegree_le_of_degree_le <|
    Polynomial.degree_le_iff_coeff_zero _ _ |>.mpr fun m hm ↦ by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt (by exact_mod_cast hm)) with rfl | hm3
      · exact hc3
      · exact Polynomial.coeff_eq_zero_of_degree_lt
          ((Polynomial.mem_degreeLE.mp hpL_deg).trans_lt (WithBot.coe_lt_coe.mpr hm3)))
    (Polynomial.le_natDegree_of_ne_zero (hc2 ▸ one_ne_zero))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hc2], hdeg⟩

private lemma aeval_limit_sub_eq_zero_of_clusterPt {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    {H : ℝ} (hH : Tendsto (A.restartedArnoldiResidualSq 2 v₀) atTop (𝓝 H))
    {pStar qStar : ℝ[X]} (hpStar_deg : pStar ∈ Polynomial.degreeLE ℝ 3)
    (hqStar_deg : qStar ∈ Polynomial.degreeLE ℝ 3)
    (hpStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k) - pStar))
      atTop (𝓝 0))
    (hqStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + 1) - qStar))
      atTop (𝓝 0)) (r : ℕ) {vStar : EuclideanSpace ℝ I}
    (hvStar : MapClusterPt vStar atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j + r))) :
    aeval A.toEuclideanLin (pStar * qStar - Polynomial.C H) vStar = 0 := by
  have hboth := restartedArnoldi_two_clusterPt_poly_eq hA hv₀_norm hv₀_grade hH
    hpStar_deg hqStar_deg hpStar hqStar
  rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hfn : (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j + (m + m))) =
        (fun k : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * k)) ∘ fun j : ℕ ↦ j + m :=
      funext fun j ↦ by dsimp only [Function.comp_apply]; congr 1; ring
    exact (hboth.1 vStar ((hfn ▸ hvStar).of_comp (tendsto_add_atTop_nat m))).2.2.2
  · have hfn : (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j + (2 * m + 1))) =
        (fun k : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * k + 1)) ∘ fun j : ℕ ↦ j + m :=
      funext fun j ↦ by dsimp only [Function.comp_apply]; congr 1; ring
    exact (hboth.2 vStar ((hfn ▸ hvStar).of_comp (tendsto_add_atTop_nat m))).2.2.2

private lemma card_limitActiveEigenvalues_le_four (S_tail : Finset ℝ) {QStar : ℝ[X]}
    (hQ_monic : QStar.Monic) (hQ_deg : QStar.natDegree = 4) (H : ℝ) :
    (limitActiveEigenvalues S_tail QStar H).card ≤ 4 := by
  classical
  let R : ℝ[X] := QStar - Polynomial.C H
  have hC_lt : (Polynomial.C H).degree < QStar.degree := by
    rw [Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_deg]
    exact Polynomial.degree_C_le.trans_lt (by norm_num)
  have hR_monic : R.Monic := (Polynomial.leadingCoeff_sub_of_degree_lt hC_lt).trans hQ_monic
  have hR_deg : R.natDegree = 4 :=
    (Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_sub_eq_left_of_degree_lt hC_lt)).trans
      hQ_deg
  have hroots : limitActiveEigenvalues S_tail QStar H ⊆ R.roots.toFinset := fun μ hμ ↦
    Multiset.mem_toFinset.mpr <| (Polynomial.mem_roots hR_monic.ne_zero).mpr <| by
      simp [R, (mem_limitActiveEigenvalues_iff.mp hμ).2]
  exact (Finset.card_le_card hroots).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans_eq hR_deg))

/-- Section 3 unlabelled Lemma: for $S := \{\mu \in S_{\mathrm{tail}} : (p_* q_*)(\mu) = H\}$,
the active eigenvalues of every cluster point of `j ↦ v (2 * j + r)` are contained in `S`, and
`3 ≤ S.card ∧ S.card ≤ 4`. -/
theorem activeEigenvalues_clusterPt_subset_limitActive {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    {K_stab : ℕ} {S_tail : Finset ℝ}
    (hS_tail : ∀ k ≥ K_stab,
      (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ k) = S_tail)
    {H : ℝ} (hH : Tendsto (A.restartedArnoldiResidualSq 2 v₀) atTop (𝓝 H))
    {pStar qStar : ℝ[X]} (hpStar_deg : pStar ∈ Polynomial.degreeLE ℝ 3)
    (hqStar_deg : qStar ∈ Polynomial.degreeLE ℝ 3)
    (hpStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k) - pStar))
      atTop (𝓝 0))
    (hqStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + 1) - qStar))
      atTop (𝓝 0)) :
    let hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
    let S := limitActiveEigenvalues S_tail (pStar * qStar) H
    (∀ (r : ℕ) (vStar : EuclideanSpace ℝ I),
      MapClusterPt vStar atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j + r)) →
      hAh.activeEigenvalues vStar ⊆ S) ∧ (3 ≤ S.card ∧ S.card ≤ 4) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  let S := limitActiveEigenvalues S_tail (pStar * qStar) H
  have hsub_all : ∀ (r : ℕ) (vStar : EuclideanSpace ℝ I),
      MapClusterPt vStar atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j + r)) →
      hAh.activeEigenvalues vStar ⊆ S := fun r vStar hvStar μ hμ ↦ by
    have hμ_tail :=
      (clusterPt_restartedArnoldiSeq_tail_expansion hA hv₀_norm hv₀_grade hS_tail r hvStar).1 hμ
    have hae0 := aeval_limit_sub_eq_zero_of_clusterPt hA hv₀_norm hv₀_grade hH
      hpStar_deg hqStar_deg hpStar hqStar r hvStar
    have hsum : ∑ ν ∈ hAh.spectrumFinset,
        (pStar * qStar - Polynomial.C H).eval ν ^ 2 * ‖hAh.eigenProjection ν vStar‖ ^ 2 = 0 := by
      rw [← hAh.norm_sq_aeval_toEuclideanLin_eq_sum _ vStar, hae0, norm_zero, zero_pow two_ne_zero]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsum μ
      (hAh.activeEigenvalues_subset_spectrumFinset vStar hμ)
    have hproj_ne : ‖hAh.eigenProjection μ vStar‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr ((hAh.mem_activeEigenvalues_iff vStar μ).mp hμ))
    have heval0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_right hproj_ne)
    rw [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at heval0
    exact mem_limitActiveEigenvalues_iff.mpr ⟨hμ_tail, heval0⟩
  have hcard_ge : 3 ≤ S.card := by
    obtain ⟨vStar, hvStar⟩ := Filter.nonempty_setOf_mapClusterPt_atTop
      (isCompact_sphere (0 : EuclideanSpace ℝ I) 1) (Eventually.of_forall fun j ↦ by
        rw [Metric.mem_sphere, dist_zero_right]
        exact hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade (2 * j + 0))
    have hgrade :=
      (hAh.restartedArnoldi_clusterPt_spec (by omega) hv₀_norm hv₀_grade 0 hvStar hH).2.1
    rw [hAh.krylovBreakdownIdx_eq_card_activeEigenvalues] at hgrade
    exact hgrade.trans (Finset.card_le_card (hsub_all 0 vStar hvStar))
  obtain ⟨hp_m, hp_d⟩ := monic_natDegree_two_of_tendsto_coeff
    (fun k ↦ by rw [restartedArnoldiPoly_def]; exact A.arnoldiPoly_monic 2 _)
    (fun k ↦ by rw [restartedArnoldiPoly_def]; exact A.arnoldiPoly_natDegree 2 _)
    hpStar_deg (tendsto_restartedArnoldiPoly_even_coeff A v₀ hpStar_deg hpStar)
  obtain ⟨hq_m, hq_d⟩ := monic_natDegree_two_of_tendsto_coeff
    (fun k ↦ by rw [restartedArnoldiPoly_def]; exact A.arnoldiPoly_monic 2 _)
    (fun k ↦ by rw [restartedArnoldiPoly_def]; exact A.arnoldiPoly_natDegree 2 _)
    hqStar_deg (tendsto_restartedArnoldiPoly_odd_coeff A v₀ hqStar_deg hqStar)
  refine ⟨hsub_all, hcard_ge, card_limitActiveEigenvalues_le_four S_tail (hp_m.mul hq_m) ?_ H⟩
  rw [hp_m.natDegree_mul' hq_m.ne_zero, hp_d, hq_d]

/-- Every exterior coordinate `⟪u μ, v_k⟫_ℝ` for `μ` outside
`limitActiveEigenvalues S_tail (pStar * qStar) H` converges to `0` as `k → ∞`. -/
theorem tendsto_inner_activeUnitEigenvector_zero_of_notMem {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    {K_stab : ℕ} {S_tail : Finset ℝ}
    (hS_tail : ∀ k ≥ K_stab,
      (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ k) = S_tail)
    {H : ℝ} (hH : Tendsto (A.restartedArnoldiResidualSq 2 v₀) atTop (𝓝 H))
    {pStar qStar : ℝ[X]} (hpStar_deg : pStar ∈ Polynomial.degreeLE ℝ 3)
    (hqStar_deg : qStar ∈ Polynomial.degreeLE ℝ 3)
    (hpStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k) - pStar))
      atTop (𝓝 0))
    (hqStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + 1) - qStar))
      atTop (𝓝 0))
    {μ : ℝ} (hμ : μ ∉ limitActiveEigenvalues S_tail (pStar * qStar) H) :
    let u := (isHermitian_iff_isSymm.mpr hA).activeUnitEigenvector v₀
    Tendsto (fun k : ℕ ↦ ⟪u μ, A.restartedArnoldiSeq 2 v₀ k⟫_ℝ) atTop (𝓝 0) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hsub := (activeEigenvalues_clusterPt_subset_limitActive hA hv₀_norm hv₀_grade
    hS_tail hH hpStar_deg hqStar_deg hpStar hqStar).1
  let u := hAh.activeUnitEigenvector v₀
  have hpar : ∀ r : ℕ, Tendsto
      (fun j : ℕ ↦ ⟪u μ, A.restartedArnoldiSeq 2 v₀ (2 * j + r)⟫_ℝ) atTop (𝓝 0) := fun r ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    let seq : ℕ → EuclideanSpace ℝ I := fun j ↦ A.restartedArnoldiSeq 2 v₀ (2 * j + r)
    have hmaps : ∀ᶠ j in atTop, seq j ∈ Metric.sphere (0 : EuclideanSpace ℝ I) 1 :=
      Eventually.of_forall fun j ↦ by
        rw [Metric.mem_sphere, dist_zero_right]
        exact hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade _
    have hU : IsOpen {w : EuclideanSpace ℝ I | dist ⟪u μ, w⟫_ℝ 0 < ε} :=
      isOpen_lt (((innerSL ℝ (u μ)).continuous).dist continuous_const) continuous_const
    refine eventually_atTop.mp <|
      ((isCompact_sphere (0 : EuclideanSpace ℝ I) 1).tendsto_nhdsSet_of_mapClusterPt
        (s' := {w | MapClusterPt w atTop seq}) hmaps fun _ _ hx ↦ hx).eventually
        (hU.mem_nhdsSet.mpr fun vStar hvStar ↦ ?_)
    have hnot_act : μ ∉ hAh.activeEigenvalues vStar := fun ha ↦ hμ (hsub r vStar hvStar ha)
    have hzero : ⟪u μ, vStar⟫_ℝ = 0 := not_ne_iff.mp fun hne ↦ hnot_act
      ((clusterPt_restartedArnoldiSeq_tail_expansion hA hv₀_norm hv₀_grade
        hS_tail r hvStar).2.2.2 μ |>.mp hne)
    change dist ⟪u μ, vStar⟫_ℝ 0 < ε; rw [hzero, dist_self]; exact hε
  dsimp only; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (hpar 0)) ε hε
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hpar 1)) ε hε
  refine ⟨2 * max N₀ N₁, fun k hk ↦ ?_⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simpa [← two_mul] using hN₀ m (by omega)
  · exact hN₁ m (by omega)

end LimitActiveEigenvalues

/-! ### 4. Finiteness of Grade-Three Cluster Points and Convergence When $|S| = 3$ -/

section GradeThree
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma mapClusterPt_two_mul_add_zero {X : Type*} [TopologicalSpace X] {x : X} {f : ℕ → X}
    (h : MapClusterPt x atTop (fun j : ℕ ↦ f (2 * j))) :
    MapClusterPt x atTop (fun j : ℕ ↦ f (2 * j + 0)) := h
private lemma sum_equiv_fin_of_card_eq {M : Type*} [AddCommMonoid M] {n : ℕ} {T : Finset ℝ}
    (e : Fin n ≃ ↥T) (f : ℝ → M) : (∑ i : Fin n, f (e i : ℝ)) = ∑ μ ∈ T, f μ := by
  rw [e.sum_comp (fun x : ↥T ↦ f (x : ℝ)), Finset.univ_eq_attach, Finset.sum_attach T f]
private lemma mem_degreeLE_three_of_monic_two {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = 2) :
    p ∈ Polynomial.degreeLE ℝ 3 := by
  rw [Polynomial.mem_degreeLE, Polynomial.degree_eq_natDegree hp.ne_zero, hdeg]; norm_num

private lemma finite_grade_three_fiber {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    {pStar qStar : ℝ[X]} (hq_monic : qStar.Monic) (hq_deg : qStar.natDegree = 2)
    {H : ℝ} (hH_ne : H ≠ 0)
    (hpoly : ∀ z : EuclideanSpace ℝ I,
      MapClusterPt z atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j)) →
      A.arnoldiPoly 2 z = pStar)
    {T : Finset ℝ} (hT_card : T.card = 3) (hT_pq : ∀ μ ∈ T, (pStar * qStar).eval μ = H) :
    {z : EuclideanSpace ℝ I |
      MapClusterPt z atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j)) ∧
        (isHermitian_iff_isSymm.mpr hA).activeEigenvalues z = T}.Finite := by
  let hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  let u := hAh.activeUnitEigenvector v₀
  let F : Set (EuclideanSpace ℝ I) := {z |
    MapClusterPt z atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j)) ∧
      hAh.activeEigenvalues z = T}
  change F.Finite
  by_cases hne : F.Nonempty
  · obtain ⟨vRef, hvRef⟩ := hne
    let e : Fin 3 ≃ ↥T := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans hT_card)).symm
    let lam : Fin 3 → ℝ := fun i ↦ (e i : ℝ)
    have hlam_inj : Function.Injective lam := Subtype.val_injective.comp e.injective
    have hpq : ∀ i : Fin 3, pStar.eval (lam i) * qStar.eval (lam i) = H := fun i ↦ by
      simpa [Polynomial.eval_mul] using hT_pq (lam i) (e i).2
    let w : EuclideanSpace ℝ I → Fin 3 → ℝ := fun z i ↦ ⟪u (lam i), z⟫_ℝ ^ 2
    have hsys : ∀ z ∈ F,
        (∑ i : Fin 3, w z i = 1) ∧ (∑ i : Fin 3, w z i * pStar.eval (lam i) = 0) ∧
        (∑ i : Fin 3, w z i * lam i * pStar.eval (lam i) = 0) ∧
        z = ∑ i : Fin 3, ⟪u (lam i), z⟫_ℝ • u (lam i) := fun z ⟨hz_cl, hz_act⟩ ↦ by
      obtain ⟨hz_sum, hz_sq, hz_inner⟩ := clusterPt_restartedArnoldiSeq_subset_expansion
        hA hv₀_norm hv₀_grade 0 (mapClusterPt_two_mul_add_zero hz_cl) hz_act.le
      have hpz : A.arnoldiPoly 2 z = pStar := hpoly z hz_cl
      have horth1 : A.krylovPolyInner z pStar 1 = 0 :=
        hpz ▸ A.arnoldiPoly_orthog_degreeLT 2 z (Polynomial.mem_degreeLT.mpr (by simp))
      have horthX : A.krylovPolyInner z pStar Polynomial.X = 0 :=
        hpz ▸ A.arnoldiPoly_orthog_degreeLT 2 z
          (Polynomial.mem_degreeLT.mpr (by rw [Polynomial.degree_X]; norm_num))
      refine ⟨(sum_equiv_fin_of_card_eq e (fun μ ↦ ⟪u μ, z⟫_ℝ ^ 2)).trans hz_sq, ?_, ?_,
        hz_sum.trans (sum_equiv_fin_of_card_eq e (fun μ ↦ ⟪u μ, z⟫_ℝ • u μ)).symm⟩
      · rw [← (hz_inner pStar 1).symm.trans horth1,
          sum_equiv_fin_of_card_eq e (fun μ ↦ ⟪u μ, z⟫_ℝ ^ 2 * pStar.eval μ)]
        exact Finset.sum_congr rfl fun μ _ ↦ by dsimp only [u, hAh]; rw [Polynomial.eval_one]; ring
      · rw [← (hz_inner pStar Polynomial.X).symm.trans horthX,
          sum_equiv_fin_of_card_eq e (fun μ ↦ ⟪u μ, z⟫_ℝ ^ 2 * μ * pStar.eval μ)]
        exact Finset.sum_congr rfl fun μ _ ↦ by dsimp only [u, hAh]; rw [Polynomial.eval_X]; ring
    obtain ⟨href_1, href_p, href_xp, -⟩ := hsys vRef hvRef
    refine ((finite_setOf_sq_eq (w vRef)).image
      (fun α : Fin 3 → ℝ ↦ ∑ i : Fin 3, α i • u (lam i))).subset fun vStar hvStar ↦ ?_
    obtain ⟨hv_1, hv_p, hv_xp, hv_vec⟩ := hsys vStar hvStar
    have hw_eq := unique_eval_three_system hlam_inj hq_monic hq_deg hH_ne hpq
      hv_1 href_1 hv_p href_p hv_xp href_xp
    exact ⟨fun i ↦ ⟪u (lam i), vStar⟫_ℝ, fun i ↦ congr_fun hw_eq i, hv_vec.symm⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

private lemma finite_of_powersetCard_three_cover {X : Type*} {S : Finset ℝ} {Ω : Set X}
    {fiber : Finset ℝ → Set X}
    (hcov : ∀ x ∈ Ω, ∃ T : Finset ℝ, T ⊆ S ∧ T.card = 3 ∧ x ∈ fiber T)
    (hfin : ∀ T : Finset ℝ, T ⊆ S → T.card = 3 → (fiber T).Finite) : Ω.Finite := by
  have hsub : Ω ⊆ ⋃ T ∈ (S.powersetCard 3 : Set (Finset ℝ)), fiber T := fun x hx ↦ by
    obtain ⟨T, hTS, hTc, hxT⟩ := hcov x hx
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨hTS, hTc⟩)) hxT
  refine (Set.Finite.biUnion (t := fiber) (Finset.finite_toSet (S.powersetCard 3)) ?_).subset hsub
  intro T hT; rw [Finset.mem_coe, Finset.mem_powersetCard] at hT; exact hfin T hT.1 hT.2

/-- The set of even-index cluster points of `A.restartedArnoldiSeq 2 v₀` having Krylov grade `3`
is finite. -/
theorem finite_even_clusterPts_krylovBreakdownIdx_eq_three {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀) :
    {vStar : EuclideanSpace ℝ I |
      MapClusterPt vStar atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j)) ∧
        A.krylovBreakdownIdx vStar = 3}.Finite := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  obtain ⟨H, hH_pos, hH, -⟩ :=
    hAh.exists_tendsto_restartedArnoldiResidualSq (by omega) hv₀_norm hv₀_grade
  obtain ⟨-, -, pStar, qStar, -, -, hp_m, hp_d, hq_m, hq_d, hp_l, hq_l, -, -⟩ :=
    restartedArnoldi_two_poly_bounds_and_limits hA hv₀_norm hv₀_grade hH
  have hp3 := mem_degreeLE_three_of_monic_two hp_m hp_d
  have hq3 := mem_degreeLE_three_of_monic_two hq_m hq_d
  obtain ⟨K_stab, hK_stab⟩ := exists_stabilized_activeEigenvalues hA v₀
  have hS_sub := (activeEigenvalues_clusterPt_subset_limitActive hA hv₀_norm hv₀_grade
    hK_stab hH hp3 hq3 hp_l hq_l).1
  have hpoly_eq := (restartedArnoldi_two_clusterPt_poly_eq hA hv₀_norm hv₀_grade hH
    hp3 hq3 hp_l hq_l).1
  exact finite_of_powersetCard_three_cover
    (S := limitActiveEigenvalues (hAh.activeEigenvalues (A.restartedArnoldiSeq 2 v₀ K_stab))
      (pStar * qStar) H)
    (fiber := fun T ↦ {z |
      MapClusterPt z atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j)) ∧
        hAh.activeEigenvalues z = T})
    (fun vStar ⟨hv_cl, hv_gr⟩ ↦
      ⟨hAh.activeEigenvalues vStar, hS_sub 0 vStar (mapClusterPt_two_mul_add_zero hv_cl),
        (hAh.krylovBreakdownIdx_eq_card_activeEigenvalues vStar).symm.trans hv_gr, hv_cl, rfl⟩)
    (fun T hTS hTc ↦ finite_grade_three_fiber hA hv₀_norm hv₀_grade hq_m hq_d hH_pos.ne'
      (fun z hz ↦ (hpoly_eq z hz).1) hTc
      (fun μ hμ ↦ (mem_limitActiveEigenvalues_iff.mp (hTS hμ)).2))

/-- Section 4 convergence theorem (`\label{sec:S3}`): if the limit active eigenvalue set
`limitActiveEigenvalues S_tail (pStar * qStar) H` has cardinality `3`, then both the even-index
subsequence `(v_{2j})` and the odd-index subsequence `(v_{2j+1})` converge. -/
theorem tendsto_restartedArnoldiSeq_of_limitActive_card_eq_three {A : Matrix I I ℝ}
    (hA : A.IsSymm) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀) {K_stab : ℕ} {S_tail : Finset ℝ}
    (hS_tail : ∀ k ≥ K_stab,
      (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ k) = S_tail)
    {H : ℝ} (hH : Tendsto (A.restartedArnoldiResidualSq 2 v₀) atTop (𝓝 H))
    {pStar qStar : ℝ[X]} (hpStar_deg : pStar ∈ Polynomial.degreeLE ℝ 3)
    (hqStar_deg : qStar ∈ Polynomial.degreeLE ℝ 3)
    (hpStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k) - pStar))
      atTop (𝓝 0))
    (hqStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + 1) - qStar))
      atTop (𝓝 0))
    (hcard : (limitActiveEigenvalues S_tail (pStar * qStar) H).card = 3) :
    (∃ vStar : EuclideanSpace ℝ I,
      Tendsto (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j)) atTop (𝓝 vStar)) ∧
    (∃ wStar : EuclideanSpace ℝ I,
      Tendsto (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j + 1)) atTop (𝓝 wStar)) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hS_sub := (activeEigenvalues_clusterPt_subset_limitActive hA hv₀_norm hv₀_grade
    hS_tail hH hpStar_deg hqStar_deg hpStar hqStar).1
  have hfin : {vStar : EuclideanSpace ℝ I |
      MapClusterPt vStar atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j))}.Finite := by
    refine (finite_even_clusterPts_krylovBreakdownIdx_eq_three hA hv₀_norm hv₀_grade).subset ?_
    intro vStar hvStar
    have hv0 := mapClusterPt_two_mul_add_zero hvStar
    have hge := (hAh.restartedArnoldi_clusterPt_spec (by omega) hv₀_norm hv₀_grade 0 hv0 hH).2.1
    have hle : A.krylovBreakdownIdx vStar ≤ 3 := by
      rw [hAh.krylovBreakdownIdx_eq_card_activeEigenvalues, ← hcard]
      exact Finset.card_le_card (hS_sub 0 vStar hv0)
    exact ⟨hvStar, le_antisymm hle hge⟩
  have hmaps : ∀ᶠ j in atTop,
      A.restartedArnoldiSeq 2 v₀ (2 * j) ∈ Metric.sphere (0 : EuclideanSpace ℝ I) 1 :=
    Eventually.of_forall fun j ↦ by
      rw [Metric.mem_sphere, dist_zero_right]
      exact hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade (2 * j)
  have hstep : Tendsto
      (fun j : ℕ ↦ dist (A.restartedArnoldiSeq 2 v₀ (2 * (j + 1)))
        (A.restartedArnoldiSeq 2 v₀ (2 * j))) atTop (𝓝 0) :=
    ((hAh.tendsto_dist_restartedArnoldiSeq_add_two (by omega) hv₀_norm hv₀_grade).comp
      (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦ (by omega : N ≤ 2 * j)⟩)).congr fun j ↦ by
        dsimp only [Function.comp_apply]; rw [show 2 * (j + 1) = 2 * j + 2 by ring]
  have hex : ∃ vStar ∈ Metric.sphere (0 : EuclideanSpace ℝ I) 1,
      Tendsto (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j)) atTop (𝓝 vStar) :=
    Filter.exists_tendsto_atTop_of_setOf_mapClusterPt_finite
      (isCompact_sphere (0 : EuclideanSpace ℝ I) 1) hmaps hstep hfin
  obtain ⟨vStar, -, hvStar_lim⟩ := hex
  exact ⟨⟨vStar, hvStar_lim⟩, ⟨A.arnoldiMap 2 vStar,
    hAh.tendsto_odd_of_tendsto_even_restartedArnoldiSeq (by omega) hv₀_norm hv₀_grade hvStar_lim⟩⟩

end GradeThree
end Papers.arxiv_2610_16492
end
