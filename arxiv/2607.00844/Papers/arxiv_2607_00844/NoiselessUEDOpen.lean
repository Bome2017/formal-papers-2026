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

public import Papers.arxiv_2607_00844.ConstructionTools

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Noiseless Universal Experiment Design on Open Prior Knowledge (`arXiv:2607.00844v1`)

This module formalizes Section 3 and Subsection 3.1 (`UED.tex:1-232`) and Appendix A–C
(`appendix.tex:40-186`): Willems' sufficiency (`prop:Willems`), open-set informativity equivalence
(`prop:inf_noise-free_int`), controllability necessity (`prop:ctrl_nec`), single-input
characterization (`th:single-input-noiseless`), multi-input counterexample (`ex:PE_not_univ`),
generalized matrix criterion (`th:GM_noiseless`, `eq:th:GM_noiseless-1`, `eq:lower_bound`, and
`u_[0,3]`), and norm-ball PE necessity (`th:PE_nec_ball`).

## Main declarations

- `Papers.«arxiv-2607.00844».consistentSystems_zero_iff`,
  `Papers.«arxiv-2607.00844».isInformativeFor_zero_of_rank_dataMatrix`,
  `Papers.«arxiv-2607.00844».isOpen_controllablePairs`, `Papers.«arxiv-2607.00844».exists_isPE`,
  `Papers.«arxiv-2607.00844».isUniversalInput_of_isPE`,
  `Papers.«arxiv-2607.00844».isInformativeFor_zero_iff_univ_and_rank`,
  `Papers.«arxiv-2607.00844».enablesUniversalDesign_zero_iff_subset_controllablePairs`,
  `Papers.«arxiv-2607.00844».isUniversalInput_iff_isPE_of_card_eq_one`.
- `Papers.«arxiv-2607.00844».sigmaPkExPE`, `Papers.«arxiv-2607.00844».uExPE`,
  `Papers.«arxiv-2607.00844».isUniversalInput_uExPE`,
  `Papers.«arxiv-2607.00844».isUniversalInput_of_rank_MAB_DA_hankelH`,
  `Papers.«arxiv-2607.00844».controllablePairs_of_rank_MAB_DA_hankelH`,
  `Papers.«arxiv-2607.00844».length_ge_of_rank_MAB_DA_hankelH`,
  `Papers.«arxiv-2607.00844».isUniversalInput_uExPE_via_GM`,
  `Papers.«arxiv-2607.00844».isUniversalInput_iff_isPE_of_ball`,
  `Papers.«arxiv-2607.00844».ball_nonvacuity_fin_two`.

## Source correspondence

- `UED.tex:5-52`, `appendix.tex:40-57` (`prop:Willems`, `prop:inf_noise-free_int`,
  `prop:ctrl_nec`, `th:single-input-noiseless`): `isUniversalInput_of_isPE`,
  `isInformativeFor_zero_iff_univ_and_rank`,
  `enablesUniversalDesign_zero_iff_subset_controllablePairs`,
  `isUniversalInput_iff_isPE_of_card_eq_one`.
- `UED.tex:142-230`, `appendix.tex:154-186` (`ex:PE_not_univ`, `th:GM_noiseless`,
  `eq:th:GM_noiseless-1`, `eq:lower_bound`, `th:PE_nec_ball`): `sigmaPkExPE`, `uExPE`,
  `isUniversalInput_uExPE`, `isUniversalInput_of_rank_MAB_DA_hankelH`,
  `length_ge_of_rank_MAB_DA_hankelH`, `isUniversalInput_uExPE_via_GM`,
  `isUniversalInput_iff_isPE_of_ball`.

## Formalization Notes

None (in `th:GM_noiseless`, `Σ_pk ⊆ Σ_cont` is redundant and proved separately as
`controllablePairs_of_rank_MAB_DA_hankelH`; standing nonempty prior-knowledge hypotheses from
`preliminaries.tex:124` are explicit in `th:single-input-noiseless` and `th:PE_nec_ball`).
-/

public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2607_00844

/-! ### 1. Consistency Equations, Open-Set Neighborhoods, and PE Existence -/

section Helpers

/-- Characterization of noiseless data consistency `(A, B) ∈ Σ_D` as the Hankel matrix equation
`H_1(x_{[1,T]}) = [A  B] [H_1(x_{[0,T-1]}); H_1(u_{[0,T-1]})]`. -/
theorem consistentSystems_zero_iff {n m : Type*} [Fintype n] [Fintype m] {T : ℕ}
    {u : Fin T → m → ℝ} {x : Fin (T + 1) → n → ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    (A, B) ∈ consistentSystems 0 T u x ↔
      hankel1 (stateSuffix x) = Matrix.fromCols A B * dataMatrix u x := by
  rw [mem_consistentSystems_iff, mem_restrictedBehavior_iff le_rfl]; constructor
  · rintro ⟨w, hw, hx⟩; ext i t
    have hw0 : w t = 0 := (euclidNorm_eq_zero_iff _).mp (le_antisymm (hw t) (euclidNorm_nonneg _))
    have hxt := congrFun (hx t) i; rw [hw0, add_zero] at hxt
    rw [hankel1_apply, stateSuffix_apply, hxt, Matrix.mul_apply, Fintype.sum_sum_type,
      dataMatrix_def]
    simp [Matrix.mulVec, dotProduct]
  · intro heq; refine ⟨0, fun _ ↦ by simp, fun t ↦ ?_⟩; ext i
    have hit := congrFun (congrFun heq i) t
    rw [hankel1_apply, stateSuffix_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      dataMatrix_def] at hit
    simpa [Matrix.mulVec, dotProduct] using hit

/-- Full row rank `n + m` of `[H_1(x_{[0,T-1]}); H_1(u_{[0,T-1]})]` implies that `Σ_D` is a
subsingleton, hence `D` is `Σ_pk`-informative for identification for any `Σ_pk`. -/
theorem isInformativeFor_zero_of_rank_dataMatrix {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)) {T : ℕ}
    {u : Fin T → m → ℝ} {x : Fin (T + 1) → n → ℝ}
    (hrank : (dataMatrix u x).rank = Fintype.card n + Fintype.card m) :
    (consistentSystems 0 T u x).Subsingleton ∧ IsInformativeFor SigmaPk 0 0 T u x := by
  have hinj : Function.Injective (dataMatrix u x).vecMul := by
    rw [← Matrix.rank_eq_card_iff_vecMul_injective, Fintype.card_sum]; exact hrank
  have hsub : (consistentSystems 0 T u x).Subsingleton := by
    rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂; rw [consistentSystems_zero_iff] at h₁ h₂
    have hdiff : Matrix.fromCols (A₁ - A₂) (B₁ - B₂) * dataMatrix u x = 0 := by
      have hfc : Matrix.fromCols (A₁ - A₂) (B₁ - B₂) =
          Matrix.fromCols A₁ B₁ - Matrix.fromCols A₂ B₂ := by ext i (j | j) <;> simp
      rw [hfc, Matrix.sub_mul, ← h₁, ← h₂, sub_self]
    have hAB (i : n) : (fun c : n ⊕ m ↦ Matrix.fromCols (A₁ - A₂) (B₁ - B₂) i c) = 0 := by
      apply hinj; ext t
      simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using congrFun (congrFun hdiff i) t
    ext i j
    · exact sub_eq_zero.mp (by simpa using congrFun (hAB i) (Sum.inl j))
    · exact sub_eq_zero.mp (by simpa using congrFun (hAB i) (Sum.inr j))
  exact ⟨hsub, (isInformativeFor_zero_iff _ _ _ _ _).mpr (hsub.anti Set.inter_subset_left)⟩

private lemma exists_nonzero_dotProduct_zero_of_lt_top {n : Type*} [Fintype n]
    {S : Submodule ℝ (n → ℝ)} (hS : S < ⊤) : ∃ ξ : n → ℝ, ξ ≠ 0 ∧ ∀ y ∈ S, ξ ⬝ᵥ y = 0 := by
  classical
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top S hS
  let ξ : n → ℝ := fun i ↦ φ (Pi.single i 1)
  have hsum (v : n → ℝ) : v = ∑ i : n, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨ξ, fun hz ↦ hφ0 (LinearMap.ext fun v ↦ ?_), fun y hy ↦ ?_⟩
  · rw [hsum v, map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul, show φ (Pi.single i 1) = 0 from congrFun hz i, smul_zero]
  · calc ξ ⬝ᵥ y = φ y := by
          conv_rhs => rw [hsum y, map_sum]
          simp [map_smul, dotProduct, ξ, mul_comm]
      _ = 0 := hφ hy

private lemma exists_leftKer_of_rank_lt {p q : Type*} [Fintype p] [Fintype q]
    {M : Matrix p q ℝ} (hlt : M.rank < Fintype.card p) : ∃ z : p → ℝ, z ≠ 0 ∧ z ᵥ* M = 0 := by
  classical
  have hnot_inj : ¬Function.Injective M.vecMul := by
    rw [← Matrix.rank_eq_card_iff_vecMul_injective]; exact hlt.ne
  have hker_ne : LinearMap.ker Mᵀ.mulVecLin ≠ ⊥ := by
    rw [ne_eq, LinearMap.ker_eq_bot]; intro hinj; apply hnot_inj; intro z₁ z₂ hz; apply hinj
    change Mᵀ *ᵥ z₁ = Mᵀ *ᵥ z₂; rwa [Matrix.mulVec_transpose, Matrix.mulVec_transpose]
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨z, hz_ne, by rw [← Matrix.mulVec_transpose]; exact hz_mem⟩

private lemma abs_entry_le_spectralNorm {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (M : Matrix p q ℝ) (i : p) (j : q) : |M i j| ≤ Matrix.spectralNorm M := by
  let v : q → ℝ := Pi.single j 1
  have hv : euclidNorm v = 1 := by rw [euclidNorm_def, dotProduct_single]; simp [v]
  have hM : (M *ᵥ v) i = M i j := by rw [Matrix.mulVec, dotProduct_single]; simp
  have hcoord : |M i j| ≤ euclidNorm (M *ᵥ v) := by
    rw [← hM, ← Real.sqrt_sq_eq_abs, euclidNorm_def, sq, dotProduct]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ ↦ mul_self_nonneg _)
      (Finset.mem_univ i))
  exact hcoord.trans ((euclidNorm_mulVec_le M v).trans_eq (by rw [hv, mul_one]))

private lemma exists_spectralNorm_ball_subset_of_isOpen_mat {p q : Type*} [Fintype p]
    [Fintype q] [DecidableEq q] {S : Set (Matrix p q ℝ)} (hOpen : IsOpen S)
    {A₀ : Matrix p q ℝ} (hMem : A₀ ∈ S) :
    ∃ r : ℝ, 0 < r ∧ ∀ A, Matrix.spectralNorm (A - A₀) < r → A ∈ S := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (hOpen.preimage (by fun_prop : Continuous (Matrix.of : (p → q → ℝ) → Matrix p q ℝ)))
    (Matrix.of.symm A₀) (by rw [Set.mem_preimage, Equiv.apply_symm_apply]; exact hMem)
  refine ⟨r, hr, fun A hA ↦ ?_⟩
  have hmem_pre : Matrix.of.symm A ∈ Matrix.of ⁻¹' S :=
    hball ((dist_pi_lt_iff hr).mpr fun i ↦ (dist_pi_lt_iff hr).mpr fun j ↦
      (Real.dist_eq _ _).trans_lt ((abs_entry_le_spectralNorm (A - A₀) i j).trans_lt hA))
  rwa [Set.mem_preimage, Equiv.apply_symm_apply] at hmem_pre

private lemma exists_spectralNorm_ball_subset_of_isOpen {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {S : Set (Matrix n n ℝ × Matrix n m ℝ)} (hOpen : IsOpen S)
    {A₀ : Matrix n n ℝ} {B₀ : Matrix n m ℝ} (hMem : (A₀, B₀) ∈ S) :
    ∃ r : ℝ, 0 < r ∧ ∀ A B, Matrix.spectralNorm (A - A₀) < r →
      Matrix.spectralNorm (B - B₀) < r → (A, B) ∈ S := by
  obtain ⟨U, V, hUo, hVo, hAo, hBo, hUV⟩ := isOpen_prod_iff.mp hOpen A₀ B₀ hMem
  obtain ⟨r₁, hr₁, h₁⟩ := exists_spectralNorm_ball_subset_of_isOpen_mat hUo hAo
  obtain ⟨r₂, hr₂, h₂⟩ := exists_spectralNorm_ball_subset_of_isOpen_mat hVo hBo
  exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun A B hA hB ↦
    hUV ⟨h₁ A (hA.trans_le (min_le_left _ _)), h₂ B (hB.trans_le (min_le_right _ _))⟩⟩

private lemma continuous_spectralNorm_fun {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q] :
    Continuous (Matrix.spectralNorm : Matrix p q ℝ → ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  rw [continuous_iff_continuousAt]; intro A₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let F : Matrix p q ℝ → ℝ := fun A ↦ ∑ i : p, ∑ j : q, (A i j - A₀ i j) ^ 2
  have hF0 : F A₀ < ε ^ 2 := by rw [show F A₀ = 0 by simp [F]]; exact sq_pos_of_pos hε
  refine Filter.mem_of_superset
    (((by fun_prop : Continuous F).isOpen_preimage _ isOpen_Iio).mem_nhds hF0) fun A hA ↦ ?_
  rw [Set.mem_ofPred_eq, Real.dist_eq]
  have htri₁ : Matrix.spectralNorm A ≤ Matrix.spectralNorm (A - A₀) + Matrix.spectralNorm A₀ := by
    simpa [sub_add_cancel] using Matrix.spectralNorm_add_le (A - A₀) A₀
  have htri₂ : Matrix.spectralNorm A₀ ≤ Matrix.spectralNorm (A - A₀) + Matrix.spectralNorm A :=
    calc Matrix.spectralNorm A₀ = Matrix.spectralNorm (-(A - A₀) + A) := by congr 1; abel
      _ ≤ Matrix.spectralNorm (-(A - A₀)) + Matrix.spectralNorm A := Matrix.spectralNorm_add_le _ _
      _ = Matrix.spectralNorm (A - A₀) + Matrix.spectralNorm A := by rw [Matrix.spectralNorm_neg]
  have hfrob : ‖A - A₀‖ < ε := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
      sq_abs, Matrix.sub_apply]
    exact (Real.sqrt_lt' hε).mpr hA
  exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans_lt
    ((Matrix.spectralNorm_le_frobenius_norm (A - A₀)).trans_lt hfrob)

private lemma continuous_controllabilityMatrix {n m : Type*} [Fintype n] [DecidableEq n] :
    Continuous (fun p : Matrix n n ℝ × Matrix n m ℝ ↦ Matrix.controllabilityMatrix p.1 p.2) := by
  refine continuous_matrix fun i c ↦ ?_
  have ht : Continuous (fun p : Matrix n n ℝ × Matrix n m ℝ ↦ p.1 ^ (c.1 : ℕ) * p.2) :=
    ((continuous_pow (c.1 : ℕ)).comp continuous_fst).matrix_mul continuous_snd
  simpa [Matrix.controllabilityMatrix_apply] using ht.matrix_elem i c.2

/-- The set of controllable pairs `Σ_cont` is open in `Matrix n n ℝ × Matrix n m ℝ`. -/
theorem isOpen_controllablePairs (n m : Type*) [Fintype n] [DecidableEq n] [Fintype m] :
    IsOpen (controllablePairs n m) := by
  classical
  rcases isEmpty_or_nonempty n with _ | _
  · rw [show controllablePairs n m = Set.univ from Set.eq_univ_of_forall fun p ↦ by
      rw [mem_controllablePairs_iff, Matrix.isControllable_iff]; exact Subsingleton.elim _ _]
    exact isOpen_univ
  · have hSV : Continuous fun M : Matrix n (Fin (Fintype.card n) × m) ℝ ↦
        M.singularValue (Fintype.card n - 1) := by
      rw [continuous_iff_continuousAt]; intro M₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
      have hg := continuous_spectralNorm_fun.comp (continuous_id.sub (continuous_const (y := M₀)))
      refine Filter.mem_of_superset
        ((hg.isOpen_preimage _ isOpen_Iio).mem_nhds (by simpa using hε)) fun M hM ↦ ?_
      rw [Set.mem_ofPred_eq, Real.dist_eq]
      exact (Matrix.abs_singularValue_sub_le M M₀ _).trans_lt hM
    have heq : controllablePairs n m =
        (fun p : Matrix n n ℝ × Matrix n m ℝ ↦
          (Matrix.controllabilityMatrix p.1 p.2).singularValue (Fintype.card n - 1)) ⁻¹'
          Set.Ioi 0 := by
      ext p; rw [Set.mem_preimage, Set.mem_Ioi, mem_controllablePairs_iff,
        ← Matrix.controllabilityRank_eq_card_iff_isControllable,
        Matrix.controllabilityRank_eq_rank, Matrix.singularValue_pos_iff]
      have := (Matrix.controllabilityMatrix p.1 p.2).rank_le_card_height
      have := Fintype.card_pos (α := n); omega
    rw [heq]; exact (hSV.comp continuous_controllabilityMatrix).isOpen_preimage _ isOpen_Ioi

/-- Existence of a finite-horizon persistently exciting signal `u : Fin T → m → ℝ` of any positive
order `k`, constructed from shifted unit coordinate impulses on `T = (|m| + 1) * (2 * k)`. -/
theorem exists_isPE (m : Type*) [Fintype m] {k : ℕ} (hk : 0 < k) :
    ∃ T : ℕ, 0 < T ∧ ∃ u : Fin T → m → ℝ, IsPE u k := by
  classical
  let M := Fintype.card m; let T := (M + 1) * (2 * k); let e := Fintype.equivFin m
  have hkT : k ≤ T := by dsimp [T]; nlinarith
  let u : Fin T → m → ℝ := fun t a ↦ if (t : ℕ) = (e a : ℕ) * (2 * k) + (k - 1) then 1 else 0
  refine ⟨T, Nat.mul_pos (Nat.succ_pos M) (by omega), u, ?_⟩
  rw [isPE_iff]; refine ⟨by omega, ?_⟩
  have hinj : Function.Injective (hankelH u k).vecMul := by
    intro v₁ v₂ hv; dsimp only at hv
    have hdiff : (v₁ - v₂) ᵥ* hankelH u k = 0 := by rw [Matrix.sub_vecMul, hv, sub_self]
    have hzero (r₀ : Fin k) (a₀ : m) : (v₁ - v₂) (r₀, a₀) = 0 := by
      let cv := (e a₀ : ℕ) * (2 * k) + (k - 1 - (r₀ : ℕ))
      have hc_lt : cv < T + 1 - k := by
        have hmul : ((e a₀ : ℕ) + 1) * (2 * k) ≤ M * (2 * k) :=
          Nat.mul_le_mul_right _ (e a₀).isLt
        have hT : T + 1 - k = M * (2 * k) + k + 1 := by dsimp [T]; rw [Nat.succ_mul]; omega
        dsimp [cv]; rw [Nat.succ_mul] at hmul; omega
      let c₀ : Fin (T + 1 - k) := ⟨cv, hc_lt⟩
      have huniq (r : Fin k) (a : m) (heq : (r : ℕ) + cv = (e a : ℕ) * (2 * k) + (k - 1)) :
          r = r₀ ∧ a = a₀ := by
        have hq : (e a : ℕ) = (e a₀ : ℕ) := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
          · have h1 := Nat.mul_le_mul_right (2 * k) hlt; rw [Nat.succ_mul] at h1
            dsimp [cv] at heq; omega
          · have h1 := Nat.mul_le_mul_right (2 * k) hlt; rw [Nat.succ_mul] at h1
            dsimp [cv] at heq; omega
        rw [hq] at heq; exact ⟨Fin.ext (by dsimp [cv] at heq; omega), e.injective (Fin.ext hq)⟩
      have hcol := congrFun hdiff c₀
      rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Pi.zero_apply] at hcol
      rw [Finset.sum_eq_single r₀ _ (fun hm ↦ absurd (Finset.mem_univ _) hm),
        Finset.sum_eq_single a₀ _ (fun hm ↦ absurd (Finset.mem_univ _) hm)] at hcol
      · rw [hankelH_apply u k (r₀, a₀) c₀ hkT] at hcol
        simpa [u, c₀, show (r₀ : ℕ) + cv = (e a₀ : ℕ) * (2 * k) + (k - 1) by
          dsimp [cv]; omega] using hcol
      · intro a _ hne; rw [hankelH_apply u k (r₀, a) c₀ hkT]
        simp [u, c₀, show (r₀ : ℕ) + cv ≠ (e a : ℕ) * (2 * k) + (k - 1) from
          fun heq ↦ hne (huniq r₀ a heq).2]
      · intro r _ hne; refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [hankelH_apply u k (r, a) c₀ hkT]
        simp [u, c₀, show (r : ℕ) + cv ≠ (e a : ℕ) * (2 * k) + (k - 1) from
          fun heq ↦ hne (huniq r a heq).1]
    ext ⟨r₀, a₀⟩; exact sub_eq_zero.mp (hzero r₀ a₀)
  rw [(Matrix.rank_eq_card_iff_vecMul_injective (hankelH u k)).mpr hinj, Fintype.card_prod,
    Fintype.card_fin, mul_comm]

private lemma polynomial_of_coord_ne_zero {n m : Type*} [Fintype n] [DecidableEq n]
    {η : Fin (Fintype.card n + 1) → m → ℝ} {i₀ : Fin (Fintype.card n + 1)} {a₀ : m}
    (hη_ne : η i₀ a₀ ≠ 0) :
    let p : Polynomial ℝ :=
      ∑ i : Fin (Fintype.card n + 1), Polynomial.C (η i a₀) * Polynomial.X ^ (i : ℕ)
    p ≠ 0 ∧ ∀ A : Matrix n n ℝ,
      (∀ z : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
        (p.map (algebraMap ℝ ℂ)).eval z ≠ 0) →
      ∀ z : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
        (fun a : m ↦ ∑ i : Fin (Fintype.card n + 1), z ^ (i : ℕ) * (η i a : ℂ)) ≠ 0 := by
  intro p
  have hp_ne : p ≠ 0 := fun hp0 ↦ hη_ne (by
    have hcoeff : p.coeff (i₀ : ℕ) = η i₀ a₀ := by
      change (Polynomial.lcoeff ℝ (i₀ : ℕ)) p = η i₀ a₀
      simp only [p, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i₀ _ (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      · simp
      · intro j _ hne; simp [show (i₀ : ℕ) ≠ (j : ℕ) from fun h ↦ hne (Fin.ext h.symm)]
    rw [← hcoeff, hp0, Polynomial.coeff_zero])
  refine ⟨hp_ne, fun A hs_spec z hz h0 ↦ hs_spec z hz ?_⟩
  have hev : (p.map (algebraMap ℝ ℂ)).eval z =
      ∑ i : Fin (Fintype.card n + 1), z ^ (i : ℕ) * (η i a₀ : ℂ) := by
    change (Polynomial.evalRingHom z) (p.map (algebraMap ℝ ℂ)) = _
    dsimp only [p]; rw [Polynomial.map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
    rw [mul_comm]; rfl
  rw [hev]; exact congrFun h0 a₀

private lemma isPE_iff_isPersistentlyExciting {q : Type*} [Fintype q] {T k : ℕ}
    (v : Fin T → q → ℝ) : IsPE v k ↔ Dynamics.IsPersistentlyExciting (extendFin v) T k := by
  have hmat : hankelH v k = Dynamics.hankelMatrixNat (extendFin v) 0 k (T + 1 - k) := by
    by_cases hk : k ≤ T
    · ext r c; rw [hankelH_apply v k r c hk, Dynamics.hankelMatrixNat_apply, Nat.zero_add,
        extendFin_of_lt v (by omega)]
    · ext r c; exact absurd c.isLt (by omega)
  rw [isPE_iff, Dynamics.isPersistentlyExciting_iff, hmat]

private lemma hankelH_zero {q : Type*} {T k : ℕ} : hankelH (0 : Fin T → q → ℝ) k = 0 := by
  by_cases hk : k ≤ T
  · ext r c; rw [hankelH_apply _ k r c hk]; rfl
  · ext r c; exact absurd c.isLt (by omega)

end Helpers

/-! ### 2. Open-Set Sufficiency, Informativity Equivalence, and Controllability Necessity -/

section OpenPriorKnowledge

private lemma rank_dataMatrix_of_isPE {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hCtrl : Matrix.IsControllable A B) {T : ℕ}
    {u : Fin T → m → ℝ} {x : Fin (T + 1) → n → ℝ}
    (hx : (u, x) ∈ restrictedBehavior A B 0 T) (hPE : IsPE u (Fintype.card n + 1)) :
    (dataMatrix u x).rank = Fintype.card n + Fintype.card m := by
  rw [mem_restrictedBehavior_iff le_rfl] at hx; rcases hx with ⟨w, hw, hstep⟩
  have hx_nat : ∀ k < T, extendFin x (k + 1) = A *ᵥ extendFin x k + B *ᵥ extendFin u k := by
    intro k hk; have hw0 : w ⟨k, hk⟩ = 0 := (euclidNorm_eq_zero_iff _).mp
      (le_antisymm (hw ⟨k, hk⟩) (euclidNorm_nonneg _))
    have hsk := hstep ⟨k, hk⟩; rw [hw0, add_zero] at hsk
    simpa [extendFin_of_lt x (by omega : k + 1 < T + 1),
      extendFin_of_lt x (by omega : k < T + 1), extendFin_of_lt u hk] using hsk
  have hwillems := Dynamics.willems_fundamental_lemma_rank hCtrl hx_nat
    ((isPE_iff_isPersistentlyExciting u).mp hPE)
  have hswap : dataMatrix u x =
      (Matrix.fromRows (Dynamics.hankelWindowNat (extendFin u) 0 T)
        (Dynamics.hankelWindowNat (extendFin x) 0 T)).submatrix
        (Equiv.sumComm n m) (Equiv.refl (Fin T)) := by
    rw [dataMatrix_def]; ext (i | a) t
    · rw [Matrix.submatrix_apply, show Equiv.sumComm n m (Sum.inl i) = Sum.inr i from rfl,
        show Equiv.refl (Fin T) t = t from rfl, Matrix.fromRows_apply_inr,
        Matrix.fromRows_apply_inl, hankel1_apply, statePrefix_apply,
        Dynamics.hankelWindowNat_apply, Nat.zero_add,
        extendFin_of_lt x (Nat.lt_succ_of_lt t.isLt)]; rfl
    · rw [Matrix.submatrix_apply, show Equiv.sumComm n m (Sum.inr a) = Sum.inl a from rfl,
        show Equiv.refl (Fin T) t = t from rfl, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, hankel1_apply, Dynamics.hankelWindowNat_apply, Nat.zero_add,
        extendFin_fin]
  rw [hswap, Matrix.rank_submatrix]; exact hwillems

/-- **Willems' universal input criterion (`prop:Willems`, `UED.tex:5-8`)**:
in the noise-free case (`ε = 0`), if `Σ_pk ⊆ Σ_cont` and `u` is persistently exciting of order
`n + 1`, then `u` is `Σ_pk`-universal for identification. -/
theorem isUniversalInput_of_isPE {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)}
    (hSub : SigmaPk ⊆ controllablePairs n m) {T : ℕ} {u : Fin T → m → ℝ}
    (hPE : IsPE u (Fintype.card n + 1)) :
    IsUniversalInput SigmaPk 0 0 T u := by
  rw [isUniversalInput_iff]; intro ⟨A, B⟩ hp x hx
  have hrank := rank_dataMatrix_of_isPE (mem_controllablePairs_iff.mp (hSub hp)) hx hPE
  exact (isInformativeFor_zero_of_rank_dataMatrix SigmaPk hrank).2

/-- **Open prior-knowledge data informativity (`prop:inf_noise-free_int`, `UED.tex:16-36`)**:
when `ε = 0`, `Σ_pk` is open, and `D = (u, x) ∈ B_T(A_true, B_true)` for `(A_true, B_true) ∈ Σ_pk`,
`Σ_pk`-informativity, `Σ`-informativity, and `rank [H_1(x); H_1(u)] = n + m` are equivalent. -/
theorem isInformativeFor_zero_iff_univ_and_rank {n m : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype m] [DecidableEq m] {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)}
    (hOpen : IsOpen SigmaPk) {Atrue : Matrix n n ℝ} {Btrue : Matrix n m ℝ}
    (hAB : (Atrue, Btrue) ∈ SigmaPk) {T : ℕ} {u : Fin T → m → ℝ} {x : Fin (T + 1) → n → ℝ}
    (hD : (u, x) ∈ restrictedBehavior Atrue Btrue 0 T) :
    (IsInformativeFor SigmaPk 0 0 T u x ↔ IsInformativeFor Set.univ 0 0 T u x) ∧
      (IsInformativeFor Set.univ 0 0 T u x ↔
        (dataMatrix u x).rank = Fintype.card n + Fintype.card m) ∧
      (IsInformativeFor SigmaPk 0 0 T u x ↔
        (dataMatrix u x).rank = Fintype.card n + Fintype.card m) := by
  classical
  have hac : IsInformativeFor SigmaPk 0 0 T u x ↔
      (dataMatrix u x).rank = Fintype.card n + Fintype.card m := by
    constructor
    · intro hinf; rw [isInformativeFor_zero_iff] at hinf; by_contra hne
      have hle := Matrix.rank_le_card_height (dataMatrix u x)
      have hlt : (dataMatrix u x).rank < Fintype.card (n ⊕ m) := by
        rw [Fintype.card_sum] at hle ⊢; omega
      obtain ⟨z, hz_ne, hz_mul⟩ := exists_leftKer_of_rank_lt hlt
      obtain ⟨i₀⟩ := ‹Nonempty n›; let e₀ : n → ℝ := Pi.single i₀ 1
      let F : Matrix n n ℝ := Matrix.of fun i j ↦ e₀ i * z (Sum.inl j)
      let G : Matrix n m ℝ := Matrix.of fun i a ↦ e₀ i * z (Sum.inr a)
      have hFG_ne : (F, G) ≠ 0 := fun h0 ↦ hz_ne (by
        ext (j | a)
        · simpa [F, e₀] using congrArg (fun p : Matrix n n ℝ × Matrix n m ℝ ↦ p.1 i₀ j) h0
        · simpa [G, e₀] using congrArg (fun p : Matrix n n ℝ × Matrix n m ℝ ↦ p.2 i₀ a) h0)
      obtain ⟨r, hr, hball⟩ := exists_spectralNorm_ball_subset_of_isOpen hOpen hAB
      let denom : ℝ := Matrix.spectralNorm F + Matrix.spectralNorm G + 1
      have hdenom : 0 < denom := by
        linarith [Matrix.spectralNorm_nonneg F, Matrix.spectralNorm_nonneg G]
      let α : ℝ := r / (2 * denom)
      have hα_pos : 0 < α := div_pos hr (by positivity)
      have hαF : Matrix.spectralNorm ((Atrue + α • F) - Atrue) < r := by
        rw [add_sub_cancel_left, Matrix.spectralNorm_smul, abs_of_pos hα_pos]
        calc α * Matrix.spectralNorm F ≤ α * denom :=
              mul_le_mul_of_nonneg_left (by dsimp [denom]; linarith [Matrix.spectralNorm_nonneg G])
                hα_pos.le
          _ = r / 2 := by dsimp [α]; field_simp
          _ < r := half_lt_self hr
      have hαG : Matrix.spectralNorm ((Btrue + α • G) - Btrue) < r := by
        rw [add_sub_cancel_left, Matrix.spectralNorm_smul, abs_of_pos hα_pos]
        calc α * Matrix.spectralNorm G ≤ α * denom :=
              mul_le_mul_of_nonneg_left (by dsimp [denom]; linarith [Matrix.spectralNorm_nonneg F])
                hα_pos.le
          _ = r / 2 := by dsimp [α]; field_simp
          _ < r := half_lt_self hr
      have hcons_true : (Atrue, Btrue) ∈ consistentSystems 0 T u x :=
        mem_consistentSystems_iff.mpr hD
      have hcons_pert : (Atrue + α • F, Btrue + α • G) ∈ consistentSystems 0 T u x := by
        rw [consistentSystems_zero_iff] at hcons_true ⊢
        have hFG_mul : Matrix.fromCols F G * dataMatrix u x = 0 := by
          ext i t; have ht := congrFun hz_mul t
          rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, dataMatrix_def] at ht
          simp only [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, hankel1_apply,
            statePrefix_apply, Pi.zero_apply] at ht
          rw [Matrix.mul_apply, Fintype.sum_sum_type, dataMatrix_def]
          simp only [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
            Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, hankel1_apply,
            statePrefix_apply, F, G, Matrix.of_apply]
          simp_rw [mul_assoc, ← Finset.mul_sum]; rw [← mul_add, ht, mul_zero]; rfl
        have hfc : Matrix.fromCols (Atrue + α • F) (Btrue + α • G) =
            Matrix.fromCols Atrue Btrue + α • Matrix.fromCols F G := by ext i (j | a) <;> simp
        rw [hfc, Matrix.add_mul, Matrix.smul_mul, hFG_mul, smul_zero, add_zero, hcons_true]
      have heq := hinf ⟨hcons_pert, hball _ _ hαF hαG⟩ ⟨hcons_true, hAB⟩
      exact hFG_ne ((smul_eq_zero_iff_right hα_pos.ne').mp (Prod.ext
        (add_left_cancel ((congrArg Prod.fst heq).trans (add_zero Atrue).symm))
        (add_left_cancel ((congrArg Prod.snd heq).trans (add_zero Btrue).symm))))
    · intro hrank; exact (isInformativeFor_zero_of_rank_dataMatrix SigmaPk hrank).2
  have hbc : IsInformativeFor Set.univ 0 0 T u x ↔
      (dataMatrix u x).rank = Fintype.card n + Fintype.card m :=
    ⟨fun hinf ↦ by
      rw [isInformativeFor_zero_iff, Set.inter_univ] at hinf
      exact hac.mp ((isInformativeFor_zero_iff _ _ _ _ _).mpr (hinf.anti Set.inter_subset_left)),
     fun hrank ↦ (isInformativeFor_zero_of_rank_dataMatrix Set.univ hrank).2⟩
  exact ⟨hac.trans hbc.symm, hbc, hac⟩

/-- **Controllability necessity and sufficiency for open prior knowledge (`prop:ctrl_nec`,
`UED.tex:40-43`)**: when `ε = 0` and `Σ_pk` is open, `Σ_pk` enables universal experiment design
for identification iff `Σ_pk ⊆ Σ_cont`. -/
theorem enablesUniversalDesign_zero_iff_subset_controllablePairs {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m]
    {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)} (hOpen : IsOpen SigmaPk) :
    EnablesUniversalDesign SigmaPk 0 0 ↔ SigmaPk ⊆ controllablePairs n m := by
  classical
  rw [enablesUniversalDesign_iff]; constructor
  · rintro ⟨T, _, u, huniv⟩ ⟨A, B⟩ hp; rw [mem_controllablePairs_iff]
    by_cases hn : Nonempty n
    · by_contra hnot; rw [Matrix.isControllable_iff] at hnot
      obtain ⟨ξ, hξ0, hdot⟩ := exists_nonzero_dotProduct_zero_of_lt_top (lt_top_iff_ne_top.mpr hnot)
      let x : Fin (T + 1) → n → ℝ := fun t ↦ Matrix.controlTrajectory A B 0 (extendFin u) t
      have hx_beh : (u, x) ∈ restrictedBehavior A B 0 T := by
        rw [mem_restrictedBehavior_iff le_rfl]; exact ⟨0, fun _ ↦ by simp, fun t ↦ by simp [x]⟩
      have hx_reach : ∀ t : Fin (T + 1), x t ∈ Matrix.reachableSubmodule A B := fun t ↦ by
        change Matrix.controlTrajectory A B 0 (extendFin u) t ∈ Matrix.reachableSubmodule A B
        rw [Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add]
        exact Submodule.sum_mem _ fun k _ ↦
          Matrix.pow_mul_mulVec_mem_reachableSubmodule A B ((t : ℕ) - 1 - k) _
      have hrank := (isInformativeFor_zero_iff_univ_and_rank hOpen hp hx_beh).2.2.mp
        ((isUniversalInput_iff.mp huniv) (A, B) hp x hx_beh)
      have hinj : Function.Injective (dataMatrix u x).vecMul := by
        rw [← Matrix.rank_eq_card_iff_vecMul_injective, Fintype.card_sum]; exact hrank
      have hw_mul : (Sum.elim ξ (0 : m → ℝ)) ᵥ* dataMatrix u x = 0 := by
        ext t; rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, dataMatrix_def]
        simp only [Sum.elim_inl, Sum.elim_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
          hankel1_apply, statePrefix_apply, zero_mul, Finset.sum_const_zero, add_zero,
          Pi.zero_apply]
        exact hdot (x t.castSucc) (hx_reach t.castSucc)
      exact hξ0 (funext fun i ↦ congrFun (hinj (hw_mul.trans (Matrix.zero_vecMul _).symm))
        (Sum.inl i))
    · have : IsEmpty n := not_nonempty_iff.mp hn
      rw [Matrix.isControllable_iff]; exact Subsingleton.elim _ _
  · intro hSub; obtain ⟨T, hT, u, hPE⟩ := exists_isPE m (k := Fintype.card n + 1) (Nat.succ_pos _)
    exact ⟨T, hT, u, isUniversalInput_of_isPE hSub hPE⟩

/-- **Single-input noiseless characterization (`th:single-input-noiseless`, `UED.tex:49-52`,
`appendix.tex:40-57`)**: for `m = 1` (`ε = 0`) and nonempty open `Σ_pk ⊆ Σ_cont`, an input `u` is
`Σ_pk`-universal for identification iff it is persistently exciting of order `n + 1`. -/
theorem isUniversalInput_iff_isPE_of_card_eq_one {n m : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype m] [DecidableEq m] (hm : Fintype.card m = 1)
    {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)} (hSigma : SigmaPk.Nonempty)
    (hOpen : IsOpen SigmaPk) (hSub : SigmaPk ⊆ controllablePairs n m) {T : ℕ}
    (u : Fin T → m → ℝ) :
    IsUniversalInput SigmaPk 0 0 T u ↔ IsPE u (Fintype.card n + 1) := by
  have : Nonempty m := Fintype.card_pos_iff.mp (hm ▸ Nat.one_pos)
  have : Subsingleton m := Fintype.card_le_one_iff_subsingleton.mp hm.le
  obtain ⟨a₀⟩ := ‹Nonempty m›; constructor
  · intro huniv; by_contra hnot
    obtain ⟨η, hη, hker⟩ := not_isPE_exists_vecMul_hankelH_zero (Nat.succ_pos _) hnot
    obtain ⟨⟨i₀, a₁⟩, hη_ne⟩ : ∃ idx : Fin (Fintype.card n + 1) × m, η idx.1 idx.2 ≠ 0 := by
      by_contra h0; push Not at h0; exact hη (funext fun i ↦ funext fun a ↦ h0 (i, a))
    rw [Subsingleton.elim a₁ a₀] at hη_ne
    obtain ⟨hp_ne, hp_spec⟩ := polynomial_of_coord_ne_zero hη_ne
    obtain ⟨⟨A₀, B₀⟩, hAB₀⟩ := hSigma
    obtain ⟨r, hr, hball⟩ := exists_spectralNorm_ball_subset_of_isOpen hOpen hAB₀
    obtain ⟨s, hs_ball, hs_spec⟩ := exists_shift_avoiding A₀ hr hp_ne
    let A : Matrix n n ℝ := A₀ + s • (1 : Matrix n n ℝ)
    have hAB_mem : (A, B₀) ∈ SigmaPk :=
      hball A B₀ hs_ball (by simpa [sub_self, Matrix.spectralNorm_zero] using hr)
    obtain ⟨x, hx_beh, hrank_lt⟩ := lem_construction_m1 hm u hη hker A B₀ (hp_spec A hs_spec)
    have hrank := (isInformativeFor_zero_iff_univ_and_rank hOpen hAB_mem hx_beh).2.2.mp
      ((isUniversalInput_iff.mp huniv) (A, B₀) hAB_mem x hx_beh)
    omega
  · exact isUniversalInput_of_isPE hSub

end OpenPriorKnowledge

/-! ### 3. Example `ex:PE_not_univ`, Generalized Matrix Criterion (`th:GM_noiseless`), `u_[0,3]` -/

section GeneralizedMatrixAndExamples

/-- Prior knowledge set from `ex:PE_not_univ` (`UED.tex:146-148`):
`Σ_pk = {(α, [β₁  β₂]) | α * β₂ + β₁ ≠ 0}` with `n = 1, m = 2`. -/
def sigmaPkExPE : Set (Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 2) ℝ) :=
  {p | p.1 0 0 * p.2 0 1 + p.2 0 0 ≠ 0}

@[simp] theorem mem_sigmaPkExPE_iff {p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 2) ℝ} :
    p ∈ sigmaPkExPE ↔ p.1 0 0 * p.2 0 1 + p.2 0 0 ≠ 0 := Iff.rfl

/-- Input signal `u_[0,3]` from `ex:PE_not_univ` (`UED.tex:150-156`):
`u(0) = u(3) = [0, 0]ᵀ`, `u(1) = [0, 1]ᵀ`, `u(2) = [1, 0]ᵀ`. -/
def uExPE : Fin 4 → Fin 2 → ℝ
  | 1, 1 => 1
  | 2, 0 => 1
  | _, _ => 0

/-- `sigmaPkExPE` is nonempty, open, and contained in `controllablePairs (Fin 1) (Fin 2)`. -/
theorem sigmaPkExPE_nonempty_open_controllable :
    sigmaPkExPE.Nonempty ∧ IsOpen sigmaPkExPE ∧
      sigmaPkExPE ⊆ controllablePairs (Fin 1) (Fin 2) := by
  refine ⟨⟨(1, Matrix.of fun _ j ↦ if j = 0 then 1 else 0), by simp⟩, ?_, ?_⟩
  · exact (((continuous_fst.matrix_elem 0 0).mul (continuous_snd.matrix_elem 0 1)).add
      (continuous_snd.matrix_elem 0 0)).isOpen_preimage _ isOpen_ne
  · rintro ⟨A, B⟩ hmem; rw [mem_sigmaPkExPE_iff] at hmem
    rw [mem_controllablePairs_iff, ← Matrix.controllabilityRank_eq_card_iff_isControllable,
      Matrix.controllabilityRank_eq_rank]
    have hB_ne : B 0 0 ≠ 0 ∨ B 0 1 ≠ 0 := by
      by_contra h0; push Not at h0; exact hmem (by simp [h0.1, h0.2])
    have hinj : Function.Injective (Matrix.controllabilityMatrix A B).vecMul := by
      intro v₁ v₂ hv; dsimp only at hv
      have hdiff : (v₁ - v₂) ᵥ* Matrix.controllabilityMatrix A B = 0 := by
        rw [Matrix.sub_vecMul, hv, sub_self]
      have h00 : (v₁ - v₂) 0 * B 0 0 = 0 := by
        simpa [Matrix.vecMul, dotProduct] using congrFun hdiff ((0 : Fin 1), (0 : Fin 2))
      have h01 : (v₁ - v₂) 0 * B 0 1 = 0 := by
        simpa [Matrix.vecMul, dotProduct] using congrFun hdiff ((0 : Fin 1), (1 : Fin 2))
      have hv0 := hB_ne.elim (mul_eq_zero.mp h00).resolve_right (mul_eq_zero.mp h01).resolve_right
      ext i; fin_cases i; exact sub_eq_zero.mp hv0
    simpa using (Matrix.rank_eq_card_iff_vecMul_injective _).mpr hinj

/-- `uExPE` is not persistently exciting of order `n + 1 = 2` (`UED.tex:156`). -/
theorem not_isPE_uExPE : ¬ IsPE uExPE (Fintype.card (Fin 1) + 1) := by
  intro hPE; have hle := ((isPE_iff_isPersistentlyExciting uExPE).mp hPE).length_ge
  simp [Fintype.card_fin] at hle

/-- Explicit `3 × 4` stacked data matrix `[H_1(x); H_1(u)]` for `uExPE` (`UED.tex:161-165`). -/
theorem dataMatrix_uExPE_eq {A : Matrix (Fin 1) (Fin 1) ℝ} {B : Matrix (Fin 1) (Fin 2) ℝ}
    {x : Fin 5 → Fin 1 → ℝ} (hx : (uExPE, x) ∈ restrictedBehavior A B 0 4) :
    let α := A 0 0; let β₁ := B 0 0; let β₂ := B 0 1; let x₀ := x 0 0
    dataMatrix uExPE x = Matrix.of fun (r : Fin 1 ⊕ Fin 2) (t : Fin 4) ↦
      match r, t with
      | Sum.inl _, 0 => x₀
      | Sum.inl _, 1 => α * x₀
      | Sum.inl _, 2 => α ^ 2 * x₀ + β₂
      | Sum.inl _, 3 => α ^ 3 * x₀ + α * β₂ + β₁
      | Sum.inr 0, 2 => 1
      | Sum.inr 1, 1 => 1
      | _, _ => 0 := by
  intro α β₁ β₂ x₀
  rw [← mem_consistentSystems_iff (p := (A, B)), consistentSystems_zero_iff] at hx
  have hstep (t : Fin 4) :
      x t.succ 0 = α * x t.castSucc 0 + (β₁ * uExPE t 0 + β₂ * uExPE t 1) := by
    have ht := congrFun (congrFun hx 0) t
    rw [hankel1_apply, stateSuffix_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      dataMatrix_def] at ht
    simpa [α, β₁, β₂, Fin.sum_univ_two, Matrix.mulVec, dotProduct] using ht
  have hx1 : x 1 0 = α * x₀ := by simpa [x₀, uExPE] using hstep 0
  have hx2 : x 2 0 = α ^ 2 * x₀ + β₂ := by
    have h1 := hstep 1; simp only [Fin.succ_one_eq_two, Fin.castSucc_one, uExPE] at h1
    rw [hx1] at h1; linarith [show α * (α * x₀) = α ^ 2 * x₀ by ring]
  have hx3 : x 3 0 = α ^ 3 * x₀ + α * β₂ + β₁ := by
    have h2 : x 3 0 = α * x 2 0 + β₁ := by simpa [uExPE] using hstep 2
    rw [hx2] at h2; linarith [show α * (α ^ 2 * x₀ + β₂) = α ^ 3 * x₀ + α * β₂ by ring]
  ext (i | a) t
  · fin_cases i; fin_cases t <;> simp [dataMatrix_def, x₀, hx1, hx2, hx3]
  · fin_cases a <;> fin_cases t <;> simp [dataMatrix_def, uExPE]

/-- For `(A, B) ∈ sigmaPkExPE`, `[H_1(x); H_1(u)]` has full row rank `3`, so `uExPE` is
`sigmaPkExPE`-universal for identification (`ex:PE_not_univ`, `UED.tex:167`). -/
theorem rank_dataMatrix_uExPE {A : Matrix (Fin 1) (Fin 1) ℝ} {B : Matrix (Fin 1) (Fin 2) ℝ}
    (hmem : (A, B) ∈ sigmaPkExPE) {x : Fin 5 → Fin 1 → ℝ}
    (hx : (uExPE, x) ∈ restrictedBehavior A B 0 4) :
    (dataMatrix uExPE x).rank = Fintype.card (Fin 1) + Fintype.card (Fin 2) := by
  have hne : A 0 0 * B 0 1 + B 0 0 ≠ 0 := hmem
  have hmat := dataMatrix_uExPE_eq hx
  have hinj : Function.Injective (dataMatrix uExPE x).vecMul := by
    intro v₁ v₂ hv; dsimp only at hv
    have hdiff : (v₁ - v₂) ᵥ* dataMatrix uExPE x = 0 := by rw [Matrix.sub_vecMul, hv, sub_self]
    have hc (t : Fin 4) := congrFun hdiff t
    simp only [hmat, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at hc
    have h0 : (v₁ - v₂) (Sum.inl 0) * x 0 0 = 0 := by simpa using hc 0
    have h1 : (v₁ - v₂) (Sum.inl 0) * (A 0 0 * x 0 0) + (v₁ - v₂) (Sum.inr 1) = 0 := by
      simpa using hc 1
    have h2 : (v₁ - v₂) (Sum.inl 0) * (A 0 0 ^ 2 * x 0 0 + B 0 1) +
        (v₁ - v₂) (Sum.inr 0) = 0 := by simpa using hc 2
    have h3 : (v₁ - v₂) (Sum.inl 0) * (A 0 0 ^ 3 * x 0 0 + A 0 0 * B 0 1 + B 0 0) = 0 := by
      simpa using hc 3
    have hvinl : (v₁ - v₂) (Sum.inl 0) = 0 := by
      by_contra hnz
      have hx0 : x 0 0 = 0 := (mul_eq_zero.mp h0).resolve_left hnz
      simp only [hx0, mul_zero, zero_add] at h3; exact hne ((mul_eq_zero.mp h3).resolve_left hnz)
    rw [hvinl, zero_mul, zero_add] at h1 h2
    ext (i | a)
    · fin_cases i; exact sub_eq_zero.mp hvinl
    · fin_cases a <;> exact sub_eq_zero.mp (by assumption)
  rw [← Matrix.rank_eq_card_iff_vecMul_injective, Fintype.card_sum] at hinj; exact hinj

/-- Direct proof that `uExPE` is `sigmaPkExPE`-universal for identification (`ex:PE_not_univ`). -/
theorem isUniversalInput_uExPE : IsUniversalInput sigmaPkExPE 0 0 4 uExPE := by
  rw [isUniversalInput_iff]; intro ⟨A, B⟩ hmem x hx
  exact (isInformativeFor_zero_of_rank_dataMatrix sigmaPkExPE (rank_dataMatrix_uExPE hmem hx)).2

/-- **Generalized matrix sufficient condition for noiseless universality (`th:GM_noiseless`,
`UED.tex:190-198`, `appendix.tex:154-168`)**: when `ε = 0`, `u` is `Σ_pk`-universal for
identification if `rank (M_{A,B} D_A H_{n+1}(u)) = n + m` for all `(A, B) ∈ Σ_pk` (which
automatically implies `Σ_pk ⊆ Σ_cont`). -/
theorem isUniversalInput_of_rank_MAB_DA_hankelH {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)} {T : ℕ}
    {u : Fin T → m → ℝ}
    (hrank : ∀ p ∈ SigmaPk,
      (MAB p.1 p.2 (Fintype.card n) * DA p.1 m (Fintype.card n) *
        hankelH u (Fintype.card n + 1)).rank = Fintype.card n + Fintype.card m) :
    IsUniversalInput SigmaPk 0 0 T u := by
  rw [isUniversalInput_iff]; intro ⟨A, B⟩ hp x hx
  rw [mem_restrictedBehavior_iff le_rfl] at hx; rcases hx with ⟨w, hw, hstep⟩
  have hstep0 (t : Fin T) : x t.succ = A *ᵥ x t.castSucc + B *ᵥ u t + (0 : Fin T → n → ℝ) t := by
    have hw0 : w t = 0 := (euclidNorm_eq_zero_iff _).mp (le_antisymm (hw t) (euclidNorm_nonneg _))
    simpa [hw0] using hstep t
  have hdeg : (minpoly ℝ A).natDegree ≤ Fintype.card n :=
    (Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A)
      A.charpoly_monic.ne_zero).trans_eq (Matrix.charpoly_natDegree_eq_dim A)
  let C : Matrix (n ⊕ m) n ℝ := Matrix.fromRows 1 0
  let D : Matrix (n ⊕ m) m ℝ := Matrix.fromRows 0 1
  have hid := traj_shiftSelectorQ_identity hdeg hstep0 C D
  have hCD : Matrix.fromCols C D = (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) := by
    ext (r | r) (c | c) <;> simp [C, D, Matrix.one_apply]
  have hy_eq : hankel1 (fun t ↦ C *ᵥ x t.castSucc + D *ᵥ u t) = dataMatrix u x := by
    ext (r | r) t <;> simp [C, D, dataMatrix_def]
  dsimp only at hid; rw [hCD, Matrix.one_mul, hy_eq, hankelH_zero, Matrix.mul_zero, add_zero] at hid
  have hle : (MAB A B (Fintype.card n) * DA A m (Fintype.card n) *
      hankelH u (Fintype.card n + 1)).rank ≤ (dataMatrix u x).rank := by
    rw [← hid]; exact Matrix.rank_mul_le_left _ _
  have hup : (dataMatrix u x).rank ≤ Fintype.card n + Fintype.card m := by
    simpa [Fintype.card_sum] using Matrix.rank_le_card_height (dataMatrix u x)
  exact (isInformativeFor_zero_of_rank_dataMatrix SigmaPk
    (le_antisymm hup ((hrank (A, B) hp).symm.trans_le hle))).2

/-- The rank condition `eq:th:GM_noiseless-1` implies `(A, B) ∈ Σ_cont`. -/
theorem controllablePairs_of_rank_MAB_DA_hankelH {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {T : ℕ}
    {u : Fin T → m → ℝ}
    (hrank : (MAB A B (Fintype.card n) * DA A m (Fintype.card n) *
      hankelH u (Fintype.card n + 1)).rank = Fintype.card n + Fintype.card m) :
    (A, B) ∈ controllablePairs n m := by
  have hle : (MAB A B (Fintype.card n) * DA A m (Fintype.card n) *
      hankelH u (Fintype.card n + 1)).rank ≤ (MAB A B (Fintype.card n)).rank := by
    rw [Matrix.mul_assoc]; exact Matrix.rank_mul_le_left _ _
  have hup : (MAB A B (Fintype.card n)).rank ≤ Fintype.card n + Fintype.card m := by
    simpa [Fintype.card_sum] using Matrix.rank_le_card_height (MAB A B (Fintype.card n))
  exact mem_controllablePairs_iff.mpr ((rank_MAB_eq_iff_isControllable_of_le A B le_rfl).mp
    (le_antisymm hup (hrank.symm.trans_le hle)))

/-- **Sample-length lower bound for `eq:th:GM_noiseless-1` (`eq:lower_bound`, `UED.tex:201-204`)**:
if `rank (M_{A,B} D_A H_{n+1}(u_{[0,T-1]})) = n + m`, then `2n + m ≤ T`. -/
theorem length_ge_of_rank_MAB_DA_hankelH {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {T : ℕ}
    {u : Fin T → m → ℝ}
    (hrank : (MAB A B (Fintype.card n) * DA A m (Fintype.card n) *
      hankelH u (Fintype.card n + 1)).rank = Fintype.card n + Fintype.card m) :
    2 * Fintype.card n + Fintype.card m ≤ T := by
  have hle := Matrix.rank_le_card_width
    (MAB A B (Fintype.card n) * DA A m (Fintype.card n) * hankelH u (Fintype.card n + 1))
  rw [hrank, Fintype.card_fin] at hle; omega

/-- Explicit `3 × 3` matrix formula `M_{A,B} D_A H_2(u_[0,3])` (`UED.tex:210-214`). -/
theorem MAB_mul_DA_mul_hankelH_uExPE_eq (A : Matrix (Fin 1) (Fin 1) ℝ)
    (B : Matrix (Fin 1) (Fin 2) ℝ) :
    let α := A 0 0; let β₁ := B 0 0; let β₂ := B 0 1
    (MAB A B 1 * DA A (Fin 2) 1 * hankelH uExPE 2).submatrix finSumFinEquiv.symm id =
      Matrix.of fun r c : Fin 3 ↦ match r, c with
        | 0, 1 => β₂ | 0, 2 => β₁ | 1, 1 => 1 | 1, 2 => -α
        | 2, 0 => 1  | 2, 1 => -α | _, _ => 0 := by
  intro α β₁ β₂
  have hdeg : (minpoly ℝ A).natDegree ≤ 1 :=
    (Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A)
      A.charpoly_monic.ne_zero).trans_eq (Matrix.charpoly_natDegree_eq_dim A)
  have hd1 : annihilatingCoeffs A 1 1 = 1 := annihilatingCoeffs_last hdeg
  have haev := congrFun (congrFun (annihilatingCoeffs_aeval hdeg) 0) 0
  rw [Fin.sum_univ_two] at haev
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply_eq, hd1, one_mul, mul_one, Matrix.zero_apply] at haev
  have hd0 : annihilatingCoeffs A 1 0 = -α := eq_neg_of_add_eq_zero_left haev
  have hDA : ∀ j a s b : Fin 2, DA A (Fin 2) 1 (j, a) (s, b) =
      (if (j : ℕ) + (s : ℕ) = 0 then -α else if (j : ℕ) + (s : ℕ) = 1 then 1 else 0) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) a b := by
    intro j a s b; rw [DA_def, DAOf_apply]
    by_cases h0 : (j : ℕ) + (s : ℕ) = 0
    · simp [h0, hd0]
    · by_cases h1 : (j : ℕ) + (s : ℕ) = 1
      · have hle : (j : ℕ) + (s : ℕ) ≤ 1 := by omega
        rw [dite_eq_left hle, ite_eq_right h0, ite_eq_left h1,
          show (⟨(j : ℕ) + (s : ℕ), Nat.lt_succ_of_le hle⟩ : Fin 2) = 1 from
            Fin.ext (by simpa using h1), hd1]
      · rw [dite_eq_right (by omega : ¬ (j : ℕ) + (s : ℕ) ≤ 1), zero_mul, ite_eq_right h0,
          ite_eq_right h1, zero_mul]
  have hH (j a c) : hankelH uExPE 2 (j, a) c = uExPE ⟨(j : ℕ) + (c : ℕ), by omega⟩ a :=
    hankelH_apply uExPE 2 (j, a) c (by decide)
  have hs0 : (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3).symm 0 = Sum.inl 0 := by decide
  have hs1 : (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3).symm 1 = Sum.inr 0 := by decide
  have hs2 : (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3).symm 2 = Sum.inr 1 := by decide
  ext r c
  rw [Matrix.submatrix_apply, id_eq, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, hDA, hH]
  fin_cases r <;> fin_cases c <;> simp [hs0, hs1, hs2, Fin.sum_univ_two, uExPE, α, β₁, β₂]

/-- Exact determinant `-α β₂ - β₁` of `M_{A,B} D_A H_2(u_[0,3])` (`UED.tex:216`). -/
theorem det_MAB_mul_DA_mul_hankelH_uExPE (A : Matrix (Fin 1) (Fin 1) ℝ)
    (B : Matrix (Fin 1) (Fin 2) ℝ) :
    ((MAB A B 1 * DA A (Fin 2) 1 * hankelH uExPE 2).submatrix finSumFinEquiv.symm id).det =
      -(A 0 0) * B 0 1 - B 0 0 := by
  rw [MAB_mul_DA_mul_hankelH_uExPE_eq, Matrix.det_fin_three]; simp; ring

/-- `u_[0,3]` is `sigmaPkExPE`-universal via `th:GM_noiseless` and attains `T = 2n + m = 4`
(`UED.tex:207-217`). -/
theorem isUniversalInput_uExPE_via_GM :
    IsUniversalInput sigmaPkExPE 0 0 4 uExPE ∧
      (4 : ℕ) = 2 * Fintype.card (Fin 1) + Fintype.card (Fin 2) := by
  refine ⟨isUniversalInput_of_rank_MAB_DA_hankelH fun ⟨A, B⟩ hmem ↦ ?_, by simp⟩
  have hdet : ((MAB A B 1 * DA A (Fin 2) 1 * hankelH uExPE 2).submatrix
      finSumFinEquiv.symm (Equiv.refl (Fin 3))).det ≠ 0 := by
    change ((MAB A B 1 * DA A (Fin 2) 1 * hankelH uExPE 2).submatrix
      finSumFinEquiv.symm id).det ≠ 0
    rw [det_MAB_mul_DA_mul_hankelH_uExPE]; intro h0; apply hmem; linarith
  have hrank_sub := Matrix.rank_submatrix (MAB A B 1 * DA A (Fin 2) 1 * hankelH uExPE 2)
    finSumFinEquiv.symm (Equiv.refl (Fin 3))
  have hrank1 : (MAB A B 1 * DA A (Fin 2) 1 * hankelH uExPE 2).rank = 3 := by
    rw [← hrank_sub, Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit),
      Fintype.card_fin]
  convert hrank1 <;> simp

end GeneralizedMatrixAndExamples

/-! ### 4. Norm-Ball Necessity (`th:PE_nec_ball`) and Non-Vacuity Witness -/

section BallNecessity

private lemma isControllable_smul_one_col {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {ζ₀ : n → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hctrl₀ : Matrix.IsControllable A (Matrix.of fun i (_ : Fin 1) ↦ ζ₀ i)) :
    Matrix.IsControllable A (Matrix.of fun i (_ : Fin 1) ↦ (c • ζ₀) i) := by
  let B₀ : Matrix n (Fin 1) ℝ := Matrix.of fun i _ ↦ ζ₀ i
  have hBζ : (Matrix.of fun i (_ : Fin 1) ↦ (c • ζ₀) i) = c • B₀ := by ext i j; simp [B₀]
  have hreach0 := Matrix.isControllable_iff.mp hctrl₀
  rw [Matrix.isControllable_iff, Matrix.reachableSubmodule_def, hBζ]
  rw [Matrix.reachableSubmodule_def] at hreach0; rw [← hreach0]
  refine le_antisymm (iSup_le fun k ↦ ?_) (iSup_le fun k ↦ ?_)
  · rintro y ⟨v, rfl⟩; rw [Matrix.mulVecLin_apply, Matrix.mul_smul, Matrix.smul_mulVec]
    exact Submodule.smul_mem _ c (le_iSup (fun j : ℕ ↦ LinearMap.range ((A ^ j * B₀).mulVecLin))
      k ⟨v, rfl⟩)
  · rintro y ⟨v, rfl⟩
    have hmul : (A ^ k * B₀) *ᵥ v = (A ^ k * (c • B₀)) *ᵥ (c⁻¹ • v) := by
      rw [Matrix.mul_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc,
        one_smul]
    rw [Matrix.mulVecLin_apply, hmul]
    exact le_iSup (fun j : ℕ ↦ LinearMap.range ((A ^ j * (c • B₀)).mulVecLin)) k ⟨c⁻¹ • v, rfl⟩

/-- **PE necessity under norm bounds on `B` (`th:PE_nec_ball`, `UED.tex:223-230`,
`appendix.tex:173-186`)**: for `ε = 0` and
`Σ_pk = { (A, B) ∈ Σ_cont | A ∈ A_pk, ‖B‖ < β }` with `A_pk` nonempty open and `β > 0`,
`u` is `Σ_pk`-universal for identification iff it is persistently exciting of order `n + 1`. -/
theorem isUniversalInput_iff_isPE_of_ball {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] [Nonempty m] {ApK : Set (Matrix n n ℝ)} (hApK : ApK.Nonempty)
    (hOpen : IsOpen ApK) {β : ℝ} (hβ : 0 < β) {T : ℕ} (u : Fin T → m → ℝ) :
    let SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ) :=
      {p ∈ controllablePairs n m | p.1 ∈ ApK ∧ Matrix.spectralNorm p.2 < β}
    IsUniversalInput SigmaPk 0 0 T u ↔ IsPE u (Fintype.card n + 1) := by
  intro SigmaPk; constructor
  · intro huniv; by_contra hnot
    obtain ⟨η, hη, hker⟩ := not_isPE_exists_vecMul_hankelH_zero (Nat.succ_pos _) hnot
    obtain ⟨⟨i₀, a₀⟩, hη_ne⟩ : ∃ idx : Fin (Fintype.card n + 1) × m, η idx.1 idx.2 ≠ 0 := by
      by_contra h0; push Not at h0; exact hη (funext fun i ↦ funext fun a ↦ h0 (i, a))
    obtain ⟨hp_ne, hp_spec⟩ := polynomial_of_coord_ne_zero hη_ne
    obtain ⟨A₀, hA₀⟩ := hApK
    obtain ⟨r, hr, hball⟩ := exists_spectralNorm_ball_subset_of_isOpen_mat hOpen hA₀
    obtain ⟨A, hA_ball, ζ₀, hctrl₀, hspec_p⟩ := exists_controllable_shift_avoiding A₀ hr hp_ne
    let B₀ : Matrix n m ℝ :=
      ∑ i : Fin (Fintype.card n + 1), Matrix.of fun r a ↦ (A ^ (i : ℕ) *ᵥ ζ₀) r * η i a
    let c : ℝ := β / (2 * (Matrix.spectralNorm B₀ + 1))
    have hc_pos : 0 < c := div_pos hβ (by linarith [Matrix.spectralNorm_nonneg B₀])
    obtain ⟨hctrl_B, x, hx_beh, hrank_lt⟩ := lem_construction u hη hker A (c • ζ₀)
      (isControllable_smul_one_col hc_pos.ne' hctrl₀) (hp_spec A hspec_p)
    let B : Matrix n m ℝ :=
      ∑ i : Fin (Fintype.card n + 1), Matrix.of fun r a ↦ (A ^ (i : ℕ) *ᵥ (c • ζ₀)) r * η i a
    have hB_eq : B = c • B₀ := by
      ext r a; simp only [B, B₀, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hB_norm : Matrix.spectralNorm B < β := by
      rw [hB_eq, Matrix.spectralNorm_smul, abs_of_pos hc_pos]
      have hden : 0 < Matrix.spectralNorm B₀ + 1 := by linarith [Matrix.spectralNorm_nonneg B₀]
      have h1 : c * Matrix.spectralNorm B₀ ≤ c * (Matrix.spectralNorm B₀ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
      have h2 : c * (Matrix.spectralNorm B₀ + 1) = β / 2 := by dsimp [c]; field_simp
      linarith
    have hAB_mem : (A, B) ∈ SigmaPk :=
      ⟨mem_controllablePairs_iff.mpr hctrl_B, hball A hA_ball, hB_norm⟩
    have hOpen_Sigma : IsOpen SigmaPk := (isOpen_controllablePairs n m).inter
      ((hOpen.preimage continuous_fst).inter
        ((continuous_spectralNorm_fun.comp continuous_snd).isOpen_preimage _ isOpen_Iio))
    have hrank := (isInformativeFor_zero_iff_univ_and_rank hOpen_Sigma hAB_mem hx_beh).2.2.mp
      ((isUniversalInput_iff.mp huniv) (A, B) hAB_mem x hx_beh)
    omega
  · exact isUniversalInput_of_isPE (SigmaPk := SigmaPk) fun _ hp ↦ hp.1

/-- Non-vacuity check on `Fin 2 × Fin 2` for `th:PE_nec_ball`:
`ApK = Set.univ` and `β = 1` jointly satisfy all hypotheses of
`isUniversalInput_iff_isPE_of_ball` and yield a nonempty open `Σ_pk` on `Fin 2 × Fin 2`. -/
theorem ball_nonvacuity_fin_two :
    let ApK : Set (Matrix (Fin 2) (Fin 2) ℝ) := Set.univ
    let SigmaPk : Set (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) :=
      {p ∈ controllablePairs (Fin 2) (Fin 2) | p.1 ∈ ApK ∧ Matrix.spectralNorm p.2 < 1}
    ApK.Nonempty ∧ IsOpen ApK ∧ (0 : ℝ) < 1 ∧ SigmaPk.Nonempty := by
  intro ApK SigmaPk; refine ⟨⟨0, trivial⟩, isOpen_univ, one_pos, ?_⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hctrl : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff']; intro y
    have hy : y = (2 * y 0) • (B *ᵥ Pi.single 0 1) + (2 * y 1) • (B *ᵥ Pi.single 1 1) := by
      ext i; fin_cases i <;> simp [B] <;> ring
    rw [hy]; exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Matrix.mulVec_mem_reachableSubmodule A B _))
      (Submodule.smul_mem _ _ (Matrix.mulVec_mem_reachableSubmodule A B _))
  have hB : Matrix.spectralNorm B < 1 := by
    rw [show B = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl, Matrix.spectralNorm_smul]
    have h1 : Matrix.spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 1 := by
      rw [spectralNorm_le_iff_euclidNorm zero_le_one]; intro v; simp
    norm_num; linarith
  exact ⟨(A, B), mem_controllablePairs_iff.mpr hctrl, trivial, hB⟩

end BallNecessity

end Papers.arxiv_2607_00844
