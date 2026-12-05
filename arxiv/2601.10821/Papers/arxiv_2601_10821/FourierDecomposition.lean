module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "Universality results for
   random matrices over finite local rings", arXiv:2601.10821 (v2),
   https://arxiv.org/abs/2601.10821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10821.CosetMeasures
public import Mathlib.Algebra.DirectSum.Module

/-!
# Orthogonal Fourier Decomposition of Signed Measures on Finite Modules

This module formalizes the orthogonal Fourier component subspaces $V(M, N)$, quotient reduction
$V(M, N) \simeq V(M / N, 0)$, the internal direct sum decomposition
$(M \to \mathbb{R}) = \bigoplus_{N \le M} V(M, N)$, the $\ell^1$ component bound for both
arbitrary signed measures and probability distributions, and the independent coset randomization
bridge `pmfAddUniformSubmodule`.

## Main declarations

- `fourierComponentSubspace`, `fourierComponentQuotEquiv`, `fourierComponentProj`: orthogonal
  Fourier component subspaces $V(M, N)$, quotient reduction $V(M, N) \simeq V(M / N, 0)$,
  internal direct sum decomposition of $M \to \mathbb{R}$, orthogonal component projections.
- `signedL1Norm_fourierComponentProj_le`, `signedL1Norm_fourierComponentProj_toProbDist_le`:
  $\ell^1$ bounds for Fourier components of arbitrary signed measures and probability measures.
- `pmfAddUniformSubmodule`, `toProbDist_pmfAddUniformSubmodule`,
  `pmfTvDist_pmfAddUniformSubmodule`: independent coset randomization $\mathbf{v} + B$
  bridged to `cosetAvgProj`.

## Source correspondence

Source files: `decompositionone.tex`,
`fouriermodules.tex`, and
`Main_File.tex` (lines 838–930, 2596–2646):

- `\label{lem:orthogonal}`,
  `\label{eqn:redundantdecomposition}`: `fourierComponentSubspace`,
  `signedInner_eq_zero_of_mem_fourierComponentSubspace`,
  `mem_fourierComponentSubspace_iff_signedInner_eq_zero`,
  `iSup_fourierComponentSubspace_ge_eq`, `isInternal_fourierComponentSubspace`,
  `fourierComponentProj`.
- Quotient isomorphism and translation invariance (`fouriermodules.tex` lines 5–7):
  `fourierComponentQuotEquiv`, `signedTranslate_mem_fourierComponentSubspace`.
- `\label{lem:secondinequality}` and coset randomization (`Main_File.tex` lines 838–929,
  2596–2646): `signedL1Norm_fourierComponentProj_le`,
  `signedL1Norm_fourierComponentProj_toProbDist_le`, `pmfAddUniformSubmodule`,
  `toProbDist_pmfAddUniformSubmodule`, `pmfTvDist_pmfAddUniformSubmodule`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2601_10821

section FourierComponentDecomposition

section SemiringFourier

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

variable (R) in
/-- The orthogonal Fourier component subspace
$V(M, N) = \mathcal{P}(M, N) \cap \bigcap_{N < N'} \ker(\mathrm{proj}_{N'})$. -/
noncomputable def fourierComponentSubspace (N : Submodule R M) : Submodule ℝ (M → ℝ) :=
  cosetConstSubspace R N ⊓ ⨅ (N' : Submodule R M) (_ : N < N'), LinearMap.ker (cosetAvgProj N')

lemma fourierComponentSubspace_def (N : Submodule R M) :
    fourierComponentSubspace R N =
      cosetConstSubspace R N ⊓
        ⨅ (N' : Submodule R M) (_ : N < N'), LinearMap.ker (cosetAvgProj N') := rfl

@[simp, grind =] lemma mem_fourierComponentSubspace_iff {N : Submodule R M} {ν : M → ℝ} :
    ν ∈ fourierComponentSubspace R N ↔
      ν ∈ cosetConstSubspace R N ∧ ∀ N' : Submodule R M, N < N' → cosetAvgProj N' ν = 0 := by
  simp [fourierComponentSubspace_def, Submodule.mem_iInf]

lemma fourierComponentSubspace_le_cosetConstSubspace (N : Submodule R M) :
    fourierComponentSubspace R N ≤ cosetConstSubspace R N := inf_le_left

lemma mem_fourierComponentSubspace_bot_iff {ν : M → ℝ} :
    ν ∈ fourierComponentSubspace R (⊥ : Submodule R M) ↔
      ∀ N' : Submodule R M, N' ≠ ⊥ → cosetAvgProj N' ν = 0 := by
  simp [bot_lt_iff_ne_bot]

@[simp, grind =] lemma fourierComponentSubspace_top :
    fourierComponentSubspace R (⊤ : Submodule R M) = cosetConstSubspace R (⊤ : Submodule R M) := by
  ext ν; simp

theorem signedTranslate_mem_fourierComponentSubspace {N : Submodule R M} {ν : M → ℝ}
    (hν : ν ∈ fourierComponentSubspace R N) (m : M) :
    signedTranslate m ν ∈ fourierComponentSubspace R N := by
  rw [mem_fourierComponentSubspace_iff] at hν ⊢
  refine ⟨signedTranslate_mem_cosetConstSubspace hν.1 m, fun N' hN' ↦ ?_⟩
  rw [cosetAvgProj_signedTranslate, hν.2 N' hN']; rfl

theorem mem_fourierComponentSubspace_iff_signedInner_eq_zero [Finite M] {N : Submodule R M}
    {ν : M → ℝ} :
    ν ∈ fourierComponentSubspace R N ↔
      ν ∈ cosetConstSubspace R N ∧
        ∀ N' : Submodule R M, N < N' → ∀ μ ∈ cosetConstSubspace R N', signedInner ν μ = 0 := by
  rw [mem_fourierComponentSubspace_iff]
  refine and_congr_right' (forall₂_congr fun N' _ ↦ ?_)
  rw [← LinearMap.mem_ker, mem_ker_cosetAvgProj_iff]

theorem signedInner_eq_zero_of_mem_fourierComponentSubspace [Finite M] {N₁ N₂ : Submodule R M}
    (hne : N₁ ≠ N₂) {ν₁ : M → ℝ} (hν₁ : ν₁ ∈ fourierComponentSubspace R N₁) {ν₂ : M → ℝ}
    (hν₂ : ν₂ ∈ fourierComponentSubspace R N₂) :
    signedInner ν₁ ν₂ = 0 := by
  rw [mem_fourierComponentSubspace_iff] at hν₁ hν₂
  rcases lt_or_eq_of_le (le_sup_left : N₁ ≤ N₁ ⊔ N₂) with h1 | h1
  · rw [← cosetAvgProj_eq_self_of_mem_cosetConstSubspace hν₁.1,
      ← cosetAvgProj_eq_self_of_mem_cosetConstSubspace hν₂.1, ← signedInner_cosetAvgProj_left,
      cosetAvgProj_cosetAvgProj, sup_comm, hν₁.2 (N₁ ⊔ N₂) h1, signedInner_zero_left]
  · rcases lt_or_eq_of_le (le_sup_right : N₂ ≤ N₁ ⊔ N₂) with h2 | h2
    · rw [← cosetAvgProj_eq_self_of_mem_cosetConstSubspace hν₁.1,
        ← cosetAvgProj_eq_self_of_mem_cosetConstSubspace hν₂.1, signedInner_cosetAvgProj_left,
        cosetAvgProj_cosetAvgProj, hν₂.2 (N₁ ⊔ N₂) h2, signedInner_zero_right]
    · exact absurd (h1.trans h2.symm) hne

theorem iSup_fourierComponentSubspace_ge_eq [Finite M] (L : Submodule R M) :
    (⨆ N : {N : Submodule R M // L ≤ N}, fourierComponentSubspace R N.1) =
      cosetConstSubspace R L := by
  classical
  cases nonempty_fintype M
  let S : Submodule ℝ (M → ℝ) :=
    ⨆ N : {N : Submodule R M // L ≤ N}, fourierComponentSubspace R N.1
  have hle : S ≤ cosetConstSubspace R L :=
    iSup_le fun N ↦ (fourierComponentSubspace_le_cosetConstSubspace N.1).trans
      (cosetConstSubspace_antitone N.2)
  let e := signedEuclideanEquiv M
  let S' : Submodule ℝ (EuclideanSpace ℝ M) := S.map e.toLinearMap
  let W' : Submodule ℝ (EuclideanSpace ℝ M) := (cosetConstSubspace R L).map e.toLinearMap
  have hle' : S' ≤ W' := Submodule.map_mono hle
  suffices horth_bot : S'ᗮ ⊓ W' = ⊥ by
    have hsup := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle'
    rw [horth_bot, sup_bot_eq] at hsup
    exact Submodule.map_injective_of_injective e.injective hsup
  rw [Submodule.eq_bot_iff]
  rintro w ⟨hw_orth, hw_mem⟩
  obtain ⟨ν, hνL, rfl⟩ := Submodule.mem_map.mp hw_mem
  by_contra hne
  have hfin_sub : Finite (Submodule R M) :=
    Finite.of_injective (SetLike.coe : Submodule R M → Set M) SetLike.coe_injective
  cases nonempty_fintype (Submodule R M)
  let F : Finset (Submodule R M) := Finset.univ.filter fun N ↦ L ≤ N ∧ cosetAvgProj N ν ≠ 0
  have hL_mem : L ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_univ L, le_rfl, fun h0 ↦ hne <| by
      rw [cosetAvgProj_eq_self_of_mem_cosetConstSubspace hνL] at h0; simp [h0]⟩
  obtain ⟨N₀, hN₀_mem, hN₀_max⟩ := F.exists_maximal ⟨L, hL_mem⟩
  obtain ⟨hLN₀, hproj_ne⟩ := (Finset.mem_filter.mp hN₀_mem).2
  have hμ₀_mem : cosetAvgProj N₀ ν ∈ fourierComponentSubspace R N₀ := by
    rw [mem_fourierComponentSubspace_iff]
    refine ⟨cosetAvgProj_mem_cosetConstSubspace N₀ ν, fun N' hN' ↦ ?_⟩
    rw [cosetAvgProj_cosetAvgProj, sup_eq_left.mpr hN'.le]
    by_contra hN'_ne
    have hN'_mem : N' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ N', hLN₀.trans hN'.le, hN'_ne⟩
    exact hN'.ne (le_antisymm hN'.le (hN₀_max hN'_mem hN'.le))
  have hμ₀_S : cosetAvgProj N₀ ν ∈ S :=
    le_iSup (fun N : {N : Submodule R M // L ≤ N} ↦ fourierComponentSubspace R N.1) ⟨N₀, hLN₀⟩
      hμ₀_mem
  have hin0 : inner ℝ (signedEuclideanEquiv M (cosetAvgProj N₀ ν))
      (signedEuclideanEquiv M ν) = 0 :=
    (Submodule.mem_orthogonal S' (e ν)).mp hw_orth _ (Submodule.mem_map_of_mem hμ₀_S)
  rw [inner_signedEuclideanEquiv, ← cosetAvgProj_idem N₀ ν, signedInner_cosetAvgProj_left,
    signedInner_self_eq_zero_iff] at hin0
  exact hproj_ne hin0

theorem iSup_fourierComponentSubspace_eq_top [Finite M] :
    (⨆ N : Submodule R M, fourierComponentSubspace R N) = ⊤ := by
  have h := iSup_fourierComponentSubspace_ge_eq (R := R) (⊥ : Submodule R M)
  rw [cosetConstSubspace_bot] at h
  refine top_unique (h ▸ le_iSup_iff.mpr fun W hW ↦ iSup_le fun N ↦ hW N.1)

theorem iSupIndep_fourierComponentSubspace [Finite M] :
    iSupIndep (fourierComponentSubspace R (M := M)) := by
  rw [iSupIndep_def]
  intro N
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro ν ⟨hνN, hν_other⟩
  let φ : (M → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun μ ↦ signedInner ν μ
      map_add' := fun a b ↦ signedInner_add_right ν a b
      map_smul' := fun c a ↦ by simp [signedInner_smul_right] }
  have hle_ker : (⨆ N' ≠ N, fourierComponentSubspace R N') ≤ LinearMap.ker φ := by
    refine iSup_le fun N' ↦ iSup_le fun hne μ hμ ↦ ?_
    rw [LinearMap.mem_ker]
    exact signedInner_eq_zero_of_mem_fourierComponentSubspace hne.symm hνN hμ
  exact signedInner_self_eq_zero_iff.mp (hle_ker hν_other)

theorem isInternal_fourierComponentSubspace [Finite M] :
    let _ : DecidableEq (Submodule R M) := Classical.typeDecidableEq _
    DirectSum.IsInternal (fourierComponentSubspace R (M := M)) := by
  let _ : DecidableEq (Submodule R M) := Classical.typeDecidableEq _
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    iSupIndep_fourierComponentSubspace iSup_fourierComponentSubspace_eq_top

variable (R) in
/-- Orthogonal projection `fourierComponentProj R N : (M → ℝ) →ₗ[ℝ] (M → ℝ)` onto $V(M, N)$. -/
noncomputable def fourierComponentProj [Finite M] (N : Submodule R M) :
    (M → ℝ) →ₗ[ℝ] (M → ℝ) :=
  let _ : DecidableEq (Submodule R M) := Classical.typeDecidableEq _
  (fourierComponentSubspace R N).subtype ∘ₗ
    DirectSum.component ℝ (Submodule R M) (fun N' ↦ fourierComponentSubspace R N') N ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap (fourierComponentSubspace R (M := M)))
        isInternal_fourierComponentSubspace).symm.toLinearMap

theorem fourierComponentProj_mem [Finite M] (N : Submodule R M) (ν : M → ℝ) :
    fourierComponentProj R N ν ∈ fourierComponentSubspace R N := Subtype.coe_prop _

theorem fourierComponentProj_of_mem [Finite M] {N N' : Submodule R M} {ν : M → ℝ}
    (hν : ν ∈ fourierComponentSubspace R N') :
    fourierComponentProj R N ν = if N' = N then ν else 0 := by
  let _ : DecidableEq (Submodule R M) := Classical.typeDecidableEq _
  rw [fourierComponentProj, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  by_cases h : N' = N
  · subst h
    have hcomp :=
      (isInternal_fourierComponentSubspace (R := R) (M := M)).ofBijective_coeLinearMap_of_mem
        (i := N') (x := ν) hν
    change ((DirectSum.component ℝ (Submodule R M)
      (fun K ↦ fourierComponentSubspace R K) N' _ :
        fourierComponentSubspace R N') : M → ℝ) = if N' = N' then ν else 0
    rw [← DirectSum.apply_eq_component, hcomp]
    simp
  · have hcomp :=
      (isInternal_fourierComponentSubspace (R := R) (M := M)).ofBijective_coeLinearMap_of_mem_ne
        (i := N') (j := N) h (x := ν) hν
    change ((DirectSum.component ℝ (Submodule R M)
      (fun K ↦ fourierComponentSubspace R K) N _ :
        fourierComponentSubspace R N) : M → ℝ) = if N' = N then ν else 0
    rw [← DirectSum.apply_eq_component, hcomp]
    simp [h]

@[simp, grind =] theorem fourierComponentProj_self_of_mem [Finite M] {N : Submodule R M}
    {ν : M → ℝ} (hν : ν ∈ fourierComponentSubspace R N) : fourierComponentProj R N ν = ν := by
  simp [fourierComponentProj_of_mem hν]

theorem fourierComponentProj_of_mem_ne [Finite M] {N N' : Submodule R M}
    (hne : N' ≠ N) {ν : M → ℝ} (hν : ν ∈ fourierComponentSubspace R N') :
    fourierComponentProj R N ν = 0 := by
  rw [fourierComponentProj_of_mem hν, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

theorem sum_fourierComponentProj [Finite M] [Fintype (Submodule R M)] (ν : M → ℝ) :
    (∑ N : Submodule R M, fourierComponentProj R N ν) = ν := by
  let _ : DecidableEq (Submodule R M) := Classical.typeDecidableEq _
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (fourierComponentSubspace R (M := M)))
    isInternal_fourierComponentSubspace
  let d := e.symm ν
  have hsum_d : (∑ N : Submodule R M,
      DirectSum.lof ℝ (Submodule R M) (fun N' ↦ fourierComponentSubspace R N') N (d N)) = d := by
    apply DirectSum.ext_component ℝ
    intro N'
    rw [map_sum, Finset.sum_eq_single N']
    · exact DirectSum.component.lof_self (R := ℝ) (M := fun N' ↦ fourierComponentSubspace R N')
        N' (d N')
    · intro N _ hne
      rw [DirectSum.component.of]
      exact dite_eq_right_iff.mpr fun h ↦ absurd h hne
    · simp
  have hmap := congr_arg e hsum_d
  rw [map_sum] at hmap
  have he : e d = ν := e.apply_symm_apply ν
  rw [he] at hmap
  convert hmap using 1
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  change ((fourierComponentSubspace R N).subtype
    (DirectSum.component ℝ (Submodule R M) (fun N' ↦ fourierComponentSubspace R N') N d) : M → ℝ)
    = e (DirectSum.lof ℝ (Submodule R M) (fun N' ↦ fourierComponentSubspace R N') N (d N))
  rw [← DirectSum.apply_eq_component]
  change (d N : M → ℝ) = DirectSum.coeLinearMap (fourierComponentSubspace R (M := M))
    (DirectSum.lof ℝ (Submodule R M) (fun N' ↦ fourierComponentSubspace R N') N (d N))
  rw [DirectSum.coeLinearMap_lof]

theorem tsum_fourierComponentProj [Finite M] (ν : M → ℝ) :
    (∑' N : Submodule R M, fourierComponentProj R N ν) = ν := by
  have hfin_sub : Finite (Submodule R M) :=
    Finite.of_injective (SetLike.coe : Submodule R M → Set M) SetLike.coe_injective
  cases nonempty_fintype (Submodule R M)
  rw [tsum_fintype]
  exact sum_fourierComponentProj ν

theorem signedInner_fourierComponentProj_sub [Finite M] (N : Submodule R M) (ν : M → ℝ) :
    signedInner (fourierComponentProj R N ν) (ν - fourierComponentProj R N ν) = 0 := by
  classical
  have hfin_sub : Finite (Submodule R M) :=
    Finite.of_injective (SetLike.coe : Submodule R M → Set M) SetLike.coe_injective
  cases nonempty_fintype (Submodule R M)
  have hdecomp : ν - fourierComponentProj R N ν =
      ∑ N' ∈ Finset.univ.erase N, fourierComponentProj R N' ν := by
    have h := (sum_fourierComponentProj (R := R) ν).symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ N)] at h
    have h' := congr_arg (fun x ↦ x - fourierComponentProj R N ν) h
    simpa using h'
  rw [hdecomp, signedInner_sum_right]
  refine Finset.sum_eq_zero fun N' hN' ↦ ?_
  exact signedInner_eq_zero_of_mem_fourierComponentSubspace (Finset.ne_of_mem_erase hN').symm
    (fourierComponentProj_mem N ν) (fourierComponentProj_mem N' ν)

theorem cosetAvgProj_fourierComponentProj [Finite M] (L N : Submodule R M) [Decidable (L ≤ N)]
    (ν : M → ℝ) :
    cosetAvgProj L (fourierComponentProj R N ν) =
      if L ≤ N then fourierComponentProj R N ν else 0 := by
  have hmem := fourierComponentProj_mem (R := R) N ν
  rw [mem_fourierComponentSubspace_iff] at hmem
  by_cases hLN : L ≤ N
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hLN h)]
    exact cosetAvgProj_eq_self_of_mem_cosetConstSubspace
      ((cosetConstSubspace_antitone hLN) hmem.1)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hLN)]
    have hlt : N < L ⊔ N := lt_of_le_of_ne le_sup_right fun heq ↦
      hLN (le_sup_left.trans heq.symm.le)
    rw [← cosetAvgProj_eq_self_of_mem_cosetConstSubspace hmem.1, cosetAvgProj_cosetAvgProj]
    exact hmem.2 (L ⊔ N) hlt

theorem cosetAvgProj_fourierComponentProj_of_not_le [Finite M] {L N : Submodule R M}
    (hLN : ¬ L ≤ N) (ν : M → ℝ) :
    cosetAvgProj L (fourierComponentProj R N ν) = 0 := by
  classical
  rw [cosetAvgProj_fourierComponentProj, ite_eq_right_iff.mpr (fun h ↦ absurd h hLN)]

theorem tsum_fourierComponentProj_ge [Finite M] (L : Submodule R M) (ν : M → ℝ) :
    cosetAvgProj L ν = ∑' N : {N : Submodule R M // L ≤ N}, fourierComponentProj R N.1 ν := by
  classical
  have hfin_sub : Finite (Submodule R M) :=
    Finite.of_injective (SetLike.coe : Submodule R M → Set M) SetLike.coe_injective
  cases nonempty_fintype (Submodule R M)
  have hν : ν = ∑ N : Submodule R M, fourierComponentProj R N ν :=
    (sum_fourierComponentProj ν).symm
  conv_lhs => rw [hν]
  rw [map_sum]
  simp_rw [cosetAvgProj_fourierComponentProj]
  rw [tsum_fintype, ← Finset.sum_filter (p := fun N : Submodule R M ↦ L ≤ N)]
  exact (Finset.sum_subtype (Finset.univ.filter fun N : Submodule R M ↦ L ≤ N)
    (fun N ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ N)))
    (fun N ↦ fourierComponentProj R N ν))

end SemiringFourier

section RingFourier

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

theorem signedModSubmodule_mem_fourierComponentSubspace_bot_iff [Finite M] {N : Submodule R M}
    {ν : M → ℝ} (hν : ν ∈ cosetConstSubspace R N) :
    signedModSubmodule N ν ∈ fourierComponentSubspace R (⊥ : Submodule R (M ⧸ N)) ↔
      ν ∈ fourierComponentSubspace R N := by
  have hfin_q : Finite (M ⧸ N) := Finite.of_surjective _ (Submodule.mkQ_surjective N)
  rw [mem_fourierComponentSubspace_bot_iff, mem_fourierComponentSubspace_iff, and_iff_right hν]
  simp_rw [← LinearMap.mem_ker, mem_ker_cosetAvgProj_iff_signedModSubmodule_eq_zero]
  refine ⟨fun h N' hN' ↦ ?_, fun h K hK ↦ ?_⟩
  · let K : Submodule R (M ⧸ N) := N'.map N.mkQ
    have hK : K ≠ ⊥ := by
      intro hbot; refine hN'.not_ge fun x hx ↦ ?_
      have hmem : N.mkQ x ∈ K := Submodule.mem_map_of_mem hx
      rw [hbot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
      exact hmem
    have hzero := h K hK
    ext q'; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N' q'
    have hval := congr_fun hzero (K.mkQ (N.mkQ x))
    rw [signedModSubmodule_def, signedModSubmodule_def, ← signedPushforward_comp,
      signedPushforward_apply, Pi.zero_apply] at hval
    rw [signedModSubmodule_apply, Pi.zero_apply, ← hval]
    let e : {y : M // N'.mkQ y = N'.mkQ x} ≃
        {y : M // (K.mkQ ∘ N.mkQ) y = K.mkQ (N.mkQ x)} :=
      Equiv.subtypeEquivRight fun y ↦ by
        simp only [Function.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        refine ⟨fun hyx ↦ Submodule.mem_map.mpr ⟨y - x, hyx, rfl⟩, fun hmem ↦ ?_⟩
        obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.mp hmem
        have hker : z - (y - x) ∈ N := by
          have hz1 : N.mkQ z = N.mkQ (y - x) := by simpa [Submodule.mkQ_apply] using hzy
          exact (Submodule.Quotient.eq N).mp hz1
        have hmem' : z - (z - (y - x)) ∈ N' := N'.sub_mem hz (hN'.le hker)
        simpa using hmem'
    exact e.tsum_eq (fun y ↦ ν y.1)
  · let N' : Submodule R M := K.comap N.mkQ
    have hle : N ≤ N' := fun x hx ↦ by
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hx]
      exact K.zero_mem
    have hlt : N < N' := lt_of_le_of_ne hle fun heq ↦ hK <| by
      rw [Submodule.eq_bot_iff]; intro q hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
      have hxN' : x ∈ N' := hq; rw [← heq] at hxN'
      exact (Submodule.Quotient.mk_eq_zero N).mpr hxN'
    have hzero := h N' hlt
    ext r
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective K r
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
    have hval := congr_fun hzero (N'.mkQ x)
    rw [signedModSubmodule_def, signedModSubmodule_def, ← signedPushforward_comp,
      signedPushforward_apply, Pi.zero_apply]
    rw [signedModSubmodule_apply, Pi.zero_apply] at hval
    rw [← hval]
    let e : {y : M // (K.mkQ ∘ N.mkQ) y = K.mkQ (N.mkQ x)} ≃
        {y : M // N'.mkQ y = N'.mkQ x} :=
      Equiv.subtypeEquivRight fun y ↦ by
        simp only [Function.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, N',
          Submodule.mem_comap]
        rfl
    exact e.tsum_eq (fun y ↦ ν y.1)

variable (R) in
/-- Canonical $\mathbb{R}$-linear equivalence $V(M, N) \simeq_{\mathbb{R}} V(M / N, 0)$. -/
noncomputable def fourierComponentQuotEquiv [Finite M] (N : Submodule R M) :
    fourierComponentSubspace R N ≃ₗ[ℝ] fourierComponentSubspace R (⊥ : Submodule R (M ⧸ N)) where
  toFun ν := ⟨signedModSubmodule N ν.1,
    (signedModSubmodule_mem_fourierComponentSubspace_bot_iff ν.2.1).mpr ν.2⟩
  map_add' μ ν := Subtype.ext (signedPushforward_add N.mkQ μ.1 ν.1)
  map_smul' c ν := Subtype.ext (signedPushforward_smul N.mkQ c ν.1)
  invFun μ := ⟨((cosetConstPushforwardEquiv R N).symm μ.1).1, by
    have hmem := ((cosetConstPushforwardEquiv R N).symm μ.1).2
    rw [← signedModSubmodule_mem_fourierComponentSubspace_bot_iff hmem]
    change cosetConstPushforwardEquiv R N ((cosetConstPushforwardEquiv R N).symm μ.1) ∈ _
    rw [LinearEquiv.apply_symm_apply]
    exact μ.2⟩
  left_inv ν := Subtype.ext <| by
    change ((cosetConstPushforwardEquiv R N).symm (cosetConstPushforwardEquiv R N ⟨ν.1, ν.2.1⟩)).1 =
      ν.1
    rw [LinearEquiv.symm_apply_apply]
  right_inv μ := Subtype.ext <| by
    change (cosetConstPushforwardEquiv R N) ((cosetConstPushforwardEquiv R N).symm μ.1) = μ.1
    rw [LinearEquiv.apply_symm_apply]

@[simp, grind =] lemma fourierComponentQuotEquiv_apply [Finite M] (N : Submodule R M)
    (ν : fourierComponentSubspace R N) :
    (fourierComponentQuotEquiv R N ν).1 = signedModSubmodule N ν.1 := rfl
@[simp, grind =] lemma fourierComponentQuotEquiv_symm_apply [Finite M] (N : Submodule R M)
    (μ : fourierComponentSubspace R (⊥ : Submodule R (M ⧸ N))) (x : M) :
    ((fourierComponentQuotEquiv R N).symm μ).1 x = (Nat.card N : ℝ)⁻¹ * μ.1 (N.mkQ x) := rfl

end RingFourier

end FourierComponentDecomposition

/-- For any signed measure $\nu$ on a finite $R$-module $M$ and any submodule $N \le M$, the
Fourier component $\nu_N$ satisfies
$\|\nu_N\|_1 \le \sqrt{|M / N|} \|\nu \bmod N\|_2 \le \sqrt{|M / N|} \|\nu\|_1$. -/
theorem signedL1Norm_fourierComponentProj_le {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Finite M] (N : Submodule R M) (ν : M → ℝ) :
    signedL1Norm (fourierComponentProj R N ν) ≤
      Real.sqrt (Nat.card (M ⧸ N) : ℝ) * signedL2Norm (signedModSubmodule N ν) := by
  let νN := fourierComponentProj R N ν
  have hmem := fourierComponentProj_mem (R := R) N ν
  have hconst : νN ∈ cosetConstSubspace R N := fourierComponentSubspace_le_cosetConstSubspace N hmem
  rw [← signedL1Norm_signedModSubmodule_of_mem_cosetConstSubspace hconst]
  have hfin_q : Finite (M ⧸ N) := Finite.of_surjective _ (Submodule.mkQ_surjective N)
  have hcs := signedL1Norm_le_sqrt_card_mul_signedL2Norm (signedModSubmodule N νN)
  refine hcs.trans ?_
  have horth_sub : signedInner νN (ν - νN) = 0 := signedInner_fourierComponentProj_sub N ν
  have havg_mem : cosetAvgProj N ν ∈ cosetConstSubspace R N :=
    cosetAvgProj_mem_cosetConstSubspace N ν
  have hsub_orth_avg : signedInner νN (νN - cosetAvgProj N ν) = 0 := by
    have heq : signedInner νN (ν - cosetAvgProj N ν) = 0 := by
      have h0 : cosetAvgProj N (ν - cosetAvgProj N ν) = 0 := by
        rw [map_sub, cosetAvgProj_idem, sub_self]
      rw [← cosetAvgProj_eq_self_of_mem_cosetConstSubspace hconst,
        signedInner_cosetAvgProj_left, h0, signedInner_zero_right]
    have h1 : νN - cosetAvgProj N ν = (ν - cosetAvgProj N ν) - (ν - νN) := by abel
    rw [h1, signedInner_sub_right, heq, horth_sub, sub_zero]
  have hmod_orth : signedInner (signedModSubmodule N νN)
      (signedModSubmodule N (cosetAvgProj N ν) - signedModSubmodule N νN) = 0 := by
    have hdiff_mem : cosetAvgProj N ν - νN ∈ cosetConstSubspace R N :=
      Submodule.sub_mem _ havg_mem hconst
    rw [signedModSubmodule_def, signedModSubmodule_def, ← signedPushforward_sub,
      ← signedModSubmodule_def, ← signedModSubmodule_def,
      signedInner_signedModSubmodule_of_mem_cosetConstSubspace hdiff_mem]
    have hneg : cosetAvgProj N ν - νN = -(νN - cosetAvgProj N ν) := by abel
    rw [hneg, signedInner_neg_right, hsub_orth_avg, neg_zero, mul_zero]
  rw [signedModSubmodule_cosetAvgProj] at hmod_orth
  have hpyth := signedL2Norm_add_sq_of_signedInner_eq_zero hmod_orth
  rw [add_sub_cancel] at hpyth
  have hl2_le : signedL2Norm (signedModSubmodule N νN) ≤ signedL2Norm (signedModSubmodule N ν) := by
    rw [← sq_le_sq₀ (signedL2Norm_nonneg _) (signedL2Norm_nonneg _), hpyth]
    linarith [sq_nonneg (signedL2Norm (signedModSubmodule N ν - signedModSubmodule N νN))]
  exact mul_le_mul_of_nonneg_left hl2_le (Real.sqrt_nonneg _)

/-- For any signed measure $\nu$ on a finite $R$-module $M$ and any submodule $N \le M$,
$\|\nu_N\|_1 \le \sqrt{|M / N|} \|\nu\|_1$. -/
theorem signedL1Norm_fourierComponentProj_le_mul_l1 {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Finite M] (N : Submodule R M) (ν : M → ℝ) :
    signedL1Norm (fourierComponentProj R N ν) ≤
      Real.sqrt (Nat.card (M ⧸ N) : ℝ) * signedL1Norm ν := by
  have hfin_q : Finite (M ⧸ N) := Finite.of_surjective _ (Submodule.mkQ_surjective N)
  refine (signedL1Norm_fourierComponentProj_le N ν).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact (signedL2Norm_le_signedL1Norm _).trans (signedL1Norm_signedPushforward_le _ _)

theorem signedL1Norm_fourierComponentProj_toProbDist_le {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Finite M] (N : Submodule R M) (P : PMF M) :
    signedL1Norm (fourierComponentProj R N P.toProbDist) ≤ Real.sqrt (Nat.card (M ⧸ N) : ℝ) := by
  let νN := fourierComponentProj R N P.toProbDist
  have hmem := fourierComponentProj_mem (R := R) N P.toProbDist
  have hconst : νN ∈ cosetConstSubspace R N := fourierComponentSubspace_le_cosetConstSubspace N hmem
  rw [← signedL1Norm_signedModSubmodule_of_mem_cosetConstSubspace hconst]
  have hfin_q : Finite (M ⧸ N) := Finite.of_surjective _ (Submodule.mkQ_surjective N)
  have hcs := signedL1Norm_le_sqrt_card_mul_signedL2Norm (signedModSubmodule N νN)
  refine hcs.trans ?_
  have horth_sub : signedInner νN (P.toProbDist - νN) = 0 :=
    signedInner_fourierComponentProj_sub N P.toProbDist
  have havg_mem : cosetAvgProj N P.toProbDist ∈ cosetConstSubspace R N :=
    cosetAvgProj_mem_cosetConstSubspace N P.toProbDist
  have hsub_orth_avg : signedInner νN (νN - cosetAvgProj N P.toProbDist) = 0 := by
    have heq : signedInner νN (P.toProbDist - cosetAvgProj N P.toProbDist) = 0 := by
      have h0 : cosetAvgProj N (P.toProbDist - cosetAvgProj N P.toProbDist) = 0 := by
        rw [map_sub, cosetAvgProj_idem, sub_self]
      rw [← cosetAvgProj_eq_self_of_mem_cosetConstSubspace hconst,
        signedInner_cosetAvgProj_left, h0, signedInner_zero_right]
    have h1 : νN - cosetAvgProj N P.toProbDist =
        (P.toProbDist - cosetAvgProj N P.toProbDist) - (P.toProbDist - νN) := by abel
    rw [h1, signedInner_sub_right, heq, horth_sub, sub_zero]
  have hmod_orth : signedInner (signedModSubmodule N νN)
      (signedModSubmodule N (cosetAvgProj N P.toProbDist) - signedModSubmodule N νN) = 0 := by
    have hdiff_mem : cosetAvgProj N P.toProbDist - νN ∈ cosetConstSubspace R N :=
      Submodule.sub_mem _ havg_mem hconst
    rw [signedModSubmodule_def, signedModSubmodule_def, ← signedPushforward_sub,
      ← signedModSubmodule_def, ← signedModSubmodule_def,
      signedInner_signedModSubmodule_of_mem_cosetConstSubspace hdiff_mem]
    have hneg : cosetAvgProj N P.toProbDist - νN = -(νN - cosetAvgProj N P.toProbDist) := by abel
    rw [hneg, signedInner_neg_right, hsub_orth_avg, neg_zero, mul_zero]
  rw [signedModSubmodule_cosetAvgProj] at hmod_orth
  have hpyth := signedL2Norm_add_sq_of_signedInner_eq_zero hmod_orth
  rw [add_sub_cancel] at hpyth
  have hl2_le : signedL2Norm (signedModSubmodule N νN) ≤
      signedL2Norm (signedModSubmodule N P.toProbDist) := by
    rw [← sq_le_sq₀ (signedL2Norm_nonneg _) (signedL2Norm_nonneg _), hpyth]
    linarith [sq_nonneg
      (signedL2Norm (signedModSubmodule N P.toProbDist - signedModSubmodule N νN))]
  have hprob : signedL2Norm (signedModSubmodule N P.toProbDist) ≤ 1 := by
    rw [signedModSubmodule_def, ← toProbDist_map]
    exact signedL2Norm_toProbDist_le_one _
  calc
    Real.sqrt (Nat.card (M ⧸ N) : ℝ) * signedL2Norm (signedModSubmodule N νN)
        ≤ Real.sqrt (Nat.card (M ⧸ N) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (hl2_le.trans hprob) (Real.sqrt_nonneg _)
    _ = Real.sqrt (Nat.card (M ⧸ N) : ℝ) := mul_one _

section CosetRandomization

/-- Coset randomization $\mathbf{v} + B$ for $\mathbf{v} \sim P$ and independent uniform $B$. -/
noncomputable def pmfAddUniformSubmodule {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [Finite M] (B : Submodule R M) (P : PMF M) : PMF M :=
  P.bind fun v ↦ (uniformOfFinite B).map fun b ↦ v + b.1

lemma pmfAddUniformSubmodule_def {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [Finite M] (B : Submodule R M) (P : PMF M) :
    pmfAddUniformSubmodule B P = P.bind fun v ↦ (uniformOfFinite B).map fun b ↦ v + b.1 := rfl

@[simp, grind =]
theorem toProbDist_pmfAddUniformSubmodule {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [Finite M] (B : Submodule R M) (P : PMF M) :
    (pmfAddUniformSubmodule B P).toProbDist = cosetAvgProj B P.toProbDist := by
  classical
  cases nonempty_fintype M
  cases nonempty_fintype B
  ext x
  rw [PMF.toProbDist_apply, pmfAddUniformSubmodule_def, PMF.bind_apply, tsum_fintype,
    cosetAvgProj_apply, tsum_fintype]
  have hterm : ∀ v : M,
      P v * ((uniformOfFinite B).map fun b ↦ v + b.1) x =
        if x - v ∈ B then P v * (Nat.card B : ℝ≥0∞)⁻¹ else 0 := by
    intro v
    rw [PMF.map_apply, tsum_fintype]
    by_cases hv : x - v ∈ B
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv h)]
      have huniq : ∑ b : B, (if x = v + b.1 then uniformOfFinite B b else 0) =
          (Nat.card B : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_eq_single ⟨x - v, hv⟩]
        · have hsub : v + (⟨x - v, hv⟩ : B).1 = x := add_sub_cancel v x
          rw [hsub, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), uniformOfFinite_apply]
        · intro b _ hb
          have hne : x ≠ v + b.1 := fun heq ↦ hb (Subtype.ext (by
            have h1 : x - v = b.1 := sub_eq_of_eq_add' heq
            exact h1.symm))
          simp [hne]
        · simp
      rw [huniq]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv)]
      have h0 : ∑ b : B, (if x = v + b.1 then uniformOfFinite B b else 0) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          have hne : x ≠ v + b.1 := fun heq ↦ hv (by rw [heq, add_sub_cancel_left]; exact b.2)
          simp [hne]
      rw [h0, mul_zero]
  simp_rw [hterm]
  rw [ENNReal.toReal_sum fun v _ ↦ by
    split_ifs
    · exact ENNReal.mul_ne_top (P.apply_ne_top v) (ENNReal.inv_ne_top.mpr (by
        exact_mod_cast Nat.card_pos.ne'))
    · simp]
  have h1 : ∀ v : M, (if x - v ∈ B then P v * (Nat.card B : ℝ≥0∞)⁻¹ else 0).toReal =
      if x - v ∈ B then P.toProbDist v * (Nat.card B : ℝ)⁻¹ else 0 := fun v ↦ by
    split_ifs
    · simp [PMF.toProbDist_apply, ENNReal.toReal_mul]
    · simp
  simp_rw [h1]
  rw [← Finset.sum_filter]
  have hbij : (∑ v ∈ Finset.univ.filter (fun v : M ↦ x - v ∈ B),
      P.toProbDist v * (Nat.card B : ℝ)⁻¹) =
      ∑ b : B, P.toProbDist (x + b.1) * (Nat.card B : ℝ)⁻¹ := by
    refine Finset.sum_bij (fun v hv ↦ ⟨-(x - v), by
      have hm := (Finset.mem_filter.mp hv).2
      have hneg : -(x - v) = v - x := by abel
      exact hneg ▸ (neg_mem_submodule_of_finite B hm)⟩) ?_ ?_ ?_ ?_
    · intro v _; exact Finset.mem_univ _
    · intro v₁ _ v₂ _ h
      have h' : -(x - v₁) = -(x - v₂) := congr_arg Subtype.val h
      have h'' : v₁ - x = v₂ - x := by simpa [neg_sub] using h'
      exact sub_left_injective (b := x) h''
    · intro b _
      refine ⟨x + b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext ?_⟩
      · rw [sub_add_cancel_left]; exact neg_mem_submodule_of_finite B b.2
      · simp [sub_add_cancel_left]
    · intro v _; have hsub : v = x + -(x - v) := by abel
      rw [← hsub]
  rw [hbij, ← Finset.sum_mul, mul_comm]

@[simp, grind =]
theorem pmfAddUniformSubmodule_uniformOfFinite {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] [Finite M] (B : Submodule R M) :
    pmfAddUniformSubmodule B (uniformOfFinite M) = uniformOfFinite M := by
  apply toProbDist_injective
  rw [toProbDist_pmfAddUniformSubmodule]
  have hconst : (uniformOfFinite M).toProbDist ∈ cosetConstSubspace R B := by
    intro x b; rw [toProbDist_uniformOfFinite, toProbDist_uniformOfFinite]
  exact cosetAvgProj_eq_self_of_mem_cosetConstSubspace hconst

theorem pmfTvDist_pmfAddUniformSubmodule {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] [Finite M] (B : Submodule R M) (P Q : PMF M) :
    pmfTvDist (pmfAddUniformSubmodule B P) (pmfAddUniformSubmodule B Q) =
      signedL1Norm (cosetAvgProj B (P.toProbDist - Q.toProbDist)) := by
  rw [pmfTvDist_def, toProbDist_pmfAddUniformSubmodule, toProbDist_pmfAddUniformSubmodule, map_sub]

end CosetRandomization

end Papers.arxiv_2601_10821
