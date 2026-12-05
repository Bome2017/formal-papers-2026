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

public import Papers.arxiv_2601_10821.DualizingModule

import Mathlib.RingTheory.Ideal.Operations

/-!
# Dualizing-Orbit Fourier Decomposition, Isotypic Components, and Central Inequalities

Formalizes the $R^\times$-orbit Fourier decomposition (`thm:centraltheorem`,
`cor:chidecomposition`), isotypic Fourier components $W(M, I)$ (`thm:twodecompositions`),
the central $\ell^1$/$\ell^2$ inequality (`thm:maininequality`, `eqn:centralinequality`, and its
$W(M / I M, I (M / I M))$ Remark), uniform component $\ell^1$ bounds (`lem:secondinequality`,
`lem:measuresonmodules`), and `counterexample_measuresonmodules_unscaled`.

## Source correspondence

- `introduction.tex`
  (`thm:centraltheorem`, `eqn:decomposition:first`)
- `propertiesofomegai.tex` (`cor:chidecomposition`)
- `isotypicfouriercomponents.tex`
  (`W(M, I)`, `lem:twodecompositions`, `thm:twodecompositions`)
- `animportantinequality.tex`
  (`thm:maininequality`, `eqn:centralinequality`, Remark at lines 141–147)
- `Main_File.tex`
  (`lem:measuresonmodules` and Remark at lines 960–991; `lem:secondinequality` at lines 2589–2646)

## Formalization notes

- `Main_File.tex` (`lem:measuresonmodules`, `eqn:uniformestimate`, lines 978–981): the bound
  $\|\nu_\chi\|_1 \le \sqrt{|\mathrm{im}(\chi)|}$ fails for unscaled signed measures without a
  probability-measure or $\|\nu\|_1 \le 1$ hypothesis (`counterexample_measuresonmodules_unscaled`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2601_10821

section OrbitFourierDecomposition

variable (R M ω : Type*) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup ω] [Module R ω]

/-- The Fourier component subspace $V(M, \chi) = V(M, \ker \chi)$ indexed by an $R^\times$-orbit
$q \in \mathrm{Hom}_R(M, \omega) / R^\times$. -/
noncomputable def fourierOrbitSubspace (q : homUnitOrbit R M ω) : Submodule ℝ (M → ℝ) :=
  fourierComponentSubspace R q.ker

/-- Orthogonal projection $\nu \mapsto \nu_q$ onto $V(M, q)$. -/
noncomputable def fourierOrbitProj [Finite M] (q : homUnitOrbit R M ω) :
    (M → ℝ) →ₗ[ℝ] (M → ℝ) :=
  fourierComponentProj R q.ker

variable {R M ω}

lemma fourierOrbitSubspace_def (q : homUnitOrbit R M ω) :
    fourierOrbitSubspace R M ω q = fourierComponentSubspace R q.ker := rfl
lemma fourierOrbitProj_def [Finite M] (q : homUnitOrbit R M ω) :
    fourierOrbitProj R M ω q = fourierComponentProj R q.ker := rfl

/-- Theorem `thm:centraltheorem` (A): every measure in $V(M, \chi)$ is constant on
$\ker(\chi)$-cosets. -/
theorem fourierOrbitSubspace_le_cosetConstSubspace (q : homUnitOrbit R M ω) :
    fourierOrbitSubspace R M ω q ≤ cosetConstSubspace R q.ker :=
  fourierComponentSubspace_le_cosetConstSubspace q.ker

theorem fourierOrbitProj_mem [Finite M] (q : homUnitOrbit R M ω) (ν : M → ℝ) :
    fourierOrbitProj R M ω q ν ∈ fourierOrbitSubspace R M ω q :=
  fourierComponentProj_mem q.ker ν

/-- Bijection between $R^\times$-orbits $\mathrm{Hom}_R(M, \omega) / R^\times$ and submodules
$N \le M$ whose quotient $M / N$ is a Fourier module. -/
noncomputable def homUnitOrbitKerEquiv [IsLocalRing R] [Finite R] [Finite M]
    (hω : Module.IsCanonicalModule R ω) :
    homUnitOrbit R M ω ≃ {N : Submodule R M // IsFourierModule R (M ⧸ N)} :=
  Equiv.ofBijective
    (fun q ↦ ⟨q.ker, by
      obtain ⟨e⟩ := q.nonempty_quotKerEquivRange
      exact (isFourierModule_congr e).mpr ((isFourierModule_of_isCanonicalModule hω).submodule
        q.range)⟩)
    ⟨fun _ _ h ↦ homUnitOrbit.ker_injective hω (congrArg Subtype.val h),
     fun ⟨_, hN⟩ ↦
      let ⟨q, hq⟩ := homUnitOrbit.exists_ker_eq_of_isFourierModule hω hN; ⟨q, Subtype.ext hq⟩⟩

@[simp, grind =] lemma homUnitOrbitKerEquiv_apply_val [IsLocalRing R] [Finite R] [Finite M]
    (hω : Module.IsCanonicalModule R ω) (q : homUnitOrbit R M ω) :
    (homUnitOrbitKerEquiv hω q).1 = q.ker := rfl

/-- Theorem `thm:centraltheorem` (B): $V(M, \chi) \perp V(M, \chi')$ for distinct orbits. -/
theorem signedInner_eq_zero_of_mem_fourierOrbitSubspace [IsLocalRing R] [IsArtinianRing R]
    [Finite M] (hω : Module.IsCanonicalModule R ω) {q₁ q₂ : homUnitOrbit R M ω} (hne : q₁ ≠ q₂)
    {ν₁ ν₂ : M → ℝ} (hν₁ : ν₁ ∈ fourierOrbitSubspace R M ω q₁)
    (hν₂ : ν₂ ∈ fourierOrbitSubspace R M ω q₂) :
    signedInner ν₁ ν₂ = 0 :=
  signedInner_eq_zero_of_mem_fourierComponentSubspace
    (fun h ↦ hne (homUnitOrbit.ker_injective hω h)) hν₁ hν₂

/-- Theorem `thm:centraltheorem` (C) & Corollary `cor:chidecomposition`: internal direct sum
$\mathcal{P}(M) = \bigoplus_{\chi \in \mathrm{Hom}_R(M, \omega) / R^\times} V(M, \chi)$. -/
theorem isInternal_fourierOrbitSubspace [IsLocalRing R] [Finite R] [Finite M]
    (hω : Module.IsCanonicalModule R ω) :
    let _ : DecidableEq (homUnitOrbit R M ω) := Classical.typeDecidableEq _
    DirectSum.IsInternal (fourierOrbitSubspace R M ω) := by
  let _ : DecidableEq (homUnitOrbit R M ω) := Classical.typeDecidableEq _
  let _ : DecidableEq {N : Submodule R M // IsFourierModule R (M ⧸ N)} :=
    Classical.typeDecidableEq _
  let e := homUnitOrbitKerEquiv (M := M) hω
  have hint := isInternal_fourierComponentSubspace_isFourierModule (R := R) (M := M)
  have hind : iSupIndep (fourierOrbitSubspace R M ω) := by
    rw [iSupIndep_def]; intro q
    rw [disjoint_iff, Submodule.eq_bot_iff]; intro ν ⟨hνq, hνo⟩
    have h2 : ν ∈ ⨆ N ≠ e q, fourierComponentSubspace R N.1 :=
      (iSup_le fun q' ↦ iSup_le fun hne ↦ le_iSup₂
        (f := fun N _ ↦ fourierComponentSubspace R N.1) (e q') (fun he ↦ hne (e.injective he))) hνo
    have hbot := disjoint_iff.mp (iSupIndep_def.mp hint.submodule_iSupIndep (e q))
    have hmem : ν ∈ fourierComponentSubspace R (e q).1 ⊓
        ⨆ N ≠ e q, fourierComponentSubspace R N.1 := ⟨hνq, h2⟩
    rwa [hbot, Submodule.mem_bot] at hmem
  have htop : (⨆ q : homUnitOrbit R M ω, fourierOrbitSubspace R M ω q) = ⊤ := by
    rw [← hint.submodule_iSup_eq_top]
    refine le_antisymm (iSup_le fun q ↦ le_iSup
      (fun N : {N : Submodule R M // IsFourierModule R (M ⧸ N)} ↦ fourierComponentSubspace R N.1)
      (e q)) (iSup_le fun N ↦ ?_)
    have hle := le_iSup (fourierOrbitSubspace R M ω) (e.symm N)
    rwa [fourierOrbitSubspace_def, show (e.symm N).ker = (e (e.symm N)).1 from rfl,
      e.apply_symm_apply] at hle
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop

/-- Explicit orbit Fourier decomposition $\nu = \sum_q \nu_q$ (`cor:chidecomposition`). -/
theorem sum_fourierOrbitProj [IsLocalRing R] [Finite R] [Finite M]
    (hω : Module.IsCanonicalModule R ω) [Fintype (homUnitOrbit R M ω)] (ν : M → ℝ) :
    (∑ q : homUnitOrbit R M ω, fourierOrbitProj R M ω q ν) = ν := by
  classical
  have _ : Finite {N : Submodule R M // IsFourierModule R (M ⧸ N)} :=
    Finite.of_injective (fun N ↦ (N.1 : Set M)) (SetLike.coe_injective.comp Subtype.val_injective)
  cases nonempty_fintype {N : Submodule R M // IsFourierModule R (M ⧸ N)}
  rw [Fintype.sum_equiv (homUnitOrbitKerEquiv (M := M) hω) (fun q ↦ fourierOrbitProj R M ω q ν)
    (fun N ↦ fourierComponentProj R N.1 ν) (fun _ ↦ rfl)]
  simpa [tsum_fintype] using tsum_fourierComponentProj_isFourierModule (R := R) ν

/-- Remark (`Main_File.tex`, lines 984–991):
$\mathrm{proj}_N \nu = \sum_{N \le \ker \chi} \nu_\chi$. -/
theorem cosetAvgProj_eq_sum_fourierOrbitProj [IsLocalRing R] [Finite R] [Finite M]
    (hω : Module.IsCanonicalModule R ω) [Fintype (homUnitOrbit R M ω)]
    (N : Submodule R M) [DecidablePred fun q : homUnitOrbit R M ω ↦ N ≤ q.ker] (ν : M → ℝ) :
    cosetAvgProj N ν =
      ∑ q ∈ Finset.univ.filter (fun q : homUnitOrbit R M ω ↦ N ≤ q.ker),
        fourierOrbitProj R M ω q ν := by
  conv_lhs => rw [← sum_fourierOrbitProj hω ν]
  rw [map_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hNq : N ≤ q.ker
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hNq h), fourierOrbitProj_def]
    classical
    rw [cosetAvgProj_fourierComponentProj, ite_eq_left_iff.mpr (fun h ↦ absurd hNq h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hNq), fourierOrbitProj_def]
    exact cosetAvgProj_fourierComponentProj_of_not_le hNq ν

/-- When $\nu$ has total signed mass $0$, its trivial-orbit component $\nu_{[0]}$ vanishes. -/
theorem fourierOrbitProj_zero_of_signedTotalMass_eq_zero [Finite M] {ν : M → ℝ}
    (hν : signedTotalMass ν = 0) :
    fourierOrbitProj R M ω (homUnitOrbit.mk 0) ν = 0 := by
  have _ : Nonempty M := ⟨0⟩
  have hker : (homUnitOrbit.mk (0 : M →ₗ[R] ω)).ker = ⊤ := by
    rw [homUnitOrbit.ker_mk, LinearMap.ker_zero]
  have hmem : fourierOrbitProj R M ω (homUnitOrbit.mk 0) ν ∈ cosetConstSubspace R ⊤ := by
    simpa [hker] using fourierOrbitSubspace_le_cosetConstSubspace (homUnitOrbit.mk 0)
      (fourierOrbitProj_mem (homUnitOrbit.mk 0) ν)
  have hconst : ∀ x y : M, fourierOrbitProj R M ω (homUnitOrbit.mk 0) ν x =
      fourierOrbitProj R M ω (homUnitOrbit.mk 0) ν y := fun x y ↦ by
    simpa [add_sub_cancel] using hmem y ⟨x - y, Submodule.mem_top⟩
  have h1_mem : (fun _ : M ↦ (1 : ℝ)) ∈ fourierComponentSubspace R (⊤ : Submodule R M) := by
    rw [fourierComponentSubspace_top]; intro _ _; rfl
  have hdiff_orth : signedInner (fun _ : M ↦ (1 : ℝ)) (ν -
      fourierComponentProj R (⊤ : Submodule R M) ν) = 0 := by
    rw [signedInner_comm]
    have h0 := signedInner_fourierComponentProj_sub (R := R) (⊤ : Submodule R M) ν
    have hsub := fourierComponentProj_mem (R := R) (⊤ : Submodule R M) ν
    classical
    have hfin_sub : Finite (Submodule R M) :=
      Finite.of_injective (SetLike.coe : Submodule R M → Set M) SetLike.coe_injective
    cases nonempty_fintype (Submodule R M)
    have hdecomp : ν - fourierComponentProj R (⊤ : Submodule R M) ν =
        ∑ N ∈ Finset.univ.erase (⊤ : Submodule R M), fourierComponentProj R N ν := by
      have h := (sum_fourierComponentProj (R := R) ν).symm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⊤ : Submodule R M))] at h
      simpa using congrArg (· - fourierComponentProj R (⊤ : Submodule R M) ν) h
    rw [hdecomp, signedInner_sum_left]; exact Finset.sum_eq_zero fun N hN ↦
      signedInner_eq_zero_of_mem_fourierComponentSubspace (Finset.ne_of_mem_erase hN)
        (fourierComponentProj_mem N ν) h1_mem
  have h1_sub : signedTotalMass (ν - fourierComponentProj R (⊤ : Submodule R M) ν) = 0 := by
    simpa [signedInner_def, signedTotalMass_def] using hdiff_orth
  rw [signedTotalMass_sub, hν, zero_sub, neg_eq_zero] at h1_sub
  have htot : signedTotalMass (fourierOrbitProj R M ω (homUnitOrbit.mk 0) ν) = 0 := by
    simpa [fourierOrbitProj_def, hker] using h1_sub
  cases nonempty_fintype M; rw [signedTotalMass_eq_sum] at htot; ext x
  have hsum : (∑ y : M, fourierOrbitProj R M ω (homUnitOrbit.mk 0) ν y) =
      (Nat.card M : ℝ) * fourierOrbitProj R M ω (homUnitOrbit.mk 0) ν x := by
    simp_rw [fun y ↦ hconst y x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
  rw [hsum] at htot
  exact (mul_eq_zero.mp htot).resolve_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

end OrbitFourierDecomposition

section IsotypicComponents

/-- The isotypic Fourier subspace $W(M, I M) = \mathcal{P}(M, I M) \cap \bigcap_{I < J}
\ker(\mathrm{proj}_{J M})$ (`isotypicfouriercomponents.tex`, lines 47–56). -/
noncomputable def isotypicSubspace (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]
    (I : Ideal R) : Submodule ℝ (M → ℝ) :=
  cosetConstSubspace R (I • ⊤) ⊓
    ⨅ (J : Ideal R) (_ : I < J), LinearMap.ker (cosetAvgProj (J • (⊤ : Submodule R M)))

section IsotypicBasic
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

lemma isotypicSubspace_def (I : Ideal R) :
    isotypicSubspace R M I = cosetConstSubspace R (I • ⊤) ⊓
      ⨅ (J : Ideal R) (_ : I < J), LinearMap.ker (cosetAvgProj (J • (⊤ : Submodule R M))) := rfl
@[simp, grind =] lemma mem_isotypicSubspace_iff {I : Ideal R} {ν : M → ℝ} :
    ν ∈ isotypicSubspace R M I ↔
      ν ∈ cosetConstSubspace R (I • ⊤) ∧
        ∀ J : Ideal R, I < J → cosetAvgProj (J • (⊤ : Submodule R M)) ν = 0 := by
  simp [isotypicSubspace_def, Submodule.mem_iInf]
lemma isotypicSubspace_le_cosetConstSubspace (I : Ideal R) :
    isotypicSubspace R M I ≤ cosetConstSubspace R (I • ⊤) := inf_le_left
lemma mem_isotypicSubspace_bot_iff {ν : M → ℝ} :
    ν ∈ isotypicSubspace R M (⊥ : Ideal R) ↔
      ∀ J : Ideal R, J ≠ ⊥ → cosetAvgProj (J • (⊤ : Submodule R M)) ν = 0 := by
  simp [bot_lt_iff_ne_bot]

/-- Orthogonality of distinct isotypic components $W(M, I M) \perp W(M, I' M)$ for $I \ne I'$
(`isotypicfouriercomponents.tex`, lines 59–84). -/
theorem signedInner_eq_zero_of_mem_isotypicSubspace [Finite M] {I I' : Ideal R} (hne : I ≠ I')
    {w w' : M → ℝ} (hw : w ∈ isotypicSubspace R M I) (hw' : w' ∈ isotypicSubspace R M I') :
    signedInner w w' = 0 := by
  rw [mem_isotypicSubspace_iff] at hw hw'
  have hsup : (I ⊔ I') • (⊤ : Submodule R M) = (I • ⊤) ⊔ (I' • ⊤) := Submodule.sup_smul I I' ⊤
  rcases lt_or_eq_of_le (le_sup_left : I ≤ I ⊔ I') with h1 | h1
  · rw [← cosetAvgProj_eq_self_of_mem_cosetConstSubspace hw.1,
      ← cosetAvgProj_eq_self_of_mem_cosetConstSubspace hw'.1, ← signedInner_cosetAvgProj_left,
      cosetAvgProj_cosetAvgProj, sup_comm, ← hsup, hw.2 (I ⊔ I') h1, signedInner_zero_left]
  · rcases lt_or_eq_of_le (le_sup_right : I' ≤ I ⊔ I') with h2 | h2
    · rw [← cosetAvgProj_eq_self_of_mem_cosetConstSubspace hw.1,
        ← cosetAvgProj_eq_self_of_mem_cosetConstSubspace hw'.1, signedInner_cosetAvgProj_left,
        cosetAvgProj_cosetAvgProj, ← hsup, hw'.2 (I ⊔ I') h2, signedInner_zero_right]
    · exact absurd (h1.trans h2.symm) hne

end IsotypicBasic

private lemma ideal_smul_le_of_quotEquivDualizing {R M ω : Type*} [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] [AddCommGroup M] [Module R M] [AddCommGroup ω] [Module R ω]
    (hω : Module.IsCanonicalModule R ω) {N : Submodule R M} {I : Ideal R}
    (e : (M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I) (J : Ideal R) :
    J • (⊤ : Submodule R M) ≤ N ↔ J ≤ I := by
  have hann : (⊤ : Submodule R (M ⧸ N)).annihilator = I := by
    rw [← annihilator_dualizingSubmodule hω I]
    ext r; simp only [Submodule.mem_annihilator]
    refine ⟨fun h y hy ↦ ?_, fun h x _ ↦ ?_⟩
    · have h0 : e (r • e.symm ⟨y, hy⟩) = e 0 := congrArg e (h (e.symm ⟨y, hy⟩) trivial)
      rw [map_smul, e.apply_symm_apply, map_zero] at h0; exact congrArg Subtype.val h0
    · exact e.injective (by simpa [map_smul] using Subtype.ext (h (e x).1 (e x).2))
  refine ⟨fun hJ r hr ↦ ?_, fun hJ ↦ Submodule.smul_le.mpr fun r hr x _ ↦ ?_⟩
  · rw [← hann, Submodule.mem_annihilator]; intro q _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hJ (Submodule.smul_mem_smul hr Submodule.mem_top)
  · have hrI : r ∈ (⊤ : Submodule R (M ⧸ N)).annihilator := hann ▸ hJ hr
    rw [← Submodule.Quotient.mk_eq_zero N, Submodule.Quotient.mk_smul]
    exact Submodule.mem_annihilator.mp hrI (Submodule.Quotient.mk x) trivial

/-- Lemma `lem:twodecompositions` (`isotypicfouriercomponents.tex`, lines 109–129):
if $M / N \simeq_R \omega_I$, then $V(M, N) \le W(M, I M)$. -/
theorem fourierComponentSubspace_le_isotypicSubspace {R M ω : Type*} [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] [AddCommGroup M] [Module R M] [Finite M] [AddCommGroup ω] [Module R ω]
    (hω : Module.IsCanonicalModule R ω) {N : Submodule R M} {I : Ideal R}
    (he : Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)) :
    fourierComponentSubspace R N ≤ isotypicSubspace R M I := by
  obtain ⟨e⟩ := he
  have hle_N := ideal_smul_le_of_quotEquivDualizing hω e
  intro ν hν; rw [mem_isotypicSubspace_iff]
  refine ⟨cosetConstSubspace_antitone ((hle_N I).mpr le_rfl)
    (fourierComponentSubspace_le_cosetConstSubspace N hν), fun J hJ ↦ ?_⟩
  have hnot : ¬ J • (⊤ : Submodule R M) ≤ N := fun hle ↦ hJ.not_ge ((hle_N J).mp hle)
  rw [← LinearMap.mem_ker, mem_ker_cosetAvgProj_iff]; intro μ hμ
  rw [← iSup_fourierComponentSubspace_ge_eq (R := R) (J • (⊤ : Submodule R M))] at hμ
  let φ : (M → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ signedInner ν x, map_add' := signedInner_add_right ν
      map_smul' := fun c a ↦ by simp [signedInner_smul_right] }
  exact (iSup_le fun N' μ' hμ' ↦ signedInner_eq_zero_of_mem_fourierComponentSubspace
    (fun heq ↦ hnot (by rw [heq]; exact N'.2)) hν hμ' : _ ≤ LinearMap.ker φ) hμ

/-- Orthogonality & spanning decomposition $\mathcal{P}(M) = \bigoplus_I W(M, I M)$
(`isotypicfouriercomponents.tex`, lines 87–91). -/
theorem isInternal_isotypicSubspace {R M ω : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [AddCommGroup M] [Module R M] [Finite M] [AddCommGroup ω] [Module R ω]
    (hω : Module.IsCanonicalModule R ω) :
    let _ : DecidableEq (Ideal R) := Classical.typeDecidableEq _
    DirectSum.IsInternal (isotypicSubspace R M) := by
  let _ : DecidableEq (Ideal R) := Classical.typeDecidableEq _
  have hind : iSupIndep (isotypicSubspace R M) := by
    rw [iSupIndep_def]; intro I
    rw [disjoint_iff, Submodule.eq_bot_iff]; intro w ⟨hwI, hw_other⟩
    let φ : (M → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ signedInner w x, map_add' := signedInner_add_right w
        map_smul' := fun c a ↦ by simp [signedInner_smul_right] }
    have hle_ker : (⨆ I' ≠ I, isotypicSubspace R M I') ≤ LinearMap.ker φ :=
      iSup_le fun I' ↦ iSup_le fun hne w' hw' ↦
        signedInner_eq_zero_of_mem_isotypicSubspace hne.symm hwI hw'
    exact signedInner_self_eq_zero_iff.mp (hle_ker hw_other)
  have htop : (⨆ I : Ideal R, isotypicSubspace R M I) = ⊤ := by
    let _ : DecidableEq {N : Submodule R M // IsFourierModule R (M ⧸ N)} :=
      Classical.typeDecidableEq _
    rw [eq_top_iff, ← (isInternal_fourierComponentSubspace_isFourierModule (R := R)
      (M := M)).submodule_iSup_eq_top]
    refine iSup_le fun ⟨N, hN⟩ ↦ ?_
    have _ : Finite (M ⧸ N) := Finite.of_surjective _ (Submodule.mkQ_surjective N)
    obtain ⟨I, ⟨e⟩⟩ := (isFourierModule_iff_exists_linearEquiv_dualizingSubmodule hω).mp hN
    exact (fourierComponentSubspace_le_isotypicSubspace hω ⟨e⟩).trans
      (le_iSup (isotypicSubspace R M) I)
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop

/-- Theorem `thm:twodecompositions` (`isotypicfouriercomponents.tex`, lines 96–156):
$W(M, I M) = \bigoplus_{M / N \simeq_R \omega_I} V(M, N)$ as a supremum of submodules. -/
theorem isotypicSubspace_eq_iSup_fourierComponentSubspace {R M ω : Type*} [CommRing R]
    [IsLocalRing R] [Finite R] [AddCommGroup M] [Module R M] [Finite M]
    [AddCommGroup ω] [Module R ω] (hω : Module.IsCanonicalModule R ω) (I : Ideal R) :
    isotypicSubspace R M I =
      ⨆ N : {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)},
        fourierComponentSubspace R N.1 := by
  classical
  let _ : DecidableEq (Ideal R) := Classical.typeDecidableEq _
  let S : Ideal R → Submodule ℝ (M → ℝ) := fun J ↦
    ⨆ N : {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω J)},
      fourierComponentSubspace R N.1
  have hle : ∀ J : Ideal R, S J ≤ isotypicSubspace R M J := fun J ↦
    iSup_le fun N ↦ fourierComponentSubspace_le_isotypicSubspace hω N.2
  refine le_antisymm (fun w hw ↦ ?_) (hle I)
  have hS_top : (⨆ J : Ideal R, S J) = ⊤ := by
    let _ : DecidableEq {N : Submodule R M // IsFourierModule R (M ⧸ N)} :=
      Classical.typeDecidableEq _
    rw [eq_top_iff, ← (isInternal_fourierComponentSubspace_isFourierModule (R := R)
      (M := M)).submodule_iSup_eq_top]
    refine iSup_le fun ⟨N, hN⟩ ↦ ?_
    have _ : Finite (M ⧸ N) := Finite.of_surjective _ (Submodule.mkQ_surjective N)
    obtain ⟨J, ⟨e⟩⟩ := (isFourierModule_iff_exists_linearEquiv_dualizingSubmodule hω).mp hN
    exact (le_iSup (fun N' : {N' : Submodule R M //
      Nonempty ((M ⧸ N') ≃ₗ[R] dualizingSubmodule R ω J)} ↦ fourierComponentSubspace R N'.1)
      ⟨N, ⟨e⟩⟩).trans (le_iSup S J)
  have hintW := isInternal_isotypicSubspace (M := M) hω
  let eS := LinearEquiv.ofBijective (DirectSum.coeLinearMap S)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (hintW.submodule_iSupIndep.mono hle) hS_top)
  let d := eS.symm w
  have hw_sum : (∑ J ∈ d.support, (d J : M → ℝ)) = w := by
    have h2 := congrArg (DirectSum.coeLinearMap S) (DirectSum.sum_support_of d)
    rw [map_sum] at h2
    have hsum_coe : (∑ J ∈ d.support, DirectSum.coeLinearMap S
        (DirectSum.of (fun i ↦ S i) J (d J))) = ∑ J ∈ d.support, (d J : M → ℝ) :=
      Finset.sum_congr rfl fun J _ ↦ DirectSum.coeLinearMap_of S J (d J)
    exact hsum_coe.symm.trans (h2.trans (eS.apply_symm_apply w))
  have hzero : ∀ J ∈ d.support, J ≠ I → (d J : M → ℝ) = 0 := fun J _ hJI ↦ by
    have hinner : signedInner (d J : M → ℝ) w = 0 :=
      signedInner_eq_zero_of_mem_isotypicSubspace hJI (hle J (d J).2) hw
    have hsum_orth : signedInner (d J : M → ℝ) (∑ K ∈ d.support.erase J, (d K : M → ℝ)) = 0 := by
      rw [signedInner_sum_right]; exact Finset.sum_eq_zero fun K hK ↦
        signedInner_eq_zero_of_mem_isotypicSubspace (Finset.ne_of_mem_erase hK).symm
          (hle J (d J).2) (hle K (d K).2)
    have hsplit : w = (d J : M → ℝ) + ∑ K ∈ d.support.erase J, (d K : M → ℝ) := by
      rw [← hw_sum, Finset.add_sum_erase d.support (fun K ↦ (d K : M → ℝ)) ‹_›]
    rw [hsplit, signedInner_add_right, hsum_orth, add_zero, signedInner_self_eq_zero_iff] at hinner
    exact hinner
  have hw_eq : w = (d I : M → ℝ) := by
    rw [← hw_sum]
    by_cases hI : I ∈ d.support
    · rw [← Finset.add_sum_erase d.support _ hI, Finset.sum_eq_zero (fun J hJ ↦
        hzero J (Finset.mem_of_mem_erase hJ) (Finset.ne_of_mem_erase hJ)), add_zero]
    · rw [Finset.sum_eq_zero (fun J hJ ↦ hzero J hJ (fun h ↦ hI (h ▸ hJ))),
        DFinsupp.notMem_support_iff.mp hI]; rfl
  exact hw_eq ▸ (d I).2

/-- Internal direct sum decomposition of $W(M, I M)$ into its Fourier components
$V(M, N)$ with $M / N \simeq_R \omega_I$ (`thm:twodecompositions`). -/
theorem isInternal_fourierComponentSubspace_of_isotypic {R M ω : Type*} [CommRing R]
    [IsLocalRing R] [Finite R] [AddCommGroup M] [Module R M] [Finite M]
    [AddCommGroup ω] [Module R ω] (hω : Module.IsCanonicalModule R ω) (I : Ideal R) :
    let _ : DecidableEq {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)} :=
      Classical.typeDecidableEq _
    DirectSum.IsInternal (fun N : {N : Submodule R M //
      Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)} ↦
      (fourierComponentSubspace R N.1).comap (isotypicSubspace R M I).subtype) := by
  let _ : DecidableEq {N : Submodule R M //
    Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)} := Classical.typeDecidableEq _
  let S := {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)}
  have hle : ∀ N : S, fourierComponentSubspace R N.1 ≤ isotypicSubspace R M I := fun N ↦
    fourierComponentSubspace_le_isotypicSubspace hω N.2
  have hind : iSupIndep fun N : S ↦
      (fourierComponentSubspace R N.1).comap (isotypicSubspace R M I).subtype := by
    rw [iSupIndep_def]; intro N
    rw [disjoint_iff, Submodule.eq_bot_iff]; intro ⟨x, _⟩ ⟨hxN, hxother⟩
    let φ : isotypicSubspace R M I →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ signedInner x y.1
        map_add' := fun a b ↦ signedInner_add_right x a.1 b.1
        map_smul' := fun c a ↦ by simp [signedInner_smul_right] }
    have hker : (⨆ N' ≠ N, (fourierComponentSubspace R N'.1).comap
        (isotypicSubspace R M I).subtype) ≤ LinearMap.ker φ :=
      iSup_le fun N' ↦ iSup_le fun hne ⟨y, _⟩ hyN' ↦
        signedInner_eq_zero_of_mem_fourierComponentSubspace (fun h ↦ hne (Subtype.ext h.symm))
          hxN hyN'
    exact Subtype.ext (signedInner_self_eq_zero_iff.mp (hker hxother))
  have htop : (⨆ N : S,
      (fourierComponentSubspace R N.1).comap (isotypicSubspace R M I).subtype) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨w, hw⟩ _
    have hw_sup : w ∈ ⨆ N : S, fourierComponentSubspace R N.1 :=
      (isotypicSubspace_eq_iSup_fourierComponentSubspace hω I).le hw
    have hmem : (isotypicSubspace R M I).subtype ⟨w, hw⟩ ∈
        (⨆ N : S, (fourierComponentSubspace R N.1).comap (isotypicSubspace R M I).subtype).map
          (isotypicSubspace R M I).subtype := by
      rw [Submodule.map_iSup (f := (isotypicSubspace R M I).subtype)]
      have hcongr : (⨆ N : S, ((fourierComponentSubspace R N.1).comap
          (isotypicSubspace R M I).subtype).map (isotypicSubspace R M I).subtype) =
          ⨆ N : S, fourierComponentSubspace R N.1 :=
        iSup_congr fun N ↦ Submodule.map_comap_eq_self
          (by simpa [Submodule.range_subtype] using hle N)
      rw [hcongr]; exact hw_sup
    obtain ⟨y, hy, hyw⟩ := Submodule.mem_map.mp hmem
    exact (Submodule.subtype_injective _ hyw) ▸ hy
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop

/-- Orthogonal projection onto the isotypic component $W(M, I M)$, satisfying
$\mathrm{isotypicProj}(I, \nu) = \sum_{M / N \simeq_R \omega_I} \nu_N$
(`animportantinequality.tex`, lines 141–147). -/
noncomputable def isotypicProj {R M ω : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [AddCommGroup M] [Module R M] [Finite M] [AddCommGroup ω] [Module R ω]
    (hω : Module.IsCanonicalModule R ω) (I : Ideal R) : (M → ℝ) →ₗ[ℝ] (M → ℝ) :=
  let _ : DecidableEq (Ideal R) := Classical.typeDecidableEq _
  (isotypicSubspace R M I).subtype ∘ₗ
    DirectSum.component ℝ (Ideal R) (fun J ↦ isotypicSubspace R M J) I ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap (isotypicSubspace R M))
        (isInternal_isotypicSubspace (M := M) hω)).symm.toLinearMap

theorem isotypicProj_mem {R M ω : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [AddCommGroup M] [Module R M] [Finite M] [AddCommGroup ω] [Module R ω]
    (hω : Module.IsCanonicalModule R ω) (I : Ideal R) (ν : M → ℝ) :
    isotypicProj hω I ν ∈ isotypicSubspace R M I := Subtype.coe_prop _

theorem isotypicProj_of_mem {R M ω : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [AddCommGroup M] [Module R M] [Finite M] [AddCommGroup ω] [Module R ω]
    (hω : Module.IsCanonicalModule R ω) {I J : Ideal R} {ν : M → ℝ}
    (hν : ν ∈ isotypicSubspace R M J) :
    isotypicProj hω I ν = if J = I then ν else 0 := by
  let _ : DecidableEq (Ideal R) := Classical.typeDecidableEq _
  rw [isotypicProj, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  by_cases h : J = I
  · subst h
    have hcomp := (isInternal_isotypicSubspace (M := M) hω).ofBijective_coeLinearMap_of_mem
      (i := J) (x := ν) hν
    change ((DirectSum.component ℝ (Ideal R) (fun K ↦ isotypicSubspace R M K) J _ :
      isotypicSubspace R M J) : M → ℝ) = if J = J then ν else 0
    rw [← DirectSum.apply_eq_component, hcomp]; simp
  · have hcomp := (isInternal_isotypicSubspace (M := M) hω).ofBijective_coeLinearMap_of_mem_ne
      (i := J) (j := I) h (x := ν) hν
    change ((DirectSum.component ℝ (Ideal R) (fun K ↦ isotypicSubspace R M K) I _ :
      isotypicSubspace R M I) : M → ℝ) = if J = I then ν else 0
    rw [← DirectSum.apply_eq_component, hcomp]; simp [h]

theorem signedInner_isotypicProj_sub {R M ω : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [AddCommGroup M] [Module R M] [Finite M] [AddCommGroup ω] [Module R ω]
    (hω : Module.IsCanonicalModule R ω) (I : Ideal R) {w : M → ℝ}
    (hw : w ∈ isotypicSubspace R M I) (ν : M → ℝ) :
    signedInner w (ν - isotypicProj hω I ν) = 0 := by
  classical
  let _ : DecidableEq (Ideal R) := Classical.typeDecidableEq _
  let eW := LinearEquiv.ofBijective (DirectSum.coeLinearMap (isotypicSubspace R M))
    (isInternal_isotypicSubspace (M := M) hω)
  let d := eW.symm ν
  have hsum : ν = ∑ J ∈ d.support, (d J : M → ℝ) := by
    have h2 := congrArg (DirectSum.coeLinearMap (isotypicSubspace R M)) (DirectSum.sum_support_of d)
    rw [map_sum, show DirectSum.coeLinearMap (isotypicSubspace R M) d = ν from
      eW.apply_symm_apply ν] at h2
    exact h2.symm.trans (Finset.sum_congr rfl fun J _ ↦
      DirectSum.coeLinearMap_of (isotypicSubspace R M) J (d J))
  have hproj : isotypicProj hω I ν = (d I : M → ℝ) := rfl
  have hdiff : ν - isotypicProj hω I ν = ∑ J ∈ d.support.erase I, (d J : M → ℝ) := by
    rw [hproj]
    by_cases hI : I ∈ d.support
    · rw [hsum, ← Finset.add_sum_erase d.support _ hI, add_sub_cancel_left]
    · have hdI : (d I : M → ℝ) = 0 := by rw [DFinsupp.notMem_support_iff.mp hI]; rfl
      rw [hdI, sub_zero, Finset.erase_eq_of_notMem hI, ← hsum]
  rw [hdiff, signedInner_sum_right]
  exact Finset.sum_eq_zero fun J hJ ↦
    signedInner_eq_zero_of_mem_isotypicSubspace (Finset.ne_of_mem_erase hJ).symm hw (d J).2

theorem isotypicProj_eq_sum_fourierComponentProj {R M ω : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] [AddCommGroup M] [Module R M] [Finite M] [AddCommGroup ω] [Module R ω]
    (hω : Module.IsCanonicalModule R ω) (I : Ideal R)
    [Fintype {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)}]
    (ν : M → ℝ) :
    isotypicProj hω I ν =
      ∑ N : {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)},
        fourierComponentProj R N.1 ν := by
  classical
  have _ : Finite {N : Submodule R M // IsFourierModule R (M ⧸ N)} :=
    Finite.of_injective (fun N ↦ (N.1 : Set M)) (SetLike.coe_injective.comp Subtype.val_injective)
  cases nonempty_fintype {N : Submodule R M // IsFourierModule R (M ⧸ N)}
  have hdecomp : ν = ∑ N : {N : Submodule R M // IsFourierModule R (M ⧸ N)},
      fourierComponentProj R N.1 ν := by
    simpa [tsum_fintype] using (tsum_fourierComponentProj_isFourierModule (R := R) ν).symm
  conv_lhs => rw [hdecomp, map_sum]
  have hterm : ∀ N : {N : Submodule R M // IsFourierModule R (M ⧸ N)},
      isotypicProj hω I (fourierComponentProj R N.1 ν) =
        if Nonempty ((M ⧸ N.1) ≃ₗ[R] dualizingSubmodule R ω I) then
          fourierComponentProj R N.1 ν else 0 := fun N ↦ by
    have _ : Finite (M ⧸ N.1) := Finite.of_surjective _ (Submodule.mkQ_surjective N.1)
    obtain ⟨J, ⟨eJ⟩⟩ := (isFourierModule_iff_exists_linearEquiv_dualizingSubmodule hω).mp N.2
    rw [isotypicProj_of_mem hω (fourierComponentSubspace_le_isotypicSubspace hω ⟨eJ⟩
      (fourierComponentProj_mem N.1 ν))]
    by_cases hJI : J = I
    · have hne : Nonempty ((M ⧸ N.1) ≃ₗ[R] dualizingSubmodule R ω I) :=
        ⟨eJ.trans (LinearEquiv.ofEq _ _ (congrArg (dualizingSubmodule R ω) hJI))⟩
      simp [hJI, hne]
    · have hnot : ¬ Nonempty ((M ⧸ N.1) ≃ₗ[R] dualizingSubmodule R ω I) := fun ⟨eI⟩ ↦
        hJI (dualizingSubmodule_eq_of_linearEquiv hω ⟨eJ.symm.trans eI⟩)
      simp [hJI, hnot]
  simp_rw [hterm, ← Finset.sum_filter]
  let f : {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)} →
      {N : Submodule R M // IsFourierModule R (M ⧸ N)} := fun N ↦
    have _ : Finite (M ⧸ N.1) := Finite.of_surjective _ (Submodule.mkQ_surjective N.1)
    ⟨N.1, (isFourierModule_iff_exists_linearEquiv_dualizingSubmodule hω).mpr ⟨I, N.2⟩⟩
  symm; refine Finset.sum_bij (fun N _ ↦ f N) (fun N _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, N.2⟩) (fun _ _ _ _ h ↦ Subtype.ext (congrArg (·.1) h))
    (fun N hN ↦ ⟨⟨N.1, (Finset.mem_filter.mp hN).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

end IsotypicComponents

section MainInequality

private lemma signedInner_sum_self_eq_sum_sq {X ι : Type*} [Finite X] (s : Finset ι)
    (f : ι → X → ℝ) (horth : ∀ i j : ι, i ≠ j → signedInner (f i) (f j) = 0) :
    signedL2Norm (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, signedL2Norm (f i) ^ 2 := by
  classical
  rw [signedL2Norm_sq]; induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, signedInner_add_left, signedInner_add_right,
      signedInner_add_right, ih, signedL2Norm_sq]
    have hz : signedInner (f i) (∑ j ∈ s, f j) = 0 := by
      rw [signedInner_sum_right]
      exact Finset.sum_eq_zero fun j hj ↦ horth i j (fun h ↦ hi (h ▸ hj))
    rw [hz, signedInner_comm (∑ j ∈ s, f j), hz]; ring

private lemma signedModIdeal_eq_sum_le {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Finite M] (I : Ideal R) (ν : M → ℝ)
    [Fintype {N : Submodule R M // I • (⊤ : Submodule R M) ≤ N}] :
    signedModIdeal I ν =
      ∑ N : {N : Submodule R M // I • (⊤ : Submodule R M) ≤ N},
        signedModIdeal I (fourierComponentProj R N.1 ν) := by
  classical
  let L : Submodule R M := I • (⊤ : Submodule R M)
  rw [signedModIdeal_def, ← signedModSubmodule_cosetAvgProj L ν,
    ← signedModIdeal_def I (cosetAvgProj L ν)]
  have havg : cosetAvgProj L ν =
      ∑ N : {N : Submodule R M // L ≤ N}, fourierComponentProj R N.1 ν := by
    rw [tsum_fourierComponentProj_ge L ν, tsum_fintype]
  rw [havg, signedModIdeal_def, signedModSubmodule_def]; clear havg
  induction (Finset.univ : Finset {N : Submodule R M // L ≤ N}) using Finset.induction_on with
  | empty => simp [signedModIdeal_def, signedModSubmodule_def]
  | insert N s hN ih =>
    rw [Finset.sum_insert hN, Finset.sum_insert hN, signedPushforward_add, ih,
      signedModIdeal_def, signedModSubmodule_def]

private lemma signedInner_signedModIdeal_fourierComponentProj_eq_zero {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [Finite M] (I : Ideal R) {N₁ N₂ : Submodule R M}
    (h2 : I • (⊤ : Submodule R M) ≤ N₂) (hne : N₁ ≠ N₂) (ν : M → ℝ) :
    signedInner (signedModIdeal I (fourierComponentProj R N₁ ν))
      (signedModIdeal I (fourierComponentProj R N₂ ν)) = 0 := by
  have hc2 := cosetConstSubspace_antitone h2
    (fourierComponentSubspace_le_cosetConstSubspace N₂ (fourierComponentProj_mem N₂ ν))
  rw [signedModIdeal_def, signedModIdeal_def,
    signedInner_signedModSubmodule_of_mem_cosetConstSubspace hc2,
    signedInner_eq_zero_of_mem_fourierComponentSubspace hne (fourierComponentProj_mem _ _)
      (fourierComponentProj_mem _ _), mul_zero]

private lemma card_surjective_hom_le {R M ω : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [AddCommGroup M] [Module R M] [Finite M] [AddCommGroup ω] [Module R ω]
    (hω : Module.IsCanonicalModule R ω) (I : Ideal R)
    [Fintype {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)}] :
    Fintype.card {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)} *
        Nat.card (R ⧸ I)ˣ ≤
      Nat.card (M ⧸ (I • (⊤ : Submodule R M))) := by
  classical
  have _ : Finite ω := finite_of_isCanonicalModule hω
  let Q := M ⧸ (I • (⊤ : Submodule R M))
  have _ : Finite Q := Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have _ : Finite (Q →ₗ[R] dualizingSubmodule R ω I) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have _ : Finite (Q →ₗ[R] ω) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hcard_hom : Nat.card (Q →ₗ[R] dualizingSubmodule R ω I) ≤ Nat.card Q := by
    rw [← natCard_linearMap_dualizing_eq hω (M := Q)]
    exact Nat.card_le_card_of_injective
      (fun f : Q →ₗ[R] dualizingSubmodule R ω I ↦ (dualizingSubmodule R ω I).subtype ∘ₗ f)
      (fun f g h ↦ LinearMap.ext fun q ↦ Subtype.ext (DFunLike.congr_fun h q))
  let S := {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)}
  have hI_le : ∀ N : S, I • (⊤ : Submodule R M) ≤ N.1 := fun N ↦
    (ideal_smul_le_of_quotEquivDualizing hω (Classical.choice N.2) I).mpr le_rfl
  let φ' : S → (Q →ₗ[R] dualizingSubmodule R ω I) := fun N ↦
    (I • (⊤ : Submodule R M)).liftQ ((Classical.choice N.2).toLinearMap ∘ₗ N.1.mkQ)
      (fun x hx ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero N.1).mpr (hI_le N hx), map_zero])
  let inj : S × (R ⧸ I)ˣ → (Q →ₗ[R] dualizingSubmodule R ω I) := fun ⟨N, v⟩ ↦
    ((exists_unit_mk_eq I v).choose : R) • φ' N
  have hinj : Function.Injective inj := by
    rintro ⟨N₁, v₁⟩ ⟨N₂, v₂⟩ h
    have hker : ∀ N : S, ∀ v : (R ⧸ I)ˣ,
        LinearMap.ker ((dualizingSubmodule R ω I).subtype ∘ₗ (inj (N, v)) ∘ₗ
          (I • (⊤ : Submodule R M)).mkQ) = N.1 := fun N v ↦ by
      ext x; simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, inj,
        LinearMap.smul_apply, φ', SetLike.val_smul]
      let u := (exists_unit_mk_eq I v).choose
      change (u : R) • ((Classical.choice N.2 (N.1.mkQ x) : dualizingSubmodule R ω I) : ω) = 0 ↔
        x ∈ N.1
      rw [← Units.smul_def u, smul_eq_zero_iff_eq u, ZeroMemClass.coe_eq_zero,
        LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hN : N₁ = N₂ := Subtype.ext ((hker N₁ v₁).symm.trans (by rw [h]; exact hker N₂ v₂))
    subst hN
    have hdiff : ((exists_unit_mk_eq I v₁).choose : R) -
        ((exists_unit_mk_eq I v₂).choose : R) ∈ I := by
      suffices hmem : ((exists_unit_mk_eq I v₁).choose : R) -
          ((exists_unit_mk_eq I v₂).choose : R) ∈ (dualizingSubmodule R ω I).annihilator by
        rwa [annihilator_dualizingSubmodule hω I] at hmem
      rw [Submodule.mem_annihilator]; intro y hy
      obtain ⟨q, hq⟩ := (Classical.choice N₁.2).surjective ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective N₁.1 q
      have hx := congrArg Subtype.val (DFunLike.congr_fun h ((I • (⊤ : Submodule R M)).mkQ x))
      simp only [inj, LinearMap.smul_apply, φ', Submodule.liftQ_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, Submodule.mkQ_apply, SetLike.val_smul] at hx
      rw [show (Classical.choice N₁.2 (Submodule.Quotient.mk x) : ω) = y from
        congrArg Subtype.val hq] at hx
      rw [sub_smul, sub_eq_zero]; exact hx
    have hq : Ideal.Quotient.mk I ((exists_unit_mk_eq I v₁).choose : R) =
        Ideal.Quotient.mk I ((exists_unit_mk_eq I v₂).choose : R) := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hdiff
    exact Prod.ext rfl (Units.ext ((congrArg Units.val
      (exists_unit_mk_eq I v₁).choose_spec).symm.trans (hq.trans
      (congrArg Units.val (exists_unit_mk_eq I v₂).choose_spec))))
  have _ : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have _ : Finite (R ⧸ I)ˣ := Finite.of_injective Units.val (fun _ _ ↦ Units.ext)
  have hle_surj : Fintype.card S * Nat.card (R ⧸ I)ˣ ≤
      Nat.card (Q →ₗ[R] dualizingSubmodule R ω I) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_prod]
    exact Nat.card_le_card_of_injective inj hinj
  exact hle_surj.trans hcard_hom

private lemma main_inequality_algebra {R M ω : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [AddCommGroup M] [Module R M] [Finite M] [AddCommGroup ω] [Module R ω]
    (hω : Module.IsCanonicalModule R ω) (I : Ideal R)
    [Fintype {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)}]
    (ν : M → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∑ N : {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)},
      signedL2Norm (signedModIdeal I (fourierComponentProj R N.1 ν)) ^ 2 ≤ B ^ 2) :
    (Nat.card (M ⧸ (I • (⊤ : Submodule R M))) : ℝ)⁻¹ *
        ∑ N : {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)},
          signedL1Norm (fourierComponentProj R N.1 ν) ≤
      (Real.sqrt (Nat.card (R ⧸ I)ˣ : ℝ))⁻¹ * B := by
  let Q := M ⧸ (I • (⊤ : Submodule R M))
  have _ : Finite Q := Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have _ : Nonempty Q := ⟨0⟩
  let S := {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)}
  have hI_le : ∀ N : S, I • (⊤ : Submodule R M) ≤ N.1 := fun N ↦
    (ideal_smul_le_of_quotEquivDualizing hω (Classical.choice N.2) I).mpr le_rfl
  have hsum_le1 : ∑ N : S, signedL1Norm (fourierComponentProj R N.1 ν) ≤
      Real.sqrt (Nat.card Q : ℝ) *
        ∑ N : S, signedL2Norm (signedModIdeal I (fourierComponentProj R N.1 ν)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun N _ ↦ ?_
    have hconst : fourierComponentProj R N.1 ν ∈ cosetConstSubspace R (I • (⊤ : Submodule R M)) :=
      cosetConstSubspace_antitone (hI_le N)
        (fourierComponentSubspace_le_cosetConstSubspace N.1 (fourierComponentProj_mem N.1 ν))
    rw [signedModIdeal_def, ← signedL1Norm_signedModSubmodule_of_mem_cosetConstSubspace hconst]
    exact signedL1Norm_le_sqrt_card_mul_signedL2Norm _
  have hcs : (∑ N : S, signedL2Norm (signedModIdeal I (fourierComponentProj R N.1 ν))) ≤
      Real.sqrt (Fintype.card S : ℝ) *
        Real.sqrt (∑ N : S,
          signedL2Norm (signedModIdeal I (fourierComponentProj R N.1 ν)) ^ 2) := by
    have h := signedL1Norm_le_sqrt_card_mul_signedL2Norm
      (fun N : S ↦ signedL2Norm (signedModIdeal I (fourierComponentProj R N.1 ν)))
    rw [signedL1Norm_eq_sum, signedL2Norm_def, tsum_fintype, Nat.card_eq_fintype_card] at h
    have h_abs1 : (∑ N : S, |signedL2Norm (signedModIdeal I (fourierComponentProj R N.1 ν))|) =
        ∑ N : S, signedL2Norm (signedModIdeal I (fourierComponentProj R N.1 ν)) :=
      Finset.sum_congr rfl fun N _ ↦ abs_of_nonneg (signedL2Norm_nonneg _)
    rw [h_abs1] at h; exact h
  have hsqrt_le : Real.sqrt (∑ N : S,
      signedL2Norm (signedModIdeal I (fourierComponentProj R N.1 ν)) ^ 2) ≤ B :=
    (Real.sqrt_le_sqrt hbound).trans_eq (Real.sqrt_sq hB)
  have hcardQ_pos : (0 : ℝ) < Nat.card Q := Nat.cast_pos.mpr Nat.card_pos
  have _ : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have _ : Finite (R ⧸ I)ˣ := Finite.of_injective Units.val (fun _ _ ↦ Units.ext)
  have hunit_pos : (0 : ℝ) < Nat.card (R ⧸ I)ˣ := Nat.cast_pos.mpr Nat.card_pos
  have hfrac : Real.sqrt (Fintype.card S : ℝ) / Real.sqrt (Nat.card Q : ℝ) ≤
      (Real.sqrt (Nat.card (R ⧸ I)ˣ : ℝ))⁻¹ := by
    rw [← Real.sqrt_div (Nat.cast_nonneg _), ← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ hcardQ_pos]
    have hcard_le_nat : Fintype.card S * Nat.card (R ⧸ I)ˣ ≤ Nat.card Q :=
      card_surjective_hom_le hω I
    have hcard_le : (Fintype.card S : ℝ) * (Nat.card (R ⧸ I)ˣ : ℝ) ≤ Nat.card Q := by
      exact_mod_cast hcard_le_nat
    calc
      (Fintype.card S : ℝ)
          = (Fintype.card S : ℝ) * (Nat.card (R ⧸ I)ˣ : ℝ) * (Nat.card (R ⧸ I)ˣ : ℝ)⁻¹ := by
            field_simp
      _ ≤ (Nat.card Q : ℝ) * (Nat.card (R ⧸ I)ˣ : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hcard_le (inv_nonneg.mpr hunit_pos.le)
      _ = (Nat.card (R ⧸ I)ˣ : ℝ)⁻¹ * (Nat.card Q : ℝ) := mul_comm _ _
  calc
    (Nat.card Q : ℝ)⁻¹ * ∑ N : S, signedL1Norm (fourierComponentProj R N.1 ν)
        ≤ (Nat.card Q : ℝ)⁻¹ * (Real.sqrt (Nat.card Q : ℝ) *
            ∑ N : S, signedL2Norm (signedModIdeal I (fourierComponentProj R N.1 ν))) :=
          mul_le_mul_of_nonneg_left hsum_le1 (inv_nonneg.mpr hcardQ_pos.le)
    _ ≤ (Nat.card Q : ℝ)⁻¹ * (Real.sqrt (Nat.card Q : ℝ) * (Real.sqrt (Fintype.card S : ℝ) *
          Real.sqrt (∑ N : S,
            signedL2Norm (signedModIdeal I (fourierComponentProj R N.1 ν)) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _))
            (inv_nonneg.mpr hcardQ_pos.le)
    _ ≤ (Nat.card Q : ℝ)⁻¹ * (Real.sqrt (Nat.card Q : ℝ) * (Real.sqrt (Fintype.card S : ℝ) * B)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
            (inv_nonneg.mpr hcardQ_pos.le)
    _ = (Real.sqrt (Fintype.card S : ℝ) / Real.sqrt (Nat.card Q : ℝ)) * B := by
          have hsq : Real.sqrt (Nat.card Q : ℝ) ^ 2 = (Nat.card Q : ℝ) :=
            Real.sq_sqrt hcardQ_pos.le
          have hne : Real.sqrt (Nat.card Q : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hcardQ_pos
          field_simp; rw [hsq]
    _ ≤ (Real.sqrt (Nat.card (R ⧸ I)ˣ : ℝ))⁻¹ * B := mul_le_mul_of_nonneg_right hfrac hB

/-- **Theorem `thm:maininequality`** (`animportantinequality.tex`, `eqn:centralinequality`):
for a signed measure $\nu$ on $M$,
$\frac{1}{|M / I M|} \sum_{M / N \simeq_R \omega_I} \|\nu_N\|_1 \le
 \frac{1}{\sqrt{|(R / I)^\times|}} \|\nu \bmod I\|_2$. -/
theorem sum_signedL1Norm_fourierComponentProj_le {R M ω : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] [AddCommGroup M] [Module R M] [Finite M] [AddCommGroup ω] [Module R ω]
    (hω : Module.IsCanonicalModule R ω) (I : Ideal R)
    [Fintype {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)}]
    (ν : M → ℝ) :
    (Nat.card (M ⧸ (I • (⊤ : Submodule R M))) : ℝ)⁻¹ *
        ∑ N : {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)},
          signedL1Norm (fourierComponentProj R N.1 ν) ≤
      (Real.sqrt (Nat.card (R ⧸ I)ˣ : ℝ))⁻¹ * signedL2Norm (signedModIdeal I ν) := by
  classical
  have _ : Finite (M ⧸ (I • (⊤ : Submodule R M))) :=
    Finite.of_surjective _ (Submodule.mkQ_surjective _)
  refine main_inequality_algebra hω I ν (signedL2Norm (signedModIdeal I ν))
    (signedL2Norm_nonneg _) ?_
  have hfin_sub : Finite (Submodule R M) :=
    Finite.of_injective (SetLike.coe : Submodule R M → Set M) SetLike.coe_injective
  cases nonempty_fintype (Submodule R M)
  let _ : DecidablePred fun N : Submodule R M ↦ I • (⊤ : Submodule R M) ≤ N :=
    Classical.decPred _
  rw [signedModIdeal_eq_sum_le I ν, signedInner_sum_self_eq_sum_sq Finset.univ _
    (fun N₁ N₂ hne ↦ signedInner_signedModIdeal_fourierComponentProj_eq_zero I (N₁ := N₁.1) N₂.2
      (fun h ↦ hne (Subtype.ext h)) ν)]
  let emb : {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)} ↪
      {N : Submodule R M // I • (⊤ : Submodule R M) ≤ N} :=
    ⟨fun N ↦ ⟨N.1, (ideal_smul_le_of_quotEquivDualizing hω (Classical.choice N.2) I).mpr le_rfl⟩,
     fun _ _ h ↦ Subtype.ext (congrArg (fun x : {N : Submodule R M //
       I • (⊤ : Submodule R M) ≤ N} ↦ x.1) h)⟩
  have hsum_eq : (∑ N : {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)},
      signedL2Norm (signedModIdeal I (fourierComponentProj R N.1 ν)) ^ 2) =
      ∑ N ∈ Finset.univ.map emb,
        signedL2Norm (signedModIdeal I (fourierComponentProj R N.1 ν)) ^ 2 := by
    rw [Finset.sum_map]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hsum_eq]; exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)

/-- Orbit-indexed version of `thm:maininequality` (`Main_File.tex`, `eqn:finalequation`,
lines 1245–1259): summing over $q \in \mathrm{Hom}_R(M, \omega) / R^\times$ with
$\mathrm{im}(q) = \omega_I$. -/
theorem sum_surj_orbit_signedL1Norm_le {R M ω : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [AddCommGroup M] [Module R M] [Finite M] [AddCommGroup ω] [Module R ω]
    (hω : Module.IsCanonicalModule R ω) (I : Ideal R)
    [Fintype {q : homUnitOrbit R M ω // q.range = dualizingSubmodule R ω I}] (ν : M → ℝ) :
    (Nat.card (M ⧸ (I • (⊤ : Submodule R M))) : ℝ)⁻¹ *
        ∑ q : {q : homUnitOrbit R M ω // q.range = dualizingSubmodule R ω I},
          signedL1Norm (fourierOrbitProj R M ω q.1 ν) ≤
      (Real.sqrt (Nat.card (R ⧸ I)ˣ : ℝ))⁻¹ * signedL2Norm (signedModIdeal I ν) := by
  classical
  let S := {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)}
  have _ : Finite S :=
    Finite.of_injective (fun N ↦ (N.1 : Set M)) (SetLike.coe_injective.comp Subtype.val_injective)
  cases nonempty_fintype S
  let e : {q : homUnitOrbit R M ω // q.range = dualizingSubmodule R ω I} ≃ S :=
    Equiv.ofBijective
      (fun q ↦ ⟨q.1.ker,
        ⟨(Classical.choice q.1.nonempty_quotKerEquivRange).trans (LinearEquiv.ofEq _ _ q.2)⟩⟩)
      ⟨fun q₁ q₂ h ↦ Subtype.ext (homUnitOrbit.ker_injective hω (congrArg Subtype.val h)),
       fun ⟨N, hN⟩ ↦ by
        have _ : Finite (M ⧸ N) := Finite.of_surjective _ (Submodule.mkQ_surjective N)
        obtain ⟨q, hq⟩ := homUnitOrbit.exists_ker_eq_of_isFourierModule hω
          ((isFourierModule_congr (Classical.choice hN)).mpr
            (isFourierModule_dualizingSubmodule hω I))
        obtain ⟨eQ⟩ := q.nonempty_quotKerEquivRange
        have hr : q.range = dualizingSubmodule R ω I := by
          have hqJ := q.range_eq_dualizingSubmodule_annIdeal hω
          have hJI := dualizingSubmodule_eq_of_linearEquiv hω
            ⟨(LinearEquiv.ofEq _ _ hqJ.symm).trans
              (eQ.symm.trans ((Submodule.quotEquivOfEq _ _ hq).trans (Classical.choice hN)))⟩
          exact hqJ.trans (congrArg (dualizingSubmodule R ω) hJI)
        exact ⟨⟨q, hr⟩, Subtype.ext hq⟩⟩
  rw [Fintype.sum_equiv e (fun q ↦ signedL1Norm (fourierOrbitProj R M ω q.1 ν))
    (fun N ↦ signedL1Norm (fourierComponentProj R N.1 ν)) (fun _ ↦ rfl)]
  exact sum_signedL1Norm_fourierComponentProj_le hω I ν

private lemma signedModIdeal_fourierComponentProj_mem_fourierComponentSubspace {R M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [Finite M] {I : Ideal R} {N : Submodule R M}
    (hLN : I • (⊤ : Submodule R M) ≤ N) (ν : M → ℝ) :
    signedModIdeal I (fourierComponentProj R N ν) ∈
      fourierComponentSubspace R (N.map (I • (⊤ : Submodule R M)).mkQ) := by
  let L := I • (⊤ : Submodule R M)
  have _ : Finite (M ⧸ L) := Finite.of_surjective _ (Submodule.mkQ_surjective L)
  have hconst : fourierComponentProj R N ν ∈ cosetConstSubspace R L :=
    cosetConstSubspace_antitone hLN
      (fourierComponentSubspace_le_cosetConstSubspace N (fourierComponentProj_mem N ν))
  rw [mem_fourierComponentSubspace_iff]
  refine ⟨fun q k ↦ ?_, fun K' hK' ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective L q
    obtain ⟨n, hnN, hnk⟩ := Submodule.mem_map.mp k.2
    have hmk : L.mkQ x + k.1 = L.mkQ (x + n) := by rw [map_add, hnk]
    rw [hmk, signedModIdeal_def, signedModSubmodule_of_mem_cosetConstSubspace hconst,
      signedModSubmodule_of_mem_cosetConstSubspace hconst,
      (fourierComponentSubspace_le_cosetConstSubspace N (fourierComponentProj_mem N ν))
        x ⟨n, hnN⟩]
  · rw [← LinearMap.mem_ker, mem_ker_cosetAvgProj_iff]; intro μ hμ
    rw [signedModIdeal_def, signedModSubmodule_def, signedInner_signedPushforward_left]
    let N' : Submodule R M := K'.comap L.mkQ
    have hN_lt : N < N' := lt_of_le_of_ne
      (fun x hx ↦ hK'.le (Submodule.mem_map_of_mem hx))
      (fun heq ↦ hK'.ne (le_antisymm hK'.le fun q hq ↦ by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective L q
        have hxN' : x ∈ N' := hq; rw [← heq] at hxN'
        exact Submodule.mem_map_of_mem hxN'))
    have hpull : μ ∘ L.mkQ ∈ cosetConstSubspace R N' := fun x n' ↦ by
      simp only [Function.comp_apply, map_add]; exact hμ (L.mkQ x) ⟨L.mkQ n'.1, n'.2⟩
    exact (mem_fourierComponentSubspace_iff_signedInner_eq_zero.mp
      (fourierComponentProj_mem N ν)).2 N' hN_lt (μ ∘ L.mkQ) hpull

/-- Remark (`animportantinequality.tex`, lines 141–147):
in `thm:maininequality`, $\nu \bmod I$ can be replaced by its projection onto the isotypic
component $W(M / I M, I (M / I M))$. -/
theorem sum_signedL1Norm_fourierComponentProj_le_isotypicProj {R M ω : Type*} [CommRing R]
    [IsLocalRing R] [Finite R] [AddCommGroup M] [Module R M] [Finite M]
    [AddCommGroup ω] [Module R ω] (hω : Module.IsCanonicalModule R ω) (I : Ideal R)
    [Fintype {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)}]
    (ν : M → ℝ) :
    (Nat.card (M ⧸ (I • (⊤ : Submodule R M))) : ℝ)⁻¹ *
        ∑ N : {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)},
          signedL1Norm (fourierComponentProj R N.1 ν) ≤
      (Real.sqrt (Nat.card (R ⧸ I)ˣ : ℝ))⁻¹ *
        have _ : Finite (M ⧸ (I • (⊤ : Submodule R M))) :=
          Finite.of_surjective _ (Submodule.mkQ_surjective _)
        signedL2Norm (isotypicProj hω I (signedModIdeal I ν)) := by
  classical
  let L := I • (⊤ : Submodule R M)
  let Q := M ⧸ L
  have _ : Finite Q := Finite.of_surjective _ (Submodule.mkQ_surjective _)
  let S := {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] dualizingSubmodule R ω I)}
  refine main_inequality_algebra hω I ν (signedL2Norm (isotypicProj hω I (signedModIdeal I ν)))
    (signedL2Norm_nonneg _) ?_
  have hI_le : ∀ N : S, L ≤ N.1 := fun N ↦
    (ideal_smul_le_of_quotEquivDualizing hω (Classical.choice N.2) I).mpr le_rfl
  have h_in_W : ∀ N : S, signedModIdeal I (fourierComponentProj R N.1 ν) ∈ isotypicSubspace R Q I :=
    fun N ↦ by
      have hmem := signedModIdeal_fourierComponentProj_mem_fourierComponentSubspace (hI_le N) ν
      let qEquiv : (Q ⧸ N.1.map L.mkQ) ≃ₗ[R] (M ⧸ N.1) :=
        Submodule.quotientQuotientEquivQuotient L N.1 (hI_le N)
      exact fourierComponentSubspace_le_isotypicSubspace hω
        ⟨qEquiv.trans (Classical.choice N.2)⟩ hmem
  let sumS := ∑ N : S, signedModIdeal I (fourierComponentProj R N.1 ν)
  have hsub : signedL2Norm sumS ^ 2 =
      ∑ N : S, signedL2Norm (signedModIdeal I (fourierComponentProj R N.1 ν)) ^ 2 :=
    signedInner_sum_self_eq_sum_sq Finset.univ _ fun N₁ N₂ hne ↦
      signedInner_signedModIdeal_fourierComponentProj_eq_zero I (N₁ := N₁.1) (hI_le N₂)
        (fun h ↦ hne (Subtype.ext h)) ν
  have hfin_sub : Finite (Submodule R M) :=
    Finite.of_injective (SetLike.coe : Submodule R M → Set M) SetLike.coe_injective
  cases nonempty_fintype (Submodule R M)
  let _ : DecidablePred fun N : Submodule R M ↦ L ≤ N := Classical.decPred _
  have hinner_diff : signedInner sumS (signedModIdeal I ν - sumS) = 0 := by
    rw [signedModIdeal_eq_sum_le I ν]
    let emb : S ↪ {N : Submodule R M // L ≤ N} :=
      ⟨fun N ↦ ⟨N.1, hI_le N⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun x : {N : Submodule R M //
        L ≤ N} ↦ x.1) h)⟩
    have hsplit : (∑ N : {N : Submodule R M // L ≤ N},
        signedModIdeal I (fourierComponentProj R N.1 ν)) - sumS =
        ∑ N ∈ Finset.univ \ Finset.univ.map emb,
          signedModIdeal I (fourierComponentProj R N.1 ν) := by
      have hs' : sumS = ∑ N ∈ Finset.univ.map emb,
          signedModIdeal I (fourierComponentProj R N.1 ν) := by
        rw [Finset.sum_map]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [hs', ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map emb)), add_sub_cancel_right]
    rw [hsplit, signedInner_sum_left, Finset.sum_eq_zero]; intro N₁ _
    rw [signedInner_sum_right]; refine Finset.sum_eq_zero fun N₂ hN₂ ↦ ?_
    exact signedInner_signedModIdeal_fourierComponentProj_eq_zero I N₂.2
      (fun heq ↦ (Finset.mem_sdiff.mp hN₂).2
        (Finset.mem_map.mpr ⟨N₁, Finset.mem_univ _, Subtype.ext heq⟩)) ν
  have horth_W : signedInner sumS (isotypicProj hω I (signedModIdeal I ν) - sumS) = 0 := by
    have h1 : signedModIdeal I ν - sumS =
        (signedModIdeal I ν - isotypicProj hω I (signedModIdeal I ν)) +
        (isotypicProj hω I (signedModIdeal I ν) - sumS) := by abel
    have h2 : signedInner sumS (signedModIdeal I ν -
        isotypicProj hω I (signedModIdeal I ν)) = 0 :=
      signedInner_isotypicProj_sub hω I (Submodule.sum_mem _ fun N _ ↦ h_in_W N) _
    rw [h1, signedInner_add_right, h2, zero_add] at hinner_diff; exact hinner_diff
  have hpyth2 := signedL2Norm_add_sq_of_signedInner_eq_zero horth_W
  rw [add_sub_cancel] at hpyth2; rw [← hsub, hpyth2]
  linarith [sq_nonneg (signedL2Norm (isotypicProj hω I (signedModIdeal I ν) - sumS))]

end MainInequality

section SecondInequalityAndCounterexample

/-- **Lemma `lem:secondinequality`** (`Main_File.tex`, `eqn:centralinequalitytwo`, lines 2596–2646):
for any probability measure $P$ on $M$ and $q \in \mathrm{Hom}_R(M, \omega) / R^\times$,
$\|\nu_q\|_1 \le \sqrt{|\mathrm{im}(q)|}$. -/
theorem signedL1Norm_fourierOrbitProj_toProbDist_le {R M ω : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Finite M] [AddCommGroup ω] [Module R ω]
    (q : homUnitOrbit R M ω) (P : PMF M) :
    signedL1Norm (fourierOrbitProj R M ω q P.toProbDist) ≤ Real.sqrt (Nat.card q.range : ℝ) := by
  obtain ⟨e⟩ := q.nonempty_quotKerEquivRange
  rw [← Nat.card_congr e.toEquiv, fourierOrbitProj_def]
  exact signedL1Norm_fourierComponentProj_toProbDist_le q.ker P

/-- Signed-measure form of `lem:secondinequality`:
$\|\nu_q\|_1 \le \|\nu\|_1 \sqrt{|\mathrm{im}(q)|}$. -/
theorem signedL1Norm_fourierOrbitProj_le {R M ω : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Finite M] [AddCommGroup ω] [Module R ω]
    (q : homUnitOrbit R M ω) (ν : M → ℝ) :
    signedL1Norm (fourierOrbitProj R M ω q ν) ≤
      signedL1Norm ν * Real.sqrt (Nat.card q.range : ℝ) := by
  obtain ⟨e⟩ := q.nonempty_quotKerEquivRange
  rw [← Nat.card_congr e.toEquiv, fourierOrbitProj_def, mul_comm]
  exact signedL1Norm_fourierComponentProj_le_mul_l1 q.ker ν

/-- **Source discrepancy counterexample (`Main_File.tex`, `lem:measuresonmodules`,
`eqn:uniformestimate`, lines 978–981)**:
over $R = \mathbb{Z}/2\mathbb{Z}$, $\omega = \mathbb{Z}/2\mathbb{Z}$, $M = \mathbb{Z}/2\mathbb{Z}$,
for $q = [\mathrm{id}]$, taking $\nu(0) = 2$ and $\nu(1) = -2$ gives
$\|\nu_q\|_1 = 4 > \sqrt{2} = \sqrt{|\mathrm{im}(q)|}$. -/
theorem counterexample_measuresonmodules_unscaled :
    Module.IsCanonicalModule (ZMod 2) (ZMod 2) ∧
    ∃ (q : homUnitOrbit (ZMod 2) (ZMod 2) (ZMod 2)) (ν : ZMod 2 → ℝ),
      q = homUnitOrbit.mk LinearMap.id ∧
      signedTotalMass ν = 0 ∧
      Real.sqrt (Nat.card q.range : ℝ) <
        signedL1Norm (fourierOrbitProj (ZMod 2) (ZMod 2) (ZMod 2) q ν) := by
  let q : homUnitOrbit (ZMod 2) (ZMod 2) (ZMod 2) := homUnitOrbit.mk LinearMap.id
  let ν : ZMod 2 → ℝ := fun x ↦ if x = 0 then 2 else -2
  have h00 : ((0 : ZMod 2) = 0) = True := propext ⟨fun _ ↦ trivial, fun _ ↦ rfl⟩
  have h10 : ((1 : ZMod 2) = 0) = False := eq_false (by decide)
  refine ⟨Module.isCanonicalModule_self_of_field (ZMod 2), q, ν, rfl, ?_, ?_⟩
  · rw [signedTotalMass_eq_sum]
    have hs : (∑ x : ZMod 2, ν x) = ν 0 + ν 1 := Fin.sum_univ_two ν
    rw [hs]; norm_num [ν, h00, h10]
  · have hker : q.ker = ⊥ := by rw [homUnitOrbit.ker_mk, LinearMap.ker_id]
    have hrange : q.range = ⊤ := by rw [homUnitOrbit.range_mk, LinearMap.range_id]
    have hcard_range : Nat.card q.range = 2 := by
      rw [hrange]
      exact (Nat.card_congr (Submodule.topEquiv (R := ZMod 2) (M := ZMod 2)).toEquiv).trans
        (Nat.card_zmod 2)
    have hbot : ν ∈ fourierComponentSubspace (ZMod 2) (⊥ : Submodule (ZMod 2) (ZMod 2)) := by
      rw [mem_fourierComponentSubspace_bot_iff]; intro N hN
      have htop : N = ⊤ := by
        by_contra hnt
        have h0 : Module.finrank (ZMod 2) N = 0 := by
          have hle : Module.finrank (ZMod 2) N ≤ 1 :=
            (Submodule.finrank_le N).trans_eq (Module.finrank_self (ZMod 2))
          have hne : Module.finrank (ZMod 2) N ≠ 1 := fun h1 ↦ hnt
            (Submodule.eq_top_of_finrank_eq (h1.trans (Module.finrank_self (ZMod 2)).symm))
          omega
        exact hN (Submodule.finrank_eq_zero.mp h0)
      subst htop; ext x; rw [cosetAvgProj_apply, Pi.zero_apply]
      let e : ZMod 2 ≃ (⊤ : Submodule (ZMod 2) (ZMod 2)) :=
        ⟨fun a ↦ ⟨a, trivial⟩, fun a ↦ a.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hsum : (∑' n : (⊤ : Submodule (ZMod 2) (ZMod 2)), ν (x + n.1)) = 0 := by
        rw [← e.tsum_eq, tsum_fintype]
        have hs : (∑ b : ZMod 2, ν (x + b)) = ν (x + 0) + ν (x + 1) :=
          Fin.sum_univ_two (fun b : ZMod 2 ↦ ν (x + b))
        change (∑ b : ZMod 2, ν (x + b)) = 0
        rw [hs]; fin_cases x
        · change ν ((0 : ZMod 2) + 0) + ν (0 + 1) = 0
          rw [zero_add, zero_add]; norm_num [ν, h00, h10]
        · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          change ν ((1 : ZMod 2) + 0) + ν (1 + 1) = 0
          rw [add_zero, h11]; norm_num [ν, h00, h10]
      rw [hsum, mul_zero]
    have hproj : fourierOrbitProj (ZMod 2) (ZMod 2) (ZMod 2) q ν = ν := by
      rw [fourierOrbitProj_def, hker, fourierComponentProj_self_of_mem hbot]
    have hl1 : signedL1Norm ν = 4 := by
      rw [signedL1Norm_eq_sum]
      have hs : (∑ x : ZMod 2, |ν x|) = |ν 0| + |ν 1| := Fin.sum_univ_two (fun x ↦ |ν x|)
      rw [hs]; norm_num [ν, h00, h10]
    rw [hcard_range, hproj, hl1]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

end SecondInequalityAndCounterexample

end Papers.arxiv_2601_10821
