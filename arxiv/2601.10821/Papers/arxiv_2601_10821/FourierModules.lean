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

public import Papers.arxiv_2601_10821.FourierDecomposition
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Fourier Modules and Classification over Finite Fields and Residue Fields

This module develops the theory of Fourier modules (`IsFourierModule`, i.e., finite
$R$-modules $L$ satisfying $V(L, 0) \ne 0$) and classifies them over finite fields and over the
residue field of a finite local ring.

## Main declarations

- `IsFourierModule`: predicate $V(L, 0) \ne 0$ and congruence under $R$-linear equivalences.
- `fourierComponentSubspace_ne_bot_iff`,
  `isInternal_fourierComponentSubspace_isFourierModule`,
  `tsum_fourierComponentProj_isFourierModule`: pruning of the orthogonal Fourier
  decomposition to submodules $N \le M$ whose quotient $M / N$ is a Fourier module.
- `IsFourierModule.of_injective`, `IsFourierModule.submodule`: closure of Fourier
  modules under injective linear maps and submodules.
- `isFourierModule_of_unique_minimal_submodule`: sufficiency of having a unique minimal
  nonzero submodule.
- `finrank_fourierComponentSubspace_bot_field`, `isFourierModule_field_self`,
  `not_isFourierModule_fin_of_one_lt`, `isFourierModule_fin_field_iff`,
  `isFourierModule_iff_finrank_le_one`: dimension and complete classification of Fourier
  modules over a finite field $k$.
- `finrank_fourierComponentSubspace_bot_residueField`, `isFourierModule_residueField`,
  `isFourierModule_fin_residueField_iff`,
  `isFourierModule_iff_finrank_residueField_le_one`: dimension and classification over
  `IsLocalRing.ResidueField R` for a finite local commutative ring $R$.

## Source correspondence

Source files: `fouriermodules.tex` and
`fouriermodulesoverfields.tex`:

- `\label{sec:fouriermodules}` and `\label{eqn:fourierdecomposition}` (`fouriermodules.tex`):
  `IsFourierModule`, `fourierComponentSubspace_ne_bot_iff`,
  `isInternal_fourierComponentSubspace_isFourierModule`,
  `tsum_fourierComponentProj_isFourierModule`.
- `\label{lem:fouriersubmodule}` and `\label{lem:insertedlemma}` (`fouriermodules.tex`):
  `IsFourierModule.of_injective`, `IsFourierModule.submodule`,
  `isFourierModule_of_unique_minimal_submodule`.
- `\label{lem:vkdim}`, and `\label{thm:fouriermodulesoverk}`
  (`fouriermodulesoverfields.tex`): `finrank_fourierComponentSubspace_bot_field`,
  `isFourierModule_field_self`, `not_isFourierModule_fin_of_one_lt`,
  `isFourierModule_fin_field_iff`, `isFourierModule_iff_finrank_le_one`,
  `finrank_fourierComponentSubspace_bot_residueField`,
  `isFourierModule_residueField`, `isFourierModule_fin_residueField_iff`,
  `isFourierModule_iff_finrank_residueField_le_one`.

## Formalization notes

- None in the sections formalized in this file.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2601_10821

section FourierModules

/-- An $R$-module $L$ is a *Fourier module* if $V(L, 0) \ne 0$. -/
def IsFourierModule (R L : Type*) [Semiring R] [AddCommGroup L] [Module R L] : Prop :=
  fourierComponentSubspace R (⊥ : Submodule R L) ≠ ⊥

lemma isFourierModule_def (R L : Type*) [Semiring R] [AddCommGroup L] [Module R L] :
    IsFourierModule R L = (fourierComponentSubspace R (⊥ : Submodule R L) ≠ ⊥) :=
  rfl

@[simp, grind =]
lemma isFourierModule_iff (R L : Type*) [Semiring R] [AddCommGroup L] [Module R L] :
    IsFourierModule R L ↔ fourierComponentSubspace R (⊥ : Submodule R L) ≠ ⊥ :=
  Iff.rfl

theorem isFourierModule_congr {R L₁ L₂ : Type*} [Semiring R] [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂] (e : L₁ ≃ₗ[R] L₂) :
    IsFourierModule R L₁ ↔ IsFourierModule R L₂ := by
  let ψ : (L₁ → ℝ) ≃ₗ[ℝ] (L₂ → ℝ) :=
    { toFun := fun ν y ↦ ν (e.symm y)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun μ x ↦ μ (e x)
      left_inv := fun ν ↦ funext fun x ↦ by simp
      right_inv := fun μ ↦ funext fun y ↦ by simp }
  have hmap : ∀ ν : L₁ → ℝ,
      ν ∈ fourierComponentSubspace R (⊥ : Submodule R L₁) ↔
        ψ ν ∈ fourierComponentSubspace R (⊥ : Submodule R L₂) := by
    intro ν
    rw [mem_fourierComponentSubspace_bot_iff,
      mem_fourierComponentSubspace_bot_iff]
    refine ⟨fun h N₂ hN₂ ↦ ?_, fun h N₁ hN₁ ↦ ?_⟩
    · let N₁ : Submodule R L₁ := N₂.comap e.toLinearMap
      have hN₁ : N₁ ≠ ⊥ := by
        intro hbot; apply hN₂; rw [Submodule.eq_bot_iff]; intro y hy
        have hy' : e.symm y ∈ N₁ := by simpa [N₁] using hy
        rw [hbot, Submodule.mem_bot] at hy'; simpa using congr_arg e hy'
      have h0 := h N₁ hN₁; ext y; have hy := congr_fun h0 (e.symm y)
      rw [cosetAvgProj_apply, Pi.zero_apply] at hy ⊢
      let en : N₂ ≃ N₁ :=
        { toFun := fun n₂ ↦ ⟨e.symm n₂.1, by simp [N₁]⟩
          invFun := fun n₁ ↦ ⟨e n₁.1, n₁.2⟩
          left_inv := fun n₂ ↦ Subtype.ext (e.apply_symm_apply n₂.1)
          right_inv := fun n₁ ↦ Subtype.ext (e.symm_apply_apply n₁.1) }
      rw [Nat.card_congr en]
      have htsum : (∑' n₂ : N₂, ψ ν (y + n₂.1)) = ∑' n₁ : N₁, ν (e.symm y + n₁.1) := by
        rw [← en.tsum_eq]
        exact tsum_congr fun n₂ ↦ by simp [ψ, en, map_add]
      rw [htsum, hy]
    · let N₂ : Submodule R L₂ := N₁.map e.toLinearMap
      have hN₂ : N₂ ≠ ⊥ := by
        intro hbot; apply hN₁; rw [Submodule.eq_bot_iff]; intro x hx
        have hx' : e x ∈ N₂ := Submodule.mem_map_of_mem hx
        rw [hbot, Submodule.mem_bot] at hx'; exact e.injective (by simpa using hx')
      have h0 := h N₂ hN₂; ext x; have hx := congr_fun h0 (e x)
      rw [cosetAvgProj_apply, Pi.zero_apply] at hx ⊢
      let en : N₁ ≃ N₂ :=
        { toFun := fun n₁ ↦ ⟨e n₁.1, Submodule.mem_map_of_mem n₁.2⟩
          invFun := fun n₂ ↦ ⟨e.symm n₂.1, by
            obtain ⟨z, hz, hze⟩ := Submodule.mem_map.mp n₂.2; simpa [← hze] using hz⟩
          left_inv := fun n₁ ↦ Subtype.ext (e.symm_apply_apply n₁.1)
          right_inv := fun n₂ ↦ Subtype.ext (e.apply_symm_apply n₂.1) }
      rw [Nat.card_congr en]
      have htsum : (∑' n₁ : N₁, ν (x + n₁.1)) = ∑' n₂ : N₂, ψ ν (e x + n₂.1) := by
        rw [← en.tsum_eq]
        exact tsum_congr fun n₁ ↦ by simp [ψ, en, map_add]
      rw [htsum, hx]
  rw [isFourierModule_iff, isFourierModule_iff, ne_eq, ne_eq, not_iff_not]
  simp_rw [Submodule.eq_bot_iff]
  refine ⟨fun h μ hμ ↦ ?_, fun h ν hν ↦ ?_⟩
  · have h' := h (ψ.symm μ) ((hmap _).mpr (by simpa using hμ))
    simpa using congr_arg ψ h'
  · have h' := h (ψ ν) ((hmap ν).mp hν)
    exact ψ.injective (by simpa using h')

theorem finrank_fourierComponentSubspace_bot_of_subsingleton {R L : Type*} [Semiring R]
    [AddCommGroup L] [Module R L] [Subsingleton L] :
    Module.finrank ℝ (fourierComponentSubspace R (⊥ : Submodule R L)) = 1 := by
  have htop : fourierComponentSubspace R (⊥ : Submodule R L) = ⊤ := by
    rw [Submodule.eq_top_iff']; intro ν; rw [mem_fourierComponentSubspace_bot_iff]
    intro N' hN'; exact absurd (Subsingleton.elim N' ⊥) hN'
  rw [htop, finrank_top]
  have huniq : Unique L := uniqueOfSubsingleton 0
  exact (Module.finrank_fintype_fun_eq_card ℝ).trans Fintype.card_unique

theorem isFourierModule_of_subsingleton {R L : Type*} [Semiring R] [AddCommGroup L] [Module R L]
    [Subsingleton L] : IsFourierModule R L := by
  rw [isFourierModule_iff]
  intro hbot
  have h := finrank_fourierComponentSubspace_bot_of_subsingleton (R := R) (L := L)
  rw [hbot, finrank_bot] at h
  exact one_ne_zero h.symm

theorem fourierComponentSubspace_ne_bot_iff {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [Finite M] (N : Submodule R M) :
    fourierComponentSubspace R N ≠ ⊥ ↔ IsFourierModule R (M ⧸ N) := by
  rw [isFourierModule_iff, ne_eq, ne_eq, not_iff_not]
  let e := fourierComponentQuotEquiv R N
  refine ⟨fun hbot ↦ ?_, fun hbot ↦ ?_⟩
  · rw [Submodule.eq_bot_iff]; intro μ hμ
    have h0 : e.symm ⟨μ, hμ⟩ = 0 := Subtype.ext <| by
      have hm : (e.symm ⟨μ, hμ⟩).1 ∈ fourierComponentSubspace R N :=
        (e.symm ⟨μ, hμ⟩).2
      exact (Submodule.eq_bot_iff _).mp hbot _ hm
    have h1 := congr_arg e h0
    rw [e.apply_symm_apply, map_zero] at h1
    exact congr_arg Subtype.val h1
  · rw [Submodule.eq_bot_iff]; intro ν hν
    have h0 : e ⟨ν, hν⟩ = 0 := Subtype.ext <| by
      have hm : (e ⟨ν, hν⟩).1 ∈
          fourierComponentSubspace R (⊥ : Submodule R (M ⧸ N)) :=
        (e ⟨ν, hν⟩).2
      exact (Submodule.eq_bot_iff _).mp hbot _ hm
    have h1 := congr_arg e.symm h0
    rw [e.symm_apply_apply, map_zero] at h1
    exact congr_arg Subtype.val h1

theorem isInternal_fourierComponentSubspace_isFourierModule {R M : Type*}
    [Ring R] [AddCommGroup M] [Module R M] [Finite M] :
    let _ : DecidableEq {N : Submodule R M // IsFourierModule R (M ⧸ N)} :=
      Classical.typeDecidableEq _
    DirectSum.IsInternal fun N : {N : Submodule R M // IsFourierModule R (M ⧸ N)} ↦
      fourierComponentSubspace R N.1 := by
  let _ : DecidableEq {N : Submodule R M // IsFourierModule R (M ⧸ N)} :=
    Classical.typeDecidableEq _
  let _ : DecidableEq (Submodule R M) := Classical.typeDecidableEq _
  have h : DirectSum.IsInternal (fourierComponentSubspace R (M := M)) :=
    isInternal_fourierComponentSubspace (R := R) (M := M)
  have hind : iSupIndep fun N : {N : Submodule R M // IsFourierModule R (M ⧸ N)} ↦
      fourierComponentSubspace R N.1 :=
    h.submodule_iSupIndep.comp (Subtype.val_injective (p := fun N : Submodule R M ↦
      IsFourierModule R (M ⧸ N)))
  have htop : (⨆ N : {N : Submodule R M // IsFourierModule R (M ⧸ N)},
      fourierComponentSubspace R N.1) = ⊤ := by
    rw [eq_top_iff, ← h.submodule_iSup_eq_top]
    refine iSup_le fun N ↦ ?_
    by_cases hN : IsFourierModule R (M ⧸ N)
    · exact le_iSup (fun K : {K : Submodule R M // IsFourierModule R (M ⧸ K)} ↦
        fourierComponentSubspace R K.1) ⟨N, hN⟩
    · have hbot : fourierComponentSubspace R N = ⊥ :=
        not_not.mp ((fourierComponentSubspace_ne_bot_iff N).not.mpr hN)
      rw [hbot]; exact bot_le
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop

theorem tsum_fourierComponentProj_isFourierModule {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [Finite M] (ν : M → ℝ) :
    (∑' N : {N : Submodule R M // IsFourierModule R (M ⧸ N)},
      fourierComponentProj R N.1 ν) = ν := by
  classical
  have hfin_sub : _root_.Finite (Submodule R M) :=
    _root_.Finite.of_injective (SetLike.coe : Submodule R M → Set M) SetLike.coe_injective
  cases nonempty_fintype (Submodule R M)
  have h0 : ∀ N : Submodule R M, ¬ IsFourierModule R (M ⧸ N) →
      fourierComponentProj R N ν = 0 := by
    intro N hN
    rw [← fourierComponentSubspace_ne_bot_iff, not_not] at hN
    have hmem := fourierComponentProj_mem (R := R) N ν
    rw [hN, Submodule.mem_bot] at hmem
    exact hmem
  have hsub := tsum_subtype (α := M → ℝ) {N : Submodule R M | IsFourierModule R (M ⧸ N)}
    (fun N ↦ fourierComponentProj R N ν)
  have hsum_eq :
      (∑' N : {N : Submodule R M // IsFourierModule R (M ⧸ N)},
        fourierComponentProj R N.1 ν) =
      ∑' N : {N : Submodule R M | IsFourierModule R (M ⧸ N)},
        fourierComponentProj R N.1 ν := rfl
  rw [hsum_eq, hsub]
  conv_rhs => rw [← tsum_fourierComponentProj (R := R) ν]
  refine tsum_congr fun N ↦ ?_
  by_cases hN : IsFourierModule R (M ⧸ N)
  · rw [Set.indicator_of_mem hN]
  · rw [Set.indicator_of_notMem hN, h0 N hN]

theorem IsFourierModule.of_injective {R L' L : Type*} [Semiring R] [AddCommGroup L']
    [Module R L'] [AddCommGroup L] [Module R L] (hL : IsFourierModule R L)
    (f : L' →ₗ[R] L) (hf : Function.Injective f) :
    IsFourierModule R L' := by
  rw [isFourierModule_iff] at hL ⊢
  intro hbot; apply hL; rw [Submodule.eq_bot_iff]; intro ν hν; ext x₀
  let ν₀ := signedTranslate x₀ ν
  have hν₀ : ν₀ ∈ fourierComponentSubspace R (⊥ : Submodule R L) :=
    signedTranslate_mem_fourierComponentSubspace hν x₀
  let νres : L' → ℝ := ν₀ ∘ f
  have hres_mem : νres ∈ fourierComponentSubspace R (⊥ : Submodule R L') := by
    rw [mem_fourierComponentSubspace_bot_iff] at hν₀ ⊢
    intro N' hN'
    let N : Submodule R L := N'.map f
    have hN : N ≠ ⊥ := by
      intro hNb; apply hN'; rw [Submodule.eq_bot_iff]; intro y hy
      have hy' : f y ∈ N := Submodule.mem_map_of_mem hy
      rw [hNb, Submodule.mem_bot] at hy'; exact hf (by simpa using hy')
    have h0 := hν₀ N hN; ext y; have hy := congr_fun h0 (f y)
    rw [cosetAvgProj_apply, Pi.zero_apply] at hy ⊢
    let e : N' ≃ N :=
      { toFun := fun n' ↦ ⟨f n'.1, Submodule.mem_map_of_mem n'.2⟩
        invFun := fun n ↦ ⟨(Submodule.mem_map.mp n.2).choose,
          (Submodule.mem_map.mp n.2).choose_spec.1⟩
        left_inv := fun n' ↦ Subtype.ext (hf (Submodule.mem_map.mp
          (Submodule.mem_map_of_mem n'.2 : f n'.1 ∈ N)).choose_spec.2)
        right_inv := fun n ↦ Subtype.ext (Submodule.mem_map.mp n.2).choose_spec.2 }
    rw [Nat.card_congr e]
    have htsum : (∑' n' : N', νres (y + n'.1)) = ∑' n : N, ν₀ (f y + n.1) := by
      rw [← e.tsum_eq]
      exact tsum_congr fun n' ↦ by simp [νres, e, map_add]
    rw [htsum, hy]
  rw [hbot, Submodule.mem_bot] at hres_mem
  have hval := congr_fun hres_mem 0
  simpa [νres, ν₀, signedTranslate_apply] using hval

theorem IsFourierModule.submodule {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]
    (hL : IsFourierModule R L) (L' : Submodule R L) :
    IsFourierModule R L' :=
  hL.of_injective L'.subtype Subtype.coe_injective

theorem isFourierModule_of_unique_minimal_submodule {R L : Type*} [Semiring R] [AddCommGroup L]
    [Module R L] [Finite L]
    (hmin : ∃ N₀ : Submodule R L, N₀ ≠ ⊥ ∧ ∀ N : Submodule R L, N ≠ ⊥ → N₀ ≤ N) :
    IsFourierModule R L := by
  classical
  obtain ⟨N₀, hN₀_ne, hN₀_min⟩ := hmin
  have hnot : (⊤ : Submodule ℝ (L → ℝ)) ≠ cosetConstSubspace R N₀ := by
    intro heq
    obtain ⟨n₀, hn₀_mem, hn₀_ne⟩ := (Submodule.ne_bot_iff N₀).mp hN₀_ne
    let δ : L → ℝ := fun x ↦ if x = 0 then 1 else 0
    have hδ : δ ∈ cosetConstSubspace R N₀ := by rw [← heq]; trivial
    have hval := hδ 0 ⟨n₀, hn₀_mem⟩
    simp [δ, zero_add, hn₀_ne] at hval
  have hlt : cosetConstSubspace R N₀ < ⊤ := lt_of_le_of_ne le_top hnot.symm
  cases nonempty_fintype L
  let e := signedEuclideanEquiv L
  let W' : Submodule ℝ (EuclideanSpace ℝ L) :=
    (cosetConstSubspace R N₀).map e.toLinearMap
  have hW'_lt : W' < ⊤ := lt_of_le_of_ne le_top fun htop ↦ hlt.ne <|
    Submodule.map_injective_of_injective e.injective (by simpa [W'] using htop)
  have horth_ne : W'ᗮ ≠ ⊥ := by
    intro hbot; apply hW'_lt.ne
    have hsup := Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := W')
    simpa [hbot] using hsup
  obtain ⟨w, hw_orth, hw_ne⟩ := (Submodule.ne_bot_iff W'ᗮ).mp horth_ne
  let ν : L → ℝ := e.symm w
  have hν_ne : ν ≠ 0 := fun h0 ↦ hw_ne (by have h1 := congr_arg e h0; simpa [ν] using h1)
  have hν_mem : ν ∈ fourierComponentSubspace R (⊥ : Submodule R L) := by
    rw [mem_fourierComponentSubspace_iff_signedInner_eq_zero]
    refine ⟨by simp, fun N hN μ hμ ↦ ?_⟩
    have hle : N₀ ≤ N := hN₀_min N (ne_of_gt hN)
    have hμN₀ : μ ∈ cosetConstSubspace R N₀ :=
      cosetConstSubspace_antitone hle hμ
    have hin : inner ℝ (e μ) w = 0 :=
      (Submodule.mem_orthogonal W' w).mp hw_orth _ (Submodule.mem_map_of_mem hμN₀)
    have heν : e ν = w := e.apply_symm_apply w
    rw [← heν, inner_signedEuclideanEquiv, signedInner_comm] at hin
    exact hin
  rw [isFourierModule_iff]
  intro hbot; rw [hbot, Submodule.mem_bot] at hν_mem; exact hν_ne hν_mem

end FourierModules

section FieldAndResidueFieldClassification

theorem finrank_fourierComponentSubspace_bot_field (k : Type*) [Field k] [Finite k] :
    Module.finrank ℝ (fourierComponentSubspace k (⊥ : Submodule k k)) =
      Nat.card k - 1 := by
  classical
  cases nonempty_fintype k
  have hfin_sub : _root_.Finite (Submodule k k) :=
    _root_.Finite.of_injective (SetLike.coe : Submodule k k → Set k) SetLike.coe_injective
  cases nonempty_fintype (Submodule k k)
  have hsub_eq : ∀ N : Submodule k k, N = ⊥ ∨ N = ⊤ := fun N ↦ by
    by_cases hbot : N = ⊥
    · exact Or.inl hbot
    · right
      apply Submodule.eq_top_of_finrank_eq
      have hnt : Nontrivial N := by
        obtain ⟨x, hx, hne⟩ := (Submodule.ne_bot_iff N).mp hbot
        exact ⟨⟨⟨x, hx⟩, 0, fun h0 ↦ hne (congr_arg Subtype.val h0)⟩⟩
      have hpos : 0 < Module.finrank k N := Module.finrank_pos
      have hle : Module.finrank k N ≤ Module.finrank k k := Submodule.finrank_le N
      have hself : Module.finrank k k = 1 := Module.finrank_self k
      omega
  have hbot_ne_top : (⊥ : Submodule k k) ≠ ⊤ := bot_ne_top
  have hcompl : IsCompl
      (fourierComponentSubspace k (⊥ : Submodule k k))
      (fourierComponentSubspace k (⊤ : Submodule k k)) := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, Submodule.eq_bot_iff]; intro ν ⟨h1, h2⟩
      exact signedInner_self_eq_zero_iff.mp
        (signedInner_eq_zero_of_mem_fourierComponentSubspace hbot_ne_top h1 h2)
    · rw [codisjoint_iff, ← iSup_fourierComponentSubspace_eq_top (R := k) (M := k)]
      refine le_antisymm ?_ (iSup_le fun N ↦ ?_)
      · exact sup_le (le_iSup (fun N ↦ fourierComponentSubspace k N) ⊥)
          (le_iSup (fun N ↦ fourierComponentSubspace k N) ⊤)
      · rcases hsub_eq N with rfl | rfl; exacts [le_sup_left, le_sup_right]
  have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
  have htop_dim :
      Module.finrank ℝ (fourierComponentSubspace k (⊤ : Submodule k k)) = 1 := by
    rw [fourierComponentSubspace_top]
    let e := cosetConstPullbackEquiv k (⊤ : Submodule k k)
    rw [← e.finrank_eq]
    have hsub : Subsingleton (k ⧸ (⊤ : Submodule k k)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    have huniq : Unique (k ⧸ (⊤ : Submodule k k)) := uniqueOfSubsingleton 0
    exact (Module.finrank_fintype_fun_eq_card ℝ).trans Fintype.card_unique
  have htot_dim : Module.finrank ℝ (k → ℝ) = Nat.card k := by
    rw [Module.finrank_fintype_fun_eq_card ℝ, Nat.card_eq_fintype_card]
  omega

theorem isFourierModule_field_self (k : Type*) [Field k] [Finite k] : IsFourierModule k k := by
  rw [isFourierModule_iff]
  intro hbot
  have h := finrank_fourierComponentSubspace_bot_field k
  rw [hbot, finrank_bot] at h
  cases nonempty_fintype k
  have hk : 1 < Nat.card k := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  omega

private lemma not_isFourierModule_fin_two (k : Type*) [Field k] [Finite k] :
    ¬ IsFourierModule k (Fin 2 → k) := by
  classical
  cases nonempty_fintype k
  rw [isFourierModule_iff, not_not, Submodule.eq_bot_iff]
  intro ν hν
  ext p₀
  let ν₀ := signedTranslate p₀ ν
  have hν₀ : ν₀ ∈ fourierComponentSubspace k (⊥ : Submodule k (Fin 2 → k)) :=
    signedTranslate_mem_fourierComponentSubspace hν p₀
  have hline : ∀ v : Fin 2 → k, v ≠ 0 → (∑ c : k, ν₀ (c • v)) = 0 := by
    intro v hv
    let N : Submodule k (Fin 2 → k) := Submodule.span k {v}
    have hN : N ≠ ⊥ := by
      intro hbot; apply hv
      have hmem : v ∈ N := Submodule.subset_span (Set.mem_singleton v)
      rwa [hbot, Submodule.mem_bot] at hmem
    have h0 := (mem_fourierComponentSubspace_bot_iff.mp hν₀) N hN
    have h00 := congr_fun h0 0
    rw [cosetAvgProj_apply, Pi.zero_apply] at h00
    have hcard_ne : (Nat.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hsum0 : (∑' n : N, ν₀ n.1) = 0 := by
      have h1 := (mul_eq_zero.mp h00).resolve_left (inv_ne_zero hcard_ne)
      simpa [zero_add] using h1
    let e : k ≃ N :=
      { toFun := fun c ↦ ⟨c • v, Submodule.smul_mem N c (Submodule.subset_span rfl)⟩
        invFun := fun n ↦ (Submodule.mem_span_singleton.mp n.2).choose
        left_inv := fun c ↦ by
          have hc := (Submodule.mem_span_singleton.mp
            (Submodule.smul_mem N c (Submodule.subset_span (Set.mem_singleton v)))).choose_spec
          exact smul_left_injective k hv hc
        right_inv := fun n ↦ Subtype.ext (Submodule.mem_span_singleton.mp n.2).choose_spec }
    rw [← e.tsum_eq, tsum_fintype] at hsum0
    exact hsum0
  have htop : (∑ p : Fin 2 → k, ν₀ p) = 0 := by
    have h0 := (mem_fourierComponentSubspace_bot_iff.mp hν₀) ⊤ top_ne_bot
    have h00 := congr_fun h0 0
    rw [cosetAvgProj_apply, Pi.zero_apply] at h00
    have hcard_ne : (Nat.card (⊤ : Submodule k (Fin 2 → k)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have htsum : (∑' n : (⊤ : Submodule k (Fin 2 → k)), ν₀ n.1) = 0 := by
      have h1 := (mul_eq_zero.mp h00).resolve_left (inv_ne_zero hcard_ne)
      simpa [zero_add] using h1
    let etop : (Fin 2 → k) ≃ (⊤ : Submodule k (Fin 2 → k)) :=
      ⟨fun x ↦ ⟨x, trivial⟩, fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← etop.tsum_eq, tsum_fintype] at htsum
    exact htsum
  have hsum_lines :
      (∑ a : k, ∑ c : k, ν₀ (c • ![1, a])) + (∑ c : k, ν₀ (c • ![0, 1])) =
        (Nat.card k : ℝ) * ν₀ 0 + ∑ p : Fin 2 → k, ν₀ p := by
    let e2 : (Fin 2 → k) ≃ k × k :=
      { toFun := fun p ↦ (p 0, p 1)
        invFun := fun q ↦ ![q.1, q.2]
        left_inv := fun p ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have htot_eq : (∑ p : Fin 2 → k, ν₀ p) = ∑ c : k, ∑ b : k, ν₀ ![c, b] := by
      rw [← Fintype.sum_equiv e2.symm (fun q ↦ ν₀ ![q.1, q.2]) ν₀ (fun _ ↦ rfl),
        Fintype.sum_prod_type]
    have hA1 : ∀ c : k, (∑ a : k, ν₀ (c • ![1, a])) =
        if c = 0 then (Nat.card k : ℝ) * ν₀ 0 else ∑ b : k, ν₀ ![c, b] := fun c ↦ by
      by_cases hc : c = 0
      · subst hc
        simp [Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
        refine Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ fun a ↦ ?_
        congr 1; ext i; fin_cases i <;> simp
    have hA : (∑ a : k, ∑ c : k, ν₀ (c • ![1, a])) =
        (Nat.card k : ℝ) * ν₀ 0 + ∑ c ∈ Finset.univ.erase 0, ∑ b : k, ν₀ ![c, b] := by
      rw [Finset.sum_comm]
      simp_rw [hA1]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : k)), ite_eq_left_iff.mpr
        (fun h ↦ absurd rfl h)]
      congr 1
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hc))]
    have hB : (∑ c : k, ν₀ (c • ![0, 1])) = ∑ b : k, ν₀ ![0, b] :=
      Finset.sum_congr rfl fun c _ ↦ by congr 1; ext i; fin_cases i <;> simp
    rw [hA, hB, htot_eq, ← Finset.add_sum_erase Finset.univ (fun c ↦ ∑ b : k, ν₀ ![c, b])
      (Finset.mem_univ (0 : k))]
    ring
  have hzero_lhs : (∑ a : k, ∑ c : k, ν₀ (c • ![1, a])) + (∑ c : k, ν₀ (c • ![0, 1])) = 0 := by
    have hA : ∀ a : k, (∑ c : k, ν₀ (c • ![1, a])) = 0 := fun a ↦
      hline ![1, a] (fun h ↦ one_ne_zero (congr_fun h 0))
    have hB : (∑ c : k, ν₀ (c • ![0, 1])) = 0 := hline ![0, 1] (fun h ↦ one_ne_zero (congr_fun h 1))
    rw [Finset.sum_eq_zero (fun a _ ↦ hA a), hB, add_zero]
  rw [hzero_lhs, htop, add_zero] at hsum_lines
  have hk_ne : (Nat.card k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hν₀0 : ν₀ 0 = 0 := (mul_eq_zero.mp hsum_lines.symm).resolve_left hk_ne
  simpa [ν₀, signedTranslate_apply] using hν₀0

theorem not_isFourierModule_fin_of_one_lt (k : Type*) [Field k] [Finite k] {n : ℕ}
    (hn : 1 < n) : ¬ IsFourierModule k (Fin n → k) := by
  intro h
  let f : (Fin 2 → k) →ₗ[k] (Fin n → k) :=
    { toFun := fun v i ↦ if i.1 = 0 then v 0 else if i.1 = 1 then v 1 else 0
      map_add' := fun u v ↦ by
        ext i; dsimp
        split_ifs <;> simp
      map_smul' := fun c v ↦ by
        ext i; dsimp
        split_ifs <;> simp }
  have hf : Function.Injective f := fun u v huv ↦ by
    ext i
    fin_cases i
    · have := congr_fun huv ⟨0, by omega⟩; simpa [f] using this
    · have := congr_fun huv ⟨1, by omega⟩; simpa [f] using this
  exact not_isFourierModule_fin_two k (h.of_injective f hf)

theorem isFourierModule_fin_field_iff (k : Type*) [Field k] [Finite k] (n : ℕ) :
    IsFourierModule k (Fin n → k) ↔ n = 0 ∨ n = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hne; exact not_isFourierModule_fin_of_one_lt k (by omega) h
  · rintro (rfl | rfl)
    · exact isFourierModule_of_subsingleton
    · exact (isFourierModule_congr (LinearEquiv.funUnique (Fin 1) k k)).mpr
        (isFourierModule_field_self k)

theorem isFourierModule_iff_finrank_le_one (k V : Type*) [Field k] [Finite k] [AddCommGroup V]
    [Module k V] [Finite V] :
    IsFourierModule k V ↔ Module.finrank k V ≤ 1 := by
  let b := Module.finBasis k V
  rw [isFourierModule_congr b.equivFun, isFourierModule_fin_field_iff]
  omega

private lemma isFourierModule_restrictScalars_iff_of_surjective {R k V : Type*} [Ring R] [Ring k]
    (φ : R →+* k) (hφ : Function.Surjective φ) [AddCommGroup V] [Module R V] [Module k V]
    (hsmul : ∀ (r : R) (v : V), r • v = φ r • v) :
    IsFourierModule R V ↔ IsFourierModule k V := by
  have hsub : ∀ N : Submodule R V, ∃ N' : Submodule k V, (N' : Set V) = (N : Set V) := fun N ↦
    ⟨{ carrier := N, add_mem' := N.add_mem, zero_mem' := N.zero_mem
       smul_mem' := fun c v hv ↦ by
         obtain ⟨r, rfl⟩ := hφ c; rw [← hsmul r v]; exact N.smul_mem r hv }, rfl⟩
  have hsub' : ∀ N' : Submodule k V, ∃ N : Submodule R V, (N : Set V) = (N' : Set V) := fun N' ↦
    ⟨{ carrier := N', add_mem' := N'.add_mem, zero_mem' := N'.zero_mem
       smul_mem' := fun r v hv ↦ by rw [hsmul r v]; exact N'.smul_mem (φ r) hv }, rfl⟩
  have hmem : ∀ ν : V → ℝ,
      ν ∈ fourierComponentSubspace R (⊥ : Submodule R V) ↔
        ν ∈ fourierComponentSubspace k (⊥ : Submodule k V) := by
    intro ν
    rw [mem_fourierComponentSubspace_bot_iff,
      mem_fourierComponentSubspace_bot_iff]
    refine ⟨fun h N₂ hN₂ ↦ ?_, fun h N₁ hN₁ ↦ ?_⟩
    · obtain ⟨N₁, hset⟩ := hsub' N₂
      have hN₁ : N₁ ≠ ⊥ := by
        intro hbot; apply hN₂; rw [Submodule.eq_bot_iff]; intro x hx
        have hx' : x ∈ N₁ := SetLike.mem_coe.mp (hset ▸ SetLike.mem_coe.mpr hx)
        rwa [hbot, Submodule.mem_bot] at hx'
      have h0 := h N₁ hN₁; ext x; have hx := congr_fun h0 x
      rw [cosetAvgProj_apply, Pi.zero_apply] at hx ⊢
      let en : N₁ ≃ N₂ :=
        { toFun := fun a ↦ ⟨a.1, SetLike.mem_coe.mp (hset ▸ SetLike.mem_coe.mpr a.2)⟩
          invFun := fun b ↦ ⟨b.1, SetLike.mem_coe.mp (hset.symm ▸ SetLike.mem_coe.mpr b.2)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Nat.card_congr en]
      have htsum : (∑' n₂ : N₂, ν (x + n₂.1)) = ∑' n₁ : N₁, ν (x + n₁.1) :=
        (en.tsum_eq fun n₂ : N₂ ↦ ν (x + n₂.1)).symm
      rw [htsum]
      exact hx
    · obtain ⟨N₂, hset⟩ := hsub N₁
      have hN₂ : N₂ ≠ ⊥ := by
        intro hbot; apply hN₁; rw [Submodule.eq_bot_iff]; intro x hx
        have hx' : x ∈ N₂ := SetLike.mem_coe.mp (hset ▸ SetLike.mem_coe.mpr hx)
        rwa [hbot, Submodule.mem_bot] at hx'
      have h0 := h N₂ hN₂; ext x; have hx := congr_fun h0 x
      rw [cosetAvgProj_apply, Pi.zero_apply] at hx ⊢
      let en : N₁ ≃ N₂ :=
        { toFun := fun a ↦ ⟨a.1, SetLike.mem_coe.mp (hset ▸ SetLike.mem_coe.mpr a.2)⟩
          invFun := fun b ↦ ⟨b.1, SetLike.mem_coe.mp (hset.symm ▸ SetLike.mem_coe.mpr b.2)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have htsum : (∑' n₁ : N₁, ν (x + n₁.1)) = ∑' n₂ : N₂, ν (x + n₂.1) :=
        en.tsum_eq fun n₂ : N₂ ↦ ν (x + n₂.1)
      rw [Nat.card_congr en, htsum]
      exact hx
  rw [isFourierModule_iff, isFourierModule_iff, ne_eq, ne_eq, not_iff_not]
  simp_rw [Submodule.eq_bot_iff, hmem]

private lemma algebra_smul_eq_residue {R V : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup V] [Module R V] [Module (IsLocalRing.ResidueField R) V]
    [IsScalarTower R (IsLocalRing.ResidueField R) V] (r : R) (v : V) :
    r • v = IsLocalRing.residue R r • v := by
  rw [← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul]

theorem finrank_fourierComponentSubspace_bot_residueField (R : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] :
    Module.finrank ℝ (fourierComponentSubspace R
      (⊥ : Submodule R (IsLocalRing.ResidueField R))) =
      Nat.card (IsLocalRing.ResidueField R) - 1 := by
  have hfin_k : _root_.Finite (IsLocalRing.ResidueField R) :=
    _root_.Finite.of_surjective _ IsLocalRing.residue_surjective
  have hsub : ∀ ν : IsLocalRing.ResidueField R → ℝ,
      ν ∈ fourierComponentSubspace R (⊥ : Submodule R (IsLocalRing.ResidueField R)) ↔
      ν ∈ fourierComponentSubspace (IsLocalRing.ResidueField R)
        (⊥ : Submodule (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R)) := by
    intro ν
    rw [mem_fourierComponentSubspace_bot_iff,
      mem_fourierComponentSubspace_bot_iff]
    refine ⟨fun h N₂ hN₂ ↦ ?_, fun h N₁ hN₁ ↦ ?_⟩
    · let N₁ : Submodule R (IsLocalRing.ResidueField R) :=
        { carrier := N₂, add_mem' := N₂.add_mem, zero_mem' := N₂.zero_mem
          smul_mem' := fun r x hx ↦ by rw [algebra_smul_eq_residue]; exact N₂.smul_mem _ hx }
      have hN₁ : N₁ ≠ ⊥ := by
        intro hbot; apply hN₂; rw [Submodule.eq_bot_iff]; intro x hx
        have hx' : x ∈ N₁ := hx; rwa [hbot, Submodule.mem_bot] at hx'
      have h0 := h N₁ hN₁; ext x; have hx := congr_fun h0 x
      rw [cosetAvgProj_apply, Pi.zero_apply] at hx ⊢
      let en : N₁ ≃ N₂ := ⟨fun a ↦ ⟨a.1, a.2⟩, fun b ↦ ⟨b.1, b.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Nat.card_congr en, ← en.tsum_eq fun n₂ : N₂ ↦ ν (x + n₂.1)]
      exact hx
    · let N₂ : Submodule (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R) :=
        { carrier := N₁, add_mem' := N₁.add_mem, zero_mem' := N₁.zero_mem
          smul_mem' := fun c x hx ↦ by
            obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
            rw [← algebra_smul_eq_residue]; exact N₁.smul_mem r hx }
      have hN₂ : N₂ ≠ ⊥ := by
        intro hbot; apply hN₁; rw [Submodule.eq_bot_iff]; intro x hx
        have hx' : x ∈ N₂ := hx; rwa [hbot, Submodule.mem_bot] at hx'
      have h0 := h N₂ hN₂; ext x; have hx := congr_fun h0 x
      rw [cosetAvgProj_apply, Pi.zero_apply] at hx ⊢
      let en : N₁ ≃ N₂ := ⟨fun a ↦ ⟨a.1, a.2⟩, fun b ↦ ⟨b.1, b.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have htsum : (∑' n₁ : N₁, ν (x + n₁.1)) = ∑' n₂ : N₂, ν (x + n₂.1) :=
        en.tsum_eq fun n₂ : N₂ ↦ ν (x + n₂.1)
      rw [Nat.card_congr en, htsum]
      exact hx
  let e_sub :
      fourierComponentSubspace R (⊥ : Submodule R (IsLocalRing.ResidueField R)) ≃ₗ[ℝ]
      fourierComponentSubspace (IsLocalRing.ResidueField R)
        (⊥ : Submodule (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R)) :=
    { toFun := fun ν ↦ ⟨ν.1, (hsub ν.1).mp ν.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ν ↦ ⟨ν.1, (hsub ν.1).mpr ν.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [e_sub.finrank_eq, finrank_fourierComponentSubspace_bot_field]

theorem isFourierModule_residueField (R : Type*) [CommRing R] [IsLocalRing R] [Finite R] :
    IsFourierModule R (IsLocalRing.ResidueField R) := by
  have hfin_k : _root_.Finite (IsLocalRing.ResidueField R) :=
    _root_.Finite.of_surjective _ IsLocalRing.residue_surjective
  exact (isFourierModule_restrictScalars_iff_of_surjective (IsLocalRing.residue R)
    IsLocalRing.residue_surjective algebra_smul_eq_residue).mpr
    (isFourierModule_field_self (IsLocalRing.ResidueField R))

theorem isFourierModule_fin_residueField_iff (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    (n : ℕ) :
    IsFourierModule R (Fin n → IsLocalRing.ResidueField R) ↔ n = 0 ∨ n = 1 := by
  have hfin_k : _root_.Finite (IsLocalRing.ResidueField R) :=
    _root_.Finite.of_surjective _ IsLocalRing.residue_surjective
  rw [isFourierModule_restrictScalars_iff_of_surjective (IsLocalRing.residue R)
    IsLocalRing.residue_surjective algebra_smul_eq_residue]
  exact isFourierModule_fin_field_iff (IsLocalRing.ResidueField R) n

theorem isFourierModule_iff_finrank_residueField_le_one (R V : Type*) [CommRing R] [IsLocalRing R]
    [Finite R] [AddCommGroup V] [Module R V] [Module (IsLocalRing.ResidueField R) V]
    [IsScalarTower R (IsLocalRing.ResidueField R) V] [Finite V] :
    IsFourierModule R V ↔ Module.finrank (IsLocalRing.ResidueField R) V ≤ 1 := by
  have hfin_k : _root_.Finite (IsLocalRing.ResidueField R) :=
    _root_.Finite.of_surjective _ IsLocalRing.residue_surjective
  rw [isFourierModule_restrictScalars_iff_of_surjective (IsLocalRing.residue R)
    IsLocalRing.residue_surjective algebra_smul_eq_residue]
  exact isFourierModule_iff_finrank_le_one (IsLocalRing.ResidueField R) V

end FieldAndResidueFieldClassification

end Papers.arxiv_2601_10821
