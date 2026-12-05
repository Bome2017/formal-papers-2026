module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leandro G. Gomes, "Simultaneous
   diagonalization via congruence: Nondegenerate families of symmetric matrices",
   arXiv:2610.37355 (v1), https://arxiv.org/abs/2610.37355v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37355.Defs

import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Pair Simultaneous Diagonalizability, Symmetry of `b_{t₀}`, and Eigenspace Invariance

This module proves the coordinate-free intermediate propositions and eigenspace structural
lemmas from Section 2 of Leandro G. Gomes, *Simultaneous diagonalization via congruence:
Nondegenerate families of symmetric matrices* (`arXiv:2610.37355v1`).

## Main declarations

* `Papers.arxiv_2610_37355.simulDiagonalizable_pair_iff_isDiagonalizableOp`: Proposition 1
  (`\ref{Prop:DiagonalizacaoG}`), showing that two symmetric bilinear forms `γ_{t₀}` and `γ_t`
  with `γ_{t₀}` nondegenerate are simultaneously diagonalizable if and only if `G_{t₀}(t)` is a
  diagonalizable linear operator.
* `Papers.arxiv_2610_37355.isSymm_assocBilin_iff_comm`: Proposition 2 (`\ref{Prop:SimetriaB}`),
  showing that `b_{t₀}(s, t)` is symmetric if and only if `b_{t₀}(s, t) = b_{t₀}(t, s)`.
* `Papers.arxiv_2610_37355.apply_eq_zero_of_mem_eigenspace_ne`: orthogonality of distinct
  eigenspaces of `G_{t₀}(t)` with respect to `γ_s` (`\ref{Eq:DecomposicaoGammaOrtogonal}`).
* `Papers.arxiv_2610_37355.mem_eigenspace_iff_forall_ne_orthogonal`: characterization of
  membership in an eigenspace of `G_{t₀}(t)` via `γ_{t₀}`-orthogonality to all other eigenspaces
  (`\ref{Eq:DecomposicaoPertinenciaPartes}`).
* `Papers.arxiv_2610_37355.assocOperator_mem_eigenspace`: invariance of every eigenspace of
  `G_{t₀}(t)` under `G_{t₀}(s)` whenever `b_{t₀}(s, t)` is symmetric.
* `Papers.arxiv_2610_37355.nondegenerate_restrict_eigenspace`,
  `Papers.arxiv_2610_37355.assocOperator_restrict_eigenspace`: nondegeneracy of the restriction
  of `γ_{t₀}` to an eigenspace of `G_{t₀}(t)` and compatibility of `assocOperator` with
  restriction to eigenspaces.

## Source correspondence

* `Diagonalization.tex` (`arXiv:2610.37355v1`, Section 2):
  * Proposition 1 (, lines 157–159):
    `simulDiagonalizable_pair_iff_isDiagonalizableOp`.
  * Proposition 2 (, lines 175–192): `isSymm_assocBilin_iff_comm`.
  * Equations  and
     and invariance step (lines 225–259):
    `apply_eq_zero_of_mem_eigenspace_ne`, `mem_eigenspace_iff_forall_ne_orthogonal`,
    `assocOperator_mem_eigenspace`, `nondegenerate_restrict_eigenspace`,
    `assocOperator_restrict_eigenspace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37355

open LinearMap (BilinForm)
open Module

section SymmetryAndEigenspaces

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- **Transposition identity for `b_{t₀}(s, t)`**: for symmetric `γ_{t₀}` nondegenerate,
`b_{t₀}(s, t)(u, v) = b_{t₀}(t, s)(v, u)`. -/
theorem assocBilin_apply_comm {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) (hsym₀ : (γ t₀).IsSymm) (s t : ι) (u v : E) :
    assocBilin γ t₀ h₀ s t u v = assocBilin γ t₀ h₀ t s v u := by
  calc
    assocBilin γ t₀ h₀ s t u v
        = γ s u (assocOperator γ t₀ h₀ t v) := rfl
    _ = γ t₀ (assocOperator γ t₀ h₀ s u) (assocOperator γ t₀ h₀ t v) :=
        (apply_assocOperator_left γ t₀ h₀ s u _).symm
    _ = γ t₀ (assocOperator γ t₀ h₀ t v) (assocOperator γ t₀ h₀ s u) :=
        hsym₀.eq _ _
    _ = γ t v (assocOperator γ t₀ h₀ s u) :=
        apply_assocOperator_left γ t₀ h₀ t v _
    _ = assocBilin γ t₀ h₀ t s v u := rfl

/-- **Self-pairing symmetry**: for symmetric `γ_{t₀}` with `γ_{t₀}` nondegenerate,
`b_{t₀}(t, t)` is automatically symmetric. -/
theorem isSymm_assocBilin_self {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) (hsym₀ : (γ t₀).IsSymm) (t : ι) :
    (assocBilin γ t₀ h₀ t t).IsSymm :=
  ⟨fun u v ↦ assocBilin_apply_comm γ t₀ h₀ hsym₀ t t u v⟩

/-- For symmetric nondegenerate `γ_{t₀}`, the associated bilinear form `b_{t₀}(s, t)` is
symmetric if and only if `b_{t₀}(s, t) = b_{t₀}(t, s)`. -/
theorem isSymm_assocBilin_iff_comm {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) (hsym₀ : (γ t₀).IsSymm) (s t : ι) :
    (assocBilin γ t₀ h₀ s t).IsSymm ↔ assocBilin γ t₀ h₀ s t = assocBilin γ t₀ h₀ t s := by
  refine ⟨fun hsym ↦ ?_, fun heq ↦ ⟨fun u v ↦ ?_⟩⟩
  · ext u v
    calc
      assocBilin γ t₀ h₀ s t u v = assocBilin γ t₀ h₀ s t v u := hsym.eq u v
      _ = assocBilin γ t₀ h₀ t s u v := assocBilin_apply_comm γ t₀ h₀ hsym₀ s t v u
  · calc
      assocBilin γ t₀ h₀ s t u v = assocBilin γ t₀ h₀ t s v u :=
        assocBilin_apply_comm γ t₀ h₀ hsym₀ s t u v
      _ = assocBilin γ t₀ h₀ s t v u := by rw [heq]

/-- If `b_{t₀}(s, t)` and `γ_s` are symmetric, then eigenvectors of `G_{t₀}(t)` for distinct
eigenvalues `μ ≠ ν` are `γ_s`-orthogonal. -/
theorem apply_eq_zero_of_mem_eigenspace_ne {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) {s t : ι} (hsyms : (γ s).IsSymm)
    (hsymb : (assocBilin γ t₀ h₀ s t).IsSymm) {μ ν : ℝ} (hμν : μ ≠ ν)
    {u v : E} (hu : u ∈ End.eigenspace (assocOperator γ t₀ h₀ t) μ)
    (hv : v ∈ End.eigenspace (assocOperator γ t₀ h₀ t) ν) :
    γ s u v = 0 := by
  have hu' : assocOperator γ t₀ h₀ t u = μ • u := End.mem_eigenspace_iff.mp hu
  have hv' : assocOperator γ t₀ h₀ t v = ν • v := End.mem_eigenspace_iff.mp hv
  have h1 : ν * γ s u v = assocBilin γ t₀ h₀ s t u v := by
    rw [assocBilin_apply, hv', map_smul, smul_eq_mul]
  have h2 : μ * γ s u v = assocBilin γ t₀ h₀ s t v u := by
    rw [assocBilin_apply, hu', map_smul, smul_eq_mul, hsyms.eq u v]
  have hdiff : (ν - μ) * γ s u v = 0 := by
    calc
      (ν - μ) * γ s u v = ν * γ s u v - μ * γ s u v := sub_mul ν μ _
      _ = assocBilin γ t₀ h₀ s t u v - assocBilin γ t₀ h₀ s t v u := by rw [h1, h2]
      _ = 0 := sub_eq_zero.mpr (hsymb.eq u v)
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hμν.symm)

/-- When `γ_{t₀}` and `γ_t` are symmetric, `γ_{t₀}` is nondegenerate, and `G_{t₀}(t)` is
diagonalizable, a vector `u` lies in the `μ`-eigenspace of `G_{t₀}(t)` if and only if `u` is
`γ_{t₀}`-orthogonal to every `ν`-eigenspace with `ν ≠ μ`. -/
theorem mem_eigenspace_iff_forall_ne_orthogonal {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) (hsym₀ : (γ t₀).IsSymm) {t : ι} (hsymt : (γ t).IsSymm)
    (hdiag : IsDiagonalizableOp (assocOperator γ t₀ h₀ t)) (μ : ℝ) (u : E) :
    u ∈ End.eigenspace (assocOperator γ t₀ h₀ t) μ ↔
      ∀ ν : ℝ, ν ≠ μ → ∀ v ∈ End.eigenspace (assocOperator γ t₀ h₀ t) ν, γ t₀ u v = 0 := by
  refine ⟨fun hu ν hν v hv ↦ ?_, fun horth ↦ ?_⟩
  · have hsymbt₀ : (assocBilin γ t₀ h₀ t₀ t).IsSymm := by
      rw [assocBilin_left_self_of_isSymm γ t₀ h₀ hsym₀ t hsymt]
      exact hsymt
    exact apply_eq_zero_of_mem_eigenspace_ne γ t₀ h₀ hsym₀ hsymbt₀ hν.symm hu hv
  · rw [End.mem_eigenspace_iff]
    rw [isDiagonalizableOp_iff_iSup_eigenspace_eq_top] at hdiag
    refine sub_eq_zero.mp (h₀.2 _ fun z ↦ ?_)
    have hzmem : z ∈ ⨆ ν : ℝ, End.eigenspace (assocOperator γ t₀ h₀ t) ν := by
      rw [hdiag]
      exact Submodule.mem_top
    have hle : (⨆ ν : ℝ, End.eigenspace (assocOperator γ t₀ h₀ t) ν) ≤
        LinearMap.ker ((γ t₀).flip (assocOperator γ t₀ h₀ t u - μ • u)) := by
      refine iSup_le fun ν w hw ↦ ?_
      simp only [LinearMap.mem_ker, LinearMap.BilinForm.flip_apply]
      have hw' : assocOperator γ t₀ h₀ t w = ν • w := End.mem_eigenspace_iff.mp hw
      have hpair : γ t₀ w (assocOperator γ t₀ h₀ t u) = ν * γ t₀ u w := by
        calc
          γ t₀ w (assocOperator γ t₀ h₀ t u)
              = γ t u w := apply_assocOperator_right γ t₀ h₀ hsym₀ t w u
          _ = γ t w u := hsymt.eq u w
          _ = γ t₀ (assocOperator γ t₀ h₀ t w) u := (apply_assocOperator_left γ t₀ h₀ t w u).symm
          _ = ν * γ t₀ u w := by
                rw [hw', map_smul, LinearMap.smul_apply, smul_eq_mul, hsym₀.eq w u]
      rw [map_sub, hpair, map_smul, smul_eq_mul, hsym₀.eq w u, ← sub_mul]
      rcases eq_or_ne ν μ with rfl | hνμ
      · simp
      · rw [horth ν hνμ w hw, mul_zero]
    have hker := hle hzmem
    simpa [LinearMap.mem_ker, LinearMap.BilinForm.flip_apply] using hker

/-- **Eigenspace invariance under `G_{t₀}(s)`**: when `γ_{t₀}, γ_s, γ_t` are symmetric, `γ_{t₀}`
is nondegenerate, `G_{t₀}(t)` is diagonalizable, and `b_{t₀}(s, t)` is symmetric, every
eigenspace of `G_{t₀}(t)` is invariant under `G_{t₀}(s)`. -/
theorem assocOperator_mem_eigenspace {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) (hsym₀ : (γ t₀).IsSymm) {s t : ι}
    (hsyms : (γ s).IsSymm) (hsymt : (γ t).IsSymm)
    (hdiag : IsDiagonalizableOp (assocOperator γ t₀ h₀ t))
    (hsymb : (assocBilin γ t₀ h₀ s t).IsSymm)
    {μ : ℝ} {u : E} (hu : u ∈ End.eigenspace (assocOperator γ t₀ h₀ t) μ) :
    assocOperator γ t₀ h₀ s u ∈ End.eigenspace (assocOperator γ t₀ h₀ t) μ := by
  rw [mem_eigenspace_iff_forall_ne_orthogonal γ t₀ h₀ hsym₀ hsymt hdiag]
  intro ν hν v hv
  rw [apply_assocOperator_left]
  exact apply_eq_zero_of_mem_eigenspace_ne γ t₀ h₀ hsyms hsymb hν.symm hu hv

/-- When `γ_{t₀}` and `γ_t` are symmetric, `γ_{t₀}` is nondegenerate, and `G_{t₀}(t)` is
diagonalizable, the restriction of `γ_{t₀}` to any eigenspace `E_μ` of `G_{t₀}(t)` is
nondegenerate. -/
theorem nondegenerate_restrict_eigenspace {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) (hsym₀ : (γ t₀).IsSymm) {t : ι} (hsymt : (γ t).IsSymm)
    (hdiag : IsDiagonalizableOp (assocOperator γ t₀ h₀ t)) (μ : ℝ) :
    ((γ t₀).restrict (End.eigenspace (assocOperator γ t₀ h₀ t) μ)).Nondegenerate := by
  refine BilinForm.nondegenerate_restrict_of_disjoint_orthogonal _ hsym₀.isRefl ?_
  rw [Submodule.disjoint_def]
  intro u hu huorth
  refine h₀.1 u fun z ↦ ?_
  have hdiag' := hdiag
  rw [isDiagonalizableOp_iff_iSup_eigenspace_eq_top] at hdiag'
  have hzmem : z ∈ ⨆ ν : ℝ, End.eigenspace (assocOperator γ t₀ h₀ t) ν := by
    rw [hdiag']
    exact Submodule.mem_top
  have hle : (⨆ ν : ℝ, End.eigenspace (assocOperator γ t₀ h₀ t) ν) ≤
      LinearMap.ker (γ t₀ u) := by
    refine iSup_le fun ν v hv ↦ ?_
    rw [LinearMap.mem_ker]
    rcases eq_or_ne ν μ with rfl | hνμ
    · rw [hsym₀.eq]
      exact BilinForm.mem_orthogonal_iff.mp huorth v hv
    · exact (mem_eigenspace_iff_forall_ne_orthogonal γ t₀ h₀ hsym₀ hsymt hdiag μ u).mp
        hu ν hνμ v hv
  simpa [LinearMap.mem_ker] using hle hzmem

/-- Restriction of `G_{t₀}(s)` to an invariant eigenspace `W = E_μ(G_{t₀}(t))` coincides with
`assocOperator` of the restricted family `fun r ↦ (γ r).restrict W`. -/
theorem assocOperator_restrict_eigenspace {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) {s : ι}
    {W : Submodule ℝ E} (hW : ∀ x ∈ W, assocOperator γ t₀ h₀ s x ∈ W)
    (h₀W : ((γ t₀).restrict W).Nondegenerate) :
    LinearMap.restrict (assocOperator γ t₀ h₀ s) hW =
      assocOperator (fun r ↦ (γ r).restrict W) t₀ h₀W s := by
  ext ⟨u, hu⟩
  have hzero : (⟨assocOperator γ t₀ h₀ s u, hW u hu⟩ : W) -
      assocOperator (fun r ↦ (γ r).restrict W) t₀ h₀W s ⟨u, hu⟩ = 0 := by
    refine h₀W.1 _ fun ⟨v, hv⟩ ↦ ?_
    simp only [map_sub, LinearMap.sub_apply, BilinForm.restrict_apply, LinearMap.domRestrict_apply]
    rw [apply_assocOperator_left]
    have h2 : ((γ t₀).restrict W)
        (assocOperator (fun r ↦ (γ r).restrict W) t₀ h₀W s ⟨u, hu⟩) ⟨v, hv⟩ = γ s u v :=
      apply_assocOperator_left (fun r ↦ (γ r).restrict W) t₀ h₀W s ⟨u, hu⟩ ⟨v, hv⟩
    simp only [BilinForm.restrict_apply, LinearMap.domRestrict_apply] at h2
    rw [h2, sub_self]
  exact congrArg Subtype.val (sub_eq_zero.mp hzero)

/-- Given two symmetric bilinear forms `γ₀` and `γ₁` on a finite-dimensional real vector space `E`
with `γ₀` nondegenerate, `{γ₀, γ₁}` is simultaneously diagonalizable if and only if `G_{0}(1)` is a
diagonalizable linear operator. -/
theorem simulDiagonalizable_pair_iff_isDiagonalizableOp
    (γ₀ γ₁ : BilinForm ℝ E) (hsym₀ : γ₀.IsSymm) (hsym₁ : γ₁.IsSymm) (h₀ : γ₀.Nondegenerate) :
    IsSimulDiagonalizableForm (fun b : Bool ↦ cond b γ₁ γ₀) ↔
      IsDiagonalizableOp (assocOperator (fun b : Bool ↦ cond b γ₁ γ₀) false h₀ true) := by
  let γ : Bool → BilinForm ℝ E := fun b ↦ cond b γ₁ γ₀
  let G := assocOperator γ false h₀ true
  refine ⟨?_, ?_⟩
  · rintro ⟨b, hb⟩
    have horth₀ : γ₀.iIsOrtho b := hb false
    have horth₁ : γ₁.iIsOrtho b := hb true
    have hdiag₀ : ∀ i, γ₀ (b i) (b i) ≠ 0 :=
      horth₀.not_isOrtho_basis_self_of_nondegenerate h₀
    refine ⟨b, fun i ↦ γ₁ (b i) (b i) / γ₀ (b i) (b i), fun i ↦ ?_⟩
    have hext : γ₀ (G (b i) - (γ₁ (b i) (b i) / γ₀ (b i) (b i)) • b i) = 0 := by
      refine b.ext fun j ↦ ?_
      dsimp only [G]
      rw [map_sub, LinearMap.sub_apply]
      change (γ false) ((assocOperator γ false h₀ true) (b i)) (b j) - _ = _
      rw [apply_assocOperator_left γ false h₀ true (b i) (b j), map_smul,
        LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      rcases eq_or_ne i j with rfl | hij
      · simp [γ, div_mul_cancel₀ _ (hdiag₀ i)]
      · have h1 : γ₁ (b i) (b j) = 0 := horth₁ hij
        have h0 : γ₀ (b i) (b j) = 0 := horth₀ hij
        simp [γ, h1, h0]
    exact sub_eq_zero.mp (h₀.1 _ fun y ↦ by rw [hext, LinearMap.zero_apply])
  · intro hdiag
    have hdiag' := hdiag
    rw [isDiagonalizableOp_iff_iSup_eigenspace_eq_top] at hdiag'
    have hsymt : (assocBilin γ false h₀ true true).IsSymm :=
      isSymm_assocBilin_self γ false h₀ hsym₀ true
    have horth_sub : ∀ μ : ℝ,
        ∃ v : Basis (Fin (finrank ℝ (End.eigenspace G μ))) ℝ (End.eigenspace G μ),
          (γ₀.restrict (End.eigenspace G μ)).iIsOrtho v := fun μ ↦
      (hsym₀.restrict (End.eigenspace G μ)).exists_orthogonal_basis_of_isAlt_imp_eq_zero
        fun halt ↦ by
          ext ⟨u, hu⟩ ⟨w, hw⟩
          have huu : γ₀ u u = 0 := by simpa using halt ⟨u, hu⟩
          have hww : γ₀ w w = 0 := by simpa using halt ⟨w, hw⟩
          have huw : γ₀ (u + w) (u + w) = 0 := by
            simpa using halt ⟨u + w, Submodule.add_mem _ hu hw⟩
          have hpol := hsym₀.polarization u w
          rw [huu, hww, huw] at hpol
          simpa using hpol
    choose v hv using horth_sub
    have horth_eq : ∀ (m₁ m₂ : ℝ), m₁ = m₂ →
        ∀ (k₁ : Fin (finrank ℝ (End.eigenspace G m₁)))
          (k₂ : Fin (finrank ℝ (End.eigenspace G m₂))),
          (v m₁ k₁ : E) ≠ (v m₂ k₂ : E) → γ₀ (v m₁ k₁) (v m₂ k₂) = 0 := by
      intro m₁ m₂ hm k₁ k₂ hne
      subst hm
      exact hv m₁ fun hk ↦ hne (congrArg (fun x ↦ (v m₁ x : E)) hk)
    obtain ⟨b, hb⟩ := exists_basis_of_iSupIndep_of_iSup_eq_top (End.eigenspace G)
      (End.eigenspaces_iSupIndep G) hdiag' v
    choose μ k hbk using hb
    refine ⟨b, fun s i j hij ↦ ?_⟩
    dsimp only [Function.onFun]
    rw [hbk i, hbk j]
    have hne_vec : (v (μ i) (k i) : E) ≠ (v (μ j) (k j) : E) := by
      rw [← hbk i, ← hbk j]
      exact b.injective.ne hij
    rcases eq_or_ne (μ i) (μ j) with hμ | hμ
    · have hv0 : γ₀ (v (μ i) (k i)) (v (μ j) (k j)) = 0 :=
        horth_eq (μ i) (μ j) hμ (k i) (k j) hne_vec
      cases s
      · exact hv0
      · have heig : G (v (μ i) (k i) : E) = (μ i) • (v (μ i) (k i) : E) :=
          End.mem_eigenspace_iff.mp (v (μ i) (k i)).2
        calc
          γ true (v (μ i) (k i)) (v (μ j) (k j))
              = γ₀ (G (v (μ i) (k i) : E)) (v (μ j) (k j)) :=
                (apply_assocOperator_left γ false h₀ true _ _).symm
          _ = (μ i) * γ₀ (v (μ i) (k i)) (v (μ j) (k j)) := by
                rw [heig, map_smul, LinearMap.smul_apply, smul_eq_mul]
          _ = 0 := by rw [hv0, mul_zero]
    · cases s
      · have hsymbt₀ : (assocBilin γ false h₀ false true).IsSymm := by
          rw [assocBilin_left_self_of_isSymm γ false h₀ hsym₀ true hsym₁]
          exact hsym₁
        exact apply_eq_zero_of_mem_eigenspace_ne γ false h₀ (s := false) hsym₀ hsymbt₀ hμ
          (v (μ i) (k i)).2 (v (μ j) (k j)).2
      · exact apply_eq_zero_of_mem_eigenspace_ne γ false h₀ (s := true) hsym₁ hsymt hμ
          (v (μ i) (k i)).2 (v (μ j) (k j)).2

end SymmetryAndEigenspaces

end Papers.arxiv_2610_37355
