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

public import Papers.arxiv_2610_37355.PairAndSymmetry

import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.Spectral.Relative

/-!
# Main Coordinate-Free Theorem and Definite-Pencil Corollary

This module formalizes the main coordinate-free theorem and definite-pencil corollary of Section 2
of Leandro G. Gomes, *Simultaneous diagonalization via congruence: Nondegenerate families of
symmetric matrices* (`arXiv:2610.37355v1`).

## Main declarations

* `Papers.arxiv_2610_37355.simulDiagonalizableForm_iff`: Theorem 2
  (`\ref{Thm:SimultaneousDiagonalization}`), establishing that a nondegenerate family
  `{γ_t}_{t ∈ I}` of symmetric bilinear forms on a finite-dimensional real vector space `E` (with
  `γ_{t₀}` nondegenerate) is simultaneously diagonalizable if and only if (SD1) each operator
  `G_{t₀}(t)` is diagonalizable and (SD2) each bilinear form `b_{t₀}(s, t)` is symmetric.
* `Papers.arxiv_2610_37355.IsPosDefForm.nondegenerate`,
  `Papers.arxiv_2610_37355.IsNegDefForm.nondegenerate`,
  `Papers.arxiv_2610_37355.IsDefiniteForm.nondegenerate`: every positive or negative definite
  symmetric bilinear form is nondegenerate.
* `Papers.arxiv_2610_37355.IsDefiniteForm.isDiagonalizableOp_assocOperator`: when `γ_{t₀}` is
  positive or negative definite and `γ_t` is symmetric, `G_{t₀}(t)` is self-adjoint with respect
  to `±γ_{t₀}` and hence diagonalizable.
* `Papers.arxiv_2610_37355.simulDiagonalizableForm_iff_of_isDefinite`: Corollary 2
  (`\ref{Cor:SimultaneousDiagonalization}`), showing that if `γ_{t₀}` is positive or negative
  definite, `{γ_t}_{t ∈ I}` is simultaneously diagonalizable if and only if `b_{t₀}(s, t)` is
  symmetric for all `s, t ∈ I`.

## Source correspondence

* `Diagonalization.tex` (`arXiv:2610.37355v1`, Section 2):
  * Theorem 2 (, lines 198–289):
    `simulDiagonalizableForm_iff`.
  * Definiteness discussion and Corollary 2 (,
    lines 294–304): `IsPosDefForm.nondegenerate`, `IsNegDefForm.nondegenerate`,
    `IsDefiniteForm.nondegenerate`, `IsDefiniteForm.isDiagonalizableOp_assocOperator`,
    `simulDiagonalizableForm_iff_of_isDefinite`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37355

open LinearMap (BilinForm)
open Module
open scoped InnerProductSpace

section MainTheorem

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real vector space `E`, a family `{γ_t}_{t ∈ ι}` of symmetric bilinear
forms with a nondegenerate element `γ_{t₀}` is simultaneously diagonalizable if and only if:
1. `(SD1)` For every `t ∈ ι`, `G_{t₀}(t)` is a diagonalizable operator on `E`;
2. `(SD2)` For every `s, t ∈ ι`, the associated bilinear form `b_{t₀}(s, t)` is symmetric. -/
theorem simulDiagonalizableForm_iff {ι : Type*} (γ : ι → BilinForm ℝ E)
    (hsym : ∀ t : ι, (γ t).IsSymm) (t₀ : ι) (h₀ : (γ t₀).Nondegenerate) :
    IsSimulDiagonalizableForm γ ↔
      (∀ t : ι, IsDiagonalizableOp (assocOperator γ t₀ h₀ t)) ∧
      (∀ s t : ι, (assocBilin γ t₀ h₀ s t).IsSymm) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b, hb⟩
    refine ⟨fun t ↦ ?_, fun s t ↦ ?_⟩
    · have hpair : IsSimulDiagonalizableForm (fun r : Bool ↦ cond r (γ t) (γ t₀)) := by
        refine ⟨b, fun r ↦ ?_⟩
        cases r
        · exact hb t₀
        · exact hb t
      exact (simulDiagonalizable_pair_iff_isDiagonalizableOp (γ t₀) (γ t)
        (hsym t₀) (hsym t) h₀).mp hpair
    · have hdiag₀ : ∀ i, γ t₀ (b i) (b i) ≠ 0 :=
        (hb t₀).not_isOrtho_basis_self_of_nondegenerate h₀
      let d : Fin (finrank ℝ E) → ℝ := fun i ↦ γ t (b i) (b i) / γ t₀ (b i) (b i)
      have hGb : ∀ i, assocOperator γ t₀ h₀ t (b i) = d i • b i := by
        intro i
        have hext : γ t₀ (assocOperator γ t₀ h₀ t (b i) - d i • b i) = 0 := by
          refine b.ext fun j ↦ ?_
          rw [map_sub, LinearMap.sub_apply, apply_assocOperator_left, map_smul,
            LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
          rcases eq_or_ne i j with rfl | hij
          · simp [d, div_mul_cancel₀ _ (hdiag₀ i)]
          · rw [(hb t) hij, (hb t₀) hij, mul_zero, sub_self]
        exact sub_eq_zero.mp (h₀.1 _ fun y ↦ by rw [hext, LinearMap.zero_apply])
      refine (BilinForm.isSymm_iff_basis b).mpr fun i j ↦ ?_
      simp only [assocBilin_apply, hGb, map_smul, smul_eq_mul]
      rcases eq_or_ne i j with rfl | hij
      · rfl
      · rw [(hb s) hij, (hb s) hij.symm, mul_zero, mul_zero]
  · rintro ⟨hSD1, hSD2⟩
    suffices h_ind : ∀ (n : ℕ) (V : Type _) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
        finrank ℝ V = n → ∀ (γ' : ι → BilinForm ℝ V),
        (∀ t : ι, (γ' t).IsSymm) → (h₀' : (γ' t₀).Nondegenerate) →
        (∀ t : ι, IsDiagonalizableOp (assocOperator γ' t₀ h₀' t)) →
        (∀ s t : ι, (assocBilin γ' t₀ h₀' s t).IsSymm) →
        IsSimulDiagonalizableForm γ' from
      h_ind (finrank ℝ E) E rfl γ hsym h₀ hSD1 hSD2
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro V _ _ _ hdim γ' hsym' h₀' hSD1' hSD2'
      by_cases hscalar : ∀ t : ι, ∃ c : ℝ, assocOperator γ' t₀ h₀' t = c • LinearMap.id
      · choose c hc using hscalar
        have horth₀ : ∃ b : Basis (Fin (finrank ℝ V)) ℝ V, (γ' t₀).iIsOrtho b :=
          (hsym' t₀).exists_orthogonal_basis_of_isAlt_imp_eq_zero fun halt ↦ by
            ext u w
            have huu : γ' t₀ u u = 0 := by simpa using halt u
            have hww : γ' t₀ w w = 0 := by simpa using halt w
            have huw : γ' t₀ (u + w) (u + w) = 0 := by simpa using halt (u + w)
            have hpol := (hsym' t₀).polarization u w
            rw [huu, hww, huw] at hpol
            simpa using hpol
        obtain ⟨b, hb⟩ := horth₀
        refine ⟨b, fun t i j hij ↦ ?_⟩
        dsimp only [Function.onFun]
        rw [← apply_assocOperator_left γ' t₀ h₀' t (b i) (b j), hc t,
          LinearMap.smul_apply, LinearMap.id_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul, hb hij, mul_zero]
      · push Not at hscalar
        obtain ⟨t₁, ht₁⟩ := hscalar
        let G₁ := assocOperator γ' t₀ h₀' t₁
        have hlt : ∀ μ : ℝ, finrank ℝ (End.eigenspace G₁ μ) < n := by
          intro μ
          rw [← hdim]
          refine Submodule.finrank_lt fun htop ↦ ht₁ μ (LinearMap.ext fun u ↦ ?_)
          have hu : u ∈ End.eigenspace G₁ μ := htop ▸ Submodule.mem_top
          exact End.mem_eigenspace_iff.mp hu
        have hsub : ∀ μ : ℝ,
            ∃ v : Basis (Fin (finrank ℝ (End.eigenspace G₁ μ))) ℝ (End.eigenspace G₁ μ),
              ∀ s : ι, ((γ' s).restrict (End.eigenspace G₁ μ)).iIsOrtho v := by
          intro μ
          let W := End.eigenspace G₁ μ
          have hW_inv : ∀ s : ι, ∀ x ∈ W, assocOperator γ' t₀ h₀' s x ∈ W := fun s x hx ↦
            assocOperator_mem_eigenspace γ' t₀ h₀' (hsym' t₀) (hsym' s) (hsym' t₁)
              (hSD1' t₁) (hSD2' s t₁) hx
          have h₀W : ((γ' t₀).restrict W).Nondegenerate :=
            nondegenerate_restrict_eigenspace γ' t₀ h₀' (hsym' t₀) (hsym' t₁) (hSD1' t₁) μ
          have hsymW : ∀ s : ι, ((γ' s).restrict W).IsSymm := fun s ↦ (hsym' s).restrict W
          have hSD1W : ∀ s : ι,
              IsDiagonalizableOp (assocOperator (fun r ↦ (γ' r).restrict W) t₀ h₀W s) := by
            intro s
            rw [← assocOperator_restrict_eigenspace γ' t₀ h₀' (hW_inv s) h₀W]
            exact (hSD1' s).restrict (hW_inv s)
          have hSD2W : ∀ s t : ι,
              (assocBilin (fun r ↦ (γ' r).restrict W) t₀ h₀W s t).IsSymm := by
            refine fun s t ↦ ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
            have hres_eq : ∀ (r : ι) (x : W),
                (assocOperator (fun q ↦ (γ' q).restrict W) t₀ h₀W r x : V) =
                  assocOperator γ' t₀ h₀' r x := by
              intro r x
              have h := congrArg (fun f : W →ₗ[ℝ] W ↦ (f x : V))
                (assocOperator_restrict_eigenspace γ' t₀ h₀' (hW_inv r) h₀W)
              simpa [LinearMap.restrict_apply] using h.symm
            simp only [assocBilin_apply, BilinForm.restrict_apply, LinearMap.domRestrict_apply,
              hres_eq]
            exact (hSD2' s t).eq u v
          exact ih (finrank ℝ W) (hlt μ) W rfl (fun r ↦ (γ' r).restrict W)
            hsymW h₀W hSD1W hSD2W
        choose v hv using hsub
        have horth_eq : ∀ (m₁ m₂ : ℝ), m₁ = m₂ → ∀ (s : ι)
            (k₁ : Fin (finrank ℝ (End.eigenspace G₁ m₁)))
            (k₂ : Fin (finrank ℝ (End.eigenspace G₁ m₂))),
            (v m₁ k₁ : V) ≠ (v m₂ k₂ : V) → γ' s (v m₁ k₁) (v m₂ k₂) = 0 := by
          intro m₁ m₂ hm s k₁ k₂ hne
          subst hm
          exact hv m₁ s fun hk ↦ hne (congrArg (fun x ↦ (v m₁ x : V)) hk)
        obtain ⟨b, hb⟩ := exists_basis_of_iSupIndep_of_iSup_eq_top (End.eigenspace G₁)
          (End.eigenspaces_iSupIndep G₁)
          ((isDiagonalizableOp_iff_iSup_eigenspace_eq_top G₁).mp (hSD1' t₁)) v
        choose μ k hbk using hb
        refine ⟨b, fun s i j hij ↦ ?_⟩
        dsimp only [Function.onFun]
        rw [hbk i, hbk j]
        have hne_vec : (v (μ i) (k i) : V) ≠ (v (μ j) (k j) : V) := by
          rw [← hbk i, ← hbk j]
          exact b.injective.ne hij
        rcases eq_or_ne (μ i) (μ j) with hμ | hμ
        · exact horth_eq (μ i) (μ j) hμ s (k i) (k j) hne_vec
        · exact apply_eq_zero_of_mem_eigenspace_ne γ' t₀ h₀' (hsym' s) (hSD2' s t₁) hμ
            (v (μ i) (k i)).2 (v (μ j) (k j)).2

end MainTheorem

/-! ### Definiteness and Corollary 2 -/

section DefiniteForms

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Every positive definite symmetric bilinear form is nondegenerate. -/
theorem IsPosDefForm.nondegenerate {γ : BilinForm ℝ E} (hpos : IsPosDefForm γ) :
    γ.Nondegenerate :=
  ((BilinForm.posDef_toQuadraticMap_iff_isPosSemidef_and_nondegenerate γ hpos.1).mp
    ((isPosDefForm_iff γ).mp hpos).2).2

omit [FiniteDimensional ℝ E] in
/-- Every negative definite symmetric bilinear form is nondegenerate. -/
theorem IsNegDefForm.nondegenerate {γ : BilinForm ℝ E} (hneg : IsNegDefForm γ) :
    γ.Nondegenerate := by
  have h := IsPosDefForm.nondegenerate hneg
  refine ⟨fun x hx ↦ h.1 x fun y ↦ ?_, fun x hx ↦ h.2 x fun y ↦ ?_⟩
  · simpa using hx y
  · simpa using hx y

omit [FiniteDimensional ℝ E] in
/-- Every positive or negative definite symmetric bilinear form is nondegenerate. -/
theorem IsDefiniteForm.nondegenerate {γ : BilinForm ℝ E} (hdef : IsDefiniteForm γ) :
    γ.Nondegenerate :=
  hdef.elim IsPosDefForm.nondegenerate IsNegDefForm.nondegenerate

/-- When `γ_{t₀}` is positive definite and `γ_t` is symmetric, `G_{t₀}(t)` is self-adjoint with
respect to `γ_{t₀}` and hence is a diagonalizable operator on `E`. -/
theorem IsPosDefForm.isDiagonalizableOp_assocOperator {ι : Type*} (γ : ι → BilinForm ℝ E)
    (t₀ : ι) (hpos : IsPosDefForm (γ t₀)) (h₀ : (γ t₀).Nondegenerate)
    (t : ι) (hsymt : (γ t).IsSymm) :
    IsDiagonalizableOp (assocOperator γ t₀ h₀ t) := by
  obtain ⟨e, he⟩ :=
    BilinForm.exists_linearEquiv_euclideanSpace_apply_apply hpos.1 hpos.2
  let E₀ := EuclideanSpace ℝ (Fin (finrank ℝ E))
  let T : E₀ →ₗ[ℝ] E₀ :=
    e.symm.toLinearMap.comp ((assocOperator γ t₀ h₀ t).comp e.toLinearMap)
  have hTsym : T.IsSymmetric := by
    intro x y
    have hx : e (T x) = assocOperator γ t₀ h₀ t (e x) := by
      simp [T]
    have hy : e (T y) = assocOperator γ t₀ h₀ t (e y) := by
      simp [T]
    calc
      ⟪T x, y⟫_ℝ = γ t₀ (e (T x)) (e y) := (he (T x) y).symm
      _ = γ t₀ (assocOperator γ t₀ h₀ t (e x)) (e y) := by rw [hx]
      _ = γ t (e x) (e y) := apply_assocOperator_left γ t₀ h₀ t (e x) (e y)
      _ = γ t (e y) (e x) := hsymt.eq (e x) (e y)
      _ = γ t₀ (assocOperator γ t₀ h₀ t (e y)) (e x) :=
          (apply_assocOperator_left γ t₀ h₀ t (e y) (e x)).symm
      _ = γ t₀ (e (T y)) (e x) := by rw [hy]
      _ = ⟪T y, x⟫_ℝ := he (T y) x
      _ = ⟪x, T y⟫_ℝ := real_inner_comm x (T y)
  have hfinE₀ : finrank ℝ E₀ = finrank ℝ E := e.finrank_eq
  let bE : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E₀ := hTsym.eigenvectorBasis hfinE₀
  let b : Basis (Fin (finrank ℝ E)) ℝ E := bE.toBasis.map e
  refine ⟨b, fun i ↦ hTsym.eigenvalues hfinE₀ i, fun i ↦ ?_⟩
  have heig := hTsym.apply_eigenvectorBasis hfinE₀ i
  have happly : e (T (bE i)) = assocOperator γ t₀ h₀ t (e (bE i)) := by
    simp [T]
  have hb_eq : b i = e (bE i) := by
    simp [b]
  rw [hb_eq, ← happly, heig, map_smul, RCLike.ofReal_real_eq_id, id_eq]

/-- Negating the entire family preserves the associated operator `G_{t₀}(t)`. -/
theorem assocOperator_neg {ι : Type*} (γ : ι → BilinForm ℝ E) (t₀ : ι)
    (h₀ : (γ t₀).Nondegenerate) (h₀neg : (-γ t₀).Nondegenerate) (t : ι) :
    assocOperator (fun r ↦ -γ r) t₀ h₀neg t = assocOperator γ t₀ h₀ t := by
  ext u
  refine sub_eq_zero.mp (h₀.1 _ fun v ↦ ?_)
  have h1 : (-γ t₀) (assocOperator (fun r ↦ -γ r) t₀ h₀neg t u) v = (-γ t) u v :=
    apply_assocOperator_left (fun r ↦ -γ r) t₀ h₀neg t u v
  simp only [BilinForm.neg_apply, neg_inj] at h1
  rw [map_sub, LinearMap.sub_apply, h1, apply_assocOperator_left, sub_self]

/-- When `γ_{t₀}` is positive or negative definite and `γ_t` is symmetric, `G_{t₀}(t)` is a
diagonalizable operator on `E`. -/
theorem IsDefiniteForm.isDiagonalizableOp_assocOperator {ι : Type*} (γ : ι → BilinForm ℝ E)
    (t₀ : ι) (hdef : IsDefiniteForm (γ t₀)) (h₀ : (γ t₀).Nondegenerate)
    (t : ι) (hsymt : (γ t).IsSymm) :
    IsDiagonalizableOp (assocOperator γ t₀ h₀ t) := by
  rcases hdef with hpos | hneg
  · exact hpos.isDiagonalizableOp_assocOperator γ t₀ h₀ t hsymt
  · have h₀neg : (-γ t₀).Nondegenerate := IsPosDefForm.nondegenerate hneg
    rw [← assocOperator_neg γ t₀ h₀ h₀neg t]
    exact hneg.isDiagonalizableOp_assocOperator (fun r ↦ -γ r) t₀ h₀neg t hsymt.neg

/-- If `γ_{t₀}` is positive or negative definite for some `t₀ ∈ ι`, then a family
`{γ_t}_{t ∈ ι}` of symmetric bilinear forms on a finite-dimensional real vector space is
simultaneously diagonalizable if and only if for each `s, t ∈ ι`, the bilinear form `b_{t₀}(s, t)`
is symmetric. -/
theorem simulDiagonalizableForm_iff_of_isDefinite {ι : Type*} (γ : ι → BilinForm ℝ E)
    (hsym : ∀ t : ι, (γ t).IsSymm) (t₀ : ι) (hdef : IsDefiniteForm (γ t₀)) :
    IsSimulDiagonalizableForm γ ↔
      ∀ s t : ι, (assocBilin γ t₀ hdef.nondegenerate s t).IsSymm := by
  let h₀ := hdef.nondegenerate
  rw [simulDiagonalizableForm_iff γ hsym t₀ h₀]
  exact ⟨fun h ↦ h.2, fun h ↦
    ⟨fun t ↦ hdef.isDiagonalizableOp_assocOperator γ t₀ h₀ t (hsym t), h⟩⟩

end DefiniteForms

end Papers.arxiv_2610_37355
