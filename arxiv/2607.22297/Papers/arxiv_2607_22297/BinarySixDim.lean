module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, "On the Maximality of
   Additive Codes", arXiv:2607.22297 (v1), https://arxiv.org/abs/2607.22297. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22297.AdditiveExtension
public import Papers.arxiv_2607_22297.BinarySixDirection

import PaperLib.LinearAlgebra.LinearSet.AffineDirectionLine
import PaperLib.LinearAlgebra.LinearSet.Basic
import PaperLib.LinearAlgebra.Projectivization.Subspace
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.Algebra.CharP.Two
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Six-Dimensional Binary Direction Solids and $(n, 3, d)_{4/2}$-Codes

This module completes the formalization of Section 5 (`\label{sec:43}`) of Alderson
(`arXiv:2607.22297v1`), under standard Lean axioms:

1. **Six-dimensional binary direction-solid theorem (`thm:dir16`)**: Step 4 lifts a plane
   `τ ⊆ crossDiffDirSet B E` in $\mathrm{PG}(4, 2)$ along the quotient map `π` to a solid
   `U` of vector dimension `4` in `affineDirectionSet (ZMod 2) T`
   (`exists_solid_subset_affineDirectionSet_fin_six_zmod_two`), and transfers this result via
   semilinear equivalence to any $6$-dimensional vector space over a field of order $2$
   (`exists_solid_subset_affineDirectionSet_of_card_eq_two`).
2. **Additive $(n, 3, d)_{4/2}$-code extension and maximality (`thm:43`, `cor:43max`)**:
   equivalence of general extendability and additive extendability
   (`isExtendable_iff_isAdditivelyExtendable_six_four_two`) and the four-way TFAE maximality
   characterization (`isMaximal_tfae_six_four_two`), generalized beyond nondegenerate codes.

## Main declarations

* `exists_solid_subset_affineDirectionSet_fin_six_zmod_two`
* `exists_solid_subset_affineDirectionSet_of_card_eq_two`
* `isExtendable_iff_isAdditivelyExtendable_six_four_two`
* `isMaximal_tfae_six_four_two`

## Source correspondence

Citing `Additive-Extensions-Arxiv.tex` (`arXiv:2607.22297v1`):

* Theorem `\label{thm:dir16}` (Step 4 and full statement):
  `exists_solid_subset_affineDirectionSet_fin_six_zmod_two`,
  `exists_solid_subset_affineDirectionSet_of_card_eq_two`.
* Theorem `\label{thm:43}`: `isExtendable_iff_isAdditivelyExtendable_six_four_two`.
* Corollary `\label{cor:43max}`: `isMaximal_tfae_six_four_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22297

open scoped LinearAlgebra.Projectivization

/-! ### 1. Theorem `thm:dir16`: Direction Solids in $\mathrm{PG}(5, 2)$ -/

section SixDimDirectionSolid

/-- **Theorem `thm:dir16`**: every $16$-element subset `T ⊆ Fin 6 → ZMod 2` determines all $15$
projective points of some solid `U` (`Module.finrank (ZMod 2) U.submodule = 4`) inside
`Projectivization.affineDirectionSet (ZMod 2) T`. -/
theorem exists_solid_subset_affineDirectionSet_fin_six_zmod_two
    {T : Set (Fin 6 → ZMod 2)} (hT : T.ncard = 16) :
    ∃ U : Projectivization.Subspace (ZMod 2) (Fin 6 → ZMod 2),
      Module.finrank (ZMod 2) U.submodule = 4 ∧
      (U : Set (ℙ (ZMod 2) (Fin 6 → ZMod 2))) ⊆
        Projectivization.affineDirectionSet (ZMod 2) T := by
  obtain ⟨v₀, W, hW, hWT, hT', _⟩ := exists_subspace_subset_translate_of_ncard_sixteen hT
  let T' : Set (Fin 6 → ZMod 2) := (fun x ↦ v₀ + x) '' T
  have hdir_eq : Projectivization.affineDirectionSet (ZMod 2) T' =
      Projectivization.affineDirectionSet (ZMod 2) T :=
    Projectivization.affineDirectionSet_image_add_left v₀ T
  by_cases hcov : ∃ Lbar : Projectivization.Subspace (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W),
      Module.finrank (ZMod 2) Lbar.submodule = 2 ∧ ∀ x ∈ Lbar, IsCovered T' W x
  · obtain ⟨Lbar, hLbar, hLcov⟩ := hcov
    obtain ⟨U, hUdim, hUsub⟩ := exists_solid_of_covered_line W hW hWT hLbar hLcov
    exact ⟨U, hUdim, hdir_eq ▸ hUsub⟩
  · obtain ⟨p, π, B, E, hpW, hp0, hker, hsurj, hB_eq, hE_eq, hBE, hB6, hB8, hsum⟩ :=
      exists_quotient_BE_of_no_covered_line W hW hWT hT' hcov
    obtain ⟨τ, hτdim, hτsub⟩ :=
      exists_plane_subset_crossDiffDirSet_fin_five_zmod_two hBE hsum hB6 hB8
    let U₀ : Submodule (ZMod 2) (Fin 6 → ZMod 2) := τ.submodule.comap π
    let f : U₀ →ₗ[ZMod 2] τ.submodule :=
      (π.domRestrict U₀).codRestrict τ.submodule (fun ⟨_, hu⟩ ↦ hu)
    have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨⟨x, hy⟩, rfl⟩
    have hker_f : (ZMod 2 ∙ p) ≃ₗ[ZMod 2] LinearMap.ker f :=
      { toFun := fun ⟨w, hw⟩ ↦ ⟨⟨w, show π w ∈ τ.submodule by
            rw [← hker] at hw
            rw [LinearMap.mem_ker.mp hw]
            exact τ.submodule.zero_mem⟩,
          by
            rw [LinearMap.mem_ker]
            apply Subtype.ext
            rw [← hker] at hw
            exact LinearMap.mem_ker.mp hw⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun ⟨⟨w, _⟩, hw⟩ ↦
          ⟨w, hker ▸ LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hw))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hrank := LinearMap.finrank_range_add_finrank_ker f
    have hdimU₀ : Module.finrank (ZMod 2) U₀ = 4 := by
      rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, hτdim, ← hker_f.finrank_eq,
        finrank_span_singleton hp0] at hrank
      omega
    refine ⟨U₀.projectivization, by rwa [Projectivization.Subspace.submodule.apply_symm_apply], ?_⟩
    rw [← hdir_eq]
    intro P hP
    induction P using Projectivization.ind with | h u hu =>
    have huU : π u ∈ τ.submodule := (Submodule.mk_mem_projectivization_iff U₀ hu).mp hP
    by_cases hπu : π u = 0
    · have hu_ker : u ∈ ZMod 2 ∙ p := hker ▸ LinearMap.mem_ker.mpr hπu
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu_ker
      have hu_eq : p = u := by
        rcases zmod_two_eq_zero_or_one c with rfl | rfl
        · exfalso; apply hu; simpa using hc.symm
        · simpa using hc
      exact (mk_mem_affineDirectionSet_zmod_two_iff hu).mpr
        ⟨p, hWT hpW, 0, hWT W.zero_mem, by rw [add_zero, hu_eq]⟩
    · have hmkτ : Projectivization.mk (ZMod 2) (π u) hπu ∈ τ :=
        (Projectivization.Subspace.mem_submodule_iff τ hπu).mp huU
      obtain ⟨β, hβ, γ, hγ, hβγ⟩ := (mk_mem_crossDiffDirSet_iff hπu).mp (hτsub hmkτ)
      rw [hB_eq] at hβ
      rw [hE_eq] at hγ
      obtain ⟨lam, hπlam, hlamT, hlampT⟩ := hβ
      obtain ⟨μ, hμT, hπμ⟩ := hγ
      have hker_mem : u + (lam + μ) ∈ ZMod 2 ∙ p := by
        rw [← hker, LinearMap.mem_ker, map_add, map_add, hπlam, hπμ, hβγ]
        exact TauCeti.add_self_eq_zero_of_charTwo (ZMod 2) (π u)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hker_mem
      rcases zmod_two_eq_zero_or_one c with rfl | rfl
      · have hsum0 : u + (lam + μ) = 0 := by simpa using hc.symm
        have hlamμ : lam + μ = u :=
          ((TauCeti.add_eq_zero_iff_eq_of_charTwo (ZMod 2)).mp hsum0).symm
        exact (mk_mem_affineDirectionSet_zmod_two_iff hu).mpr ⟨lam, hlamT, μ, hμT, hlamμ⟩
      · have hp_eq : p = u + (lam + μ) := by simpa using hc
        have hsum_u : (lam + p) + μ = u := by
          calc
            (lam + p) + μ = p + (lam + μ) := by abel
            _ = (u + (lam + μ)) + (lam + μ) := by rw [hp_eq]
            _ = u + ((lam + μ) + (lam + μ)) := by abel
            _ = u := by rw [TauCeti.add_self_eq_zero_of_charTwo (ZMod 2), add_zero]
        exact (mk_mem_affineDirectionSet_zmod_two_iff hu).mpr ⟨lam + p, hlampT, μ, hμT, hsum_u⟩

private lemma exists_solid_semilinearEquiv {F F' V W : Type*} [Field F] [Field F']
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F' W]
    {σ : F →+* F'} {τ : F' →+* F} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (e : V ≃ₛₗ[σ] W)
    (hV : ∀ T : Set V, T.ncard = 16 →
      ∃ U : Projectivization.Subspace F V, Module.finrank F U.submodule = 4 ∧
        (U : Set (ℙ F V)) ⊆ Projectivization.affineDirectionSet F T)
    {T : Set W} (hT : T.ncard = 16) :
    ∃ U : Projectivization.Subspace F' W, Module.finrank F' U.submodule = 4 ∧
      (U : Set (ℙ F' W)) ⊆ Projectivization.affineDirectionSet F' T := by
  have hpre : (e.symm '' T).ncard = 16 := by
    rw [Set.ncard_image_of_injective T e.symm.injective, hT]
  obtain ⟨U, hdim, hsub⟩ := hV (e.symm '' T) hpre
  refine ⟨Projectivization.Subspace.map e.toLinearMap e.injective U, ?_, ?_⟩
  · rw [Projectivization.Subspace.submodule_map]
    exact (e.submoduleMap U.submodule).finrank_eqₛₗ.symm.trans hdim
  · intro Q hQ
    rw [Projectivization.Subspace.coe_map] at hQ
    obtain ⟨P, hPU, rfl⟩ := hQ
    have hdir := Set.mem_image_of_mem (Projectivization.semilinearMapEquiv e) (hsub hPU)
    rw [← Projectivization.affineDirectionSet_image_semilinearEquiv e (e.symm '' T)] at hdir
    have himg : e '' (e.symm '' T) = T := by
      ext w
      simp only [Set.mem_image]
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hw⟩ ↦ by simpa [← hw] using hx,
        fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩
    rwa [himg] at hdir

/-- Transfer of `thm:dir16` to any $6$-dimensional vector space over a finite field of order
$2$: every $16$-element subset `T ⊆ V` determines all $15$ projective points of some solid `U`
(`Module.finrank F U.submodule = 4`) inside `Projectivization.affineDirectionSet F T`. -/
theorem exists_solid_subset_affineDirectionSet_of_card_eq_two {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hcard : Nat.card F = 2) (hdim : Module.finrank F V = 6)
    {T : Set V} (hT : T.ncard = 16) :
    ∃ U : Projectivization.Subspace F V,
      Module.finrank F U.submodule = 4 ∧
      (U : Set (ℙ F V)) ⊆ Projectivization.affineDirectionSet F T := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have h2 : Fintype.card F = 2 := by simpa [Nat.card_eq_fintype_card] using hcard
  let φ : ZMod 2 ≃+* F := ZMod.ringEquivOfPrime F (by decide) h2
  have _ : RingHomInvPair φ.toRingHom φ.symm.toRingHom :=
    ⟨RingHom.ext φ.symm_apply_apply, RingHom.ext φ.apply_symm_apply⟩
  have _ : RingHomInvPair φ.symm.toRingHom φ.toRingHom :=
    ⟨RingHom.ext φ.apply_symm_apply, RingHom.ext φ.symm_apply_apply⟩
  let eF : (Fin 6 → ZMod 2) ≃ₛₗ[φ.toRingHom] (Fin 6 → F) :=
    { toFun := fun x i ↦ φ (x i)
      map_add' := fun x y ↦ by ext i; simp [map_add]
      map_smul' := fun c x ↦ by ext i; simp [map_mul]
      invFun := fun y i ↦ φ.symm (y i)
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext i; simp }
  have hF6 : ∀ S : Set (Fin 6 → F), S.ncard = 16 →
      ∃ U : Projectivization.Subspace F (Fin 6 → F),
        Module.finrank F U.submodule = 4 ∧
        (U : Set (ℙ F (Fin 6 → F))) ⊆ Projectivization.affineDirectionSet F S := fun S hS ↦
    exists_solid_semilinearEquiv eF
      (fun _ h ↦ exists_solid_subset_affineDirectionSet_fin_six_zmod_two h) hS
  exact exists_solid_semilinearEquiv
    ((Module.finBasis F V).reindex (finCongr hdim)).equivFun.symm hF6 hT

end SixDimDirectionSolid

/-! ### 2. Extension and Maximality for $(n, 3, d)_{4/2}$-Codes (`thm:43`, `cor:43max`) -/

section SixFourTwoCodes

/-- **Theorem `thm:43`**: an additive $(n, 3, d)_{4/2}$-code is extendable if and only if it
admits an additive extension (generalizing `thm:43` beyond nondegenerate codes). -/
theorem isExtendable_iff_isAdditivelyExtendable_six_four_two
    {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E] [DecidableEq E]
    (hF : Nat.card F = 2) (hm : Module.finrank F E = 2) {n d : ℕ}
    {C : Submodule F (Fin n → E)} (hC : IsAdditiveCode F E n 3 d C) :
    IsExtendable (Fintype.card E) n 3 d (C : Set (Fin n → E)) ↔
      IsAdditivelyExtendable F E n 3 d C := by
  refine ⟨fun hex ↦ ?_, fun hadd ↦ hadd.isExtendable⟩
  have _ : Finite F := hC.finite_left
  let ε := hC.encodingEquiv
  obtain ⟨T, hTcard, hTtrans⟩ := hex.exists_transversal_ncard_eq hC ε
  have hT16 : T.ncard = 16 := by
    rw [hTcard, hF, hm]
    norm_num
  have hdim : Module.finrank F (Fin (3 * Module.finrank F E) → F) = 6 := by
    rw [Module.finrank_fin_fun, hm]
  obtain ⟨U, hUdim, hUsub⟩ := exists_solid_subset_affineDirectionSet_of_card_eq_two hF hdim hT16
  have hUdisj : Disjoint (U : Set (ℙ F (Fin (3 * Module.finrank F E) → F)))
      (fatPoints (dualSystem ε) d) :=
    (isTransversal_iff.mp hTtrans).mono_left hUsub
  have hUdim' : Module.finrank F U.submodule = 3 * Module.finrank F E - Module.finrank F E := by
    rw [hUdim, hm]
  exact (isAdditivelyExtendable_iff_exists_disjoint_flat hC ε).mpr ⟨U, hUdim', hUdisj⟩

/-- **Corollary `cor:43max`**: an additive $(n, 3, d)_{4/2}$-code is maximal iff it is additively
maximal iff every solid of $\mathrm{PG}(5, 2)$ meets `fatPoints (dualSystem ε) d` iff its
projective system of lines in $\mathrm{PG}(5, 2)$ is complete (generalizing `cor:43max` beyond
nondegenerate codes). -/
theorem isMaximal_tfae_six_four_two
    {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E] [DecidableEq E]
    (hF : Nat.card F = 2) (hm : Module.finrank F E = 2) {n d : ℕ}
    {C : Submodule F (Fin n → E)} (hC : IsAdditiveCode F E n 3 d C)
    (b : Module.Basis (Fin 2) F E)
    (ε : (Fin (3 * Module.finrank F E) → F) ≃ₗ[F] C) :
    [ IsMaximal (Fintype.card E) n 3 d (C : Set (Fin n → E)),
      IsAdditivelyMaximal F E n 3 d C,
      ∀ U : Projectivization.Subspace F (Fin (3 * Module.finrank F E) → F),
        Module.finrank F U.submodule = 4 →
          ((U : Set (ℙ F (Fin (3 * Module.finrank F E) → F))) ∩
            fatPoints (dualSystem ε) d).Nonempty,
      ¬ ∃ (σ : Projectivization.Subspace F (Fin (3 * Module.finrank F E) → F))
          (C' : Submodule F (Fin (n + 1) → E))
          (ε' : (Fin (3 * Module.finrank F E) → F) ≃ₗ[F] C'),
          Module.finrank F σ.submodule = Module.finrank F E ∧
            IsAdditiveCode F E (n + 1) 3 (d + 1) C' ∧
            Fin.snoc (projSystem b ε) σ = projSystem b ε' ].TFAE := by
  have h12 : IsMaximal (Fintype.card E) n 3 d (C : Set (Fin n → E)) ↔
      IsAdditivelyMaximal F E n 3 d C := by
    rw [isMaximal_iff, isAdditivelyMaximal_iff,
      isExtendable_iff_isAdditivelyExtendable_six_four_two hF hm hC]
    exact and_congr_left fun _ ↦ ⟨fun _ ↦ hC, fun _ ↦ hC.isGeneralCode⟩
  have htfae := isAdditivelyMaximal_tfae hC ε b
  have h3m : 3 * Module.finrank F E - Module.finrank F E = 4 := by omega
  have h23 := htfae.out 1 2
  have h34 := htfae.out 2 3
  rw [h3m] at h23 h34
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 3 ↔ 4 := h34
  tfae_finish

end SixFourTwoCodes

end Papers.arxiv_2607_22297
