module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duy Ho, "On systematicity of linear
   function-correcting codes", arXiv:2608.29389 (v1), https://arxiv.org/abs/2608.29389. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29389.FreeExact
public import TauCeti.InformationTheory.Coding.Equivalence

import PaperLib.InformationTheory.Coding.SingletonBound
import TauCeti.InformationTheory.Coding.Systematic.Basic

/-!
# Singleton/Griesmer Bounds, Monomial Invariance, and Coordinate Kernels

Establishes the Singleton and Griesmer lower bounds for free linear separation, proves that
monomially equivalent linear functions share the same optimal systematic linear redundancy, and
shows that the systematicity gap vanishes whenever `ker f` is spanned by distinguished basis
vectors.

## Main declarations

* `Papers.arxiv_2608_29389.redundancy_ge_sub_one_and_griesmerBound_le`: Singleton and Griesmer
  bounds for free linear separation.
* `Papers.arxiv_2608_29389.IsMonomialEquivFun` and
  `optSysLinRedundancy_eq_of_isMonomialEquivFun`: invariance of systematic linear redundancy under
  monomial equivalence.
* `Papers.arxiv_2608_29389.optSysLinRedundancy_eq_of_ker_eq_span_basis`: zero systematicity
  gap when `ker f` is spanned by distinguished basis vectors.

## Source correspondence

* `cor:free-bounds` (`systematicity.tex:936-950`): `redundancy_ge_sub_one_and_griesmerBound_le`
* `thm:monomial-invariance` (`systematicity.tex:971-1023`):
  `optSysLinRedundancy_eq_of_isMonomialEquivFun`
* `thm:coordinate-kernel-exact` (`systematicity.tex:1035-1085`):
  `optSysLinRedundancy_eq_of_ker_eq_span_basis`
-/

namespace Papers.arxiv_2608_29389

open scoped Matrix

@[expose] public section

section FreeBoundsAndMonomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- Corollary `cor:free-bounds`: if an injective linear encoding of redundancy `r` achieves
separation `≥ d` with respect to a surjective linear function `f : V →ₗ[F] (Fin l → F)`
(`1 ≤ l`, `1 ≤ d`), then `r ≥ d - 1` (Singleton bound) and
`r + l ≥ griesmerBound (Fintype.card F) l d` (Griesmer bound). -/
theorem redundancy_ge_sub_one_and_griesmerBound_le {k l r : ℕ}
    (hk : Module.finrank F V = k) {f : V →ₗ[F] (Fin l → F)} (hf : Function.Surjective f)
    (hl : 1 ≤ l) {d : ℕ} (hd : 1 ≤ d) {Enc : V →ₗ[F] (Fin (k + r) → F)}
    (hEnc : IsEncoding Enc) (hsep : (d : ℕ∞) ≤ funcSepDist Enc f) :
    d - 1 ≤ r ∧ TauCeti.griesmerBound (Fintype.card F) l d ≤ r + l := by
  have hparams : TauCeti.HasLinearCodeParams F (r + l) l d :=
    (exists_linearEncoding_sep_iff_hasLinearCodeParams hk hf hd r).mp ⟨Enc, hEnc, hsep⟩
  rcases TauCeti.hasLinearCodeParams_iff.mp hparams with ⟨C, hdim, hdist⟩
  have hC : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  obtain ⟨c₀, hc₀C, hc₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hd_min : d ≤ (C : Set (Fin (r + l) → F)).hammingMinDist := by
    rw [Set.hammingMinDist_def]
    refine le_csInf
      ⟨hammingNorm c₀, c₀, hc₀C, 0, C.zero_mem, hc₀0, by simp [hammingDist_zero_right]⟩ ?_
    rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    rw [hammingDist_comm, hammingDist_eq_hammingNorm, ← sub_eq_neg_add]
    exact hdist (x - y) (C.sub_mem hx hy) (sub_ne_zero.mpr hxy)
  have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hC
  rw [hdim, Fintype.card_fin] at hsing
  have hgries := TauCeti.griesmerBound_le_card hC
  rw [hdim, Fintype.card_fin] at hgries
  have hgries_mono := TauCeti.griesmerBound_mono_right hd_min (Fintype.card F) l
  exact ⟨by omega, le_trans hgries_mono hgries⟩

end FreeBoundsAndMonomial

section MonomialAndCoordinate

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Two linear functions `f, g : V →ₗ[F] (Fin l → F)` are monomially equivalent relative to
basis `E` if `g = f ∘ M` for a linear automorphism `M : V ≃ₗ[F] V` whose matrix relative to `E`
is monomial. -/
def IsMonomialEquivFun {k l : ℕ} (E : Module.Basis (Fin k) F V)
    (f g : V →ₗ[F] (Fin l → F)) : Prop :=
  ∃ (u : Fin k → Fˣ) (σ : Equiv.Perm (Fin k)),
    ∀ v : V, g v = f (E.equivFun.symm (TauCeti.monomialEquiv u σ (E.equivFun v)))

/-- Unfolding lemma for `IsMonomialEquivFun`. -/
theorem isMonomialEquivFun_def {k l : ℕ} (E : Module.Basis (Fin k) F V)
    (f g : V →ₗ[F] (Fin l → F)) :
    IsMonomialEquivFun E f g =
      ∃ (u : Fin k → Fˣ) (σ : Equiv.Perm (Fin k)),
        ∀ v : V, g v = f (E.equivFun.symm (TauCeti.monomialEquiv u σ (E.equivFun v))) := rfl

private lemma isMonomialEquivFun_symm {k l : ℕ} {E : Module.Basis (Fin k) F V}
    {f g : V →ₗ[F] (Fin l → F)} (hfg : IsMonomialEquivFun E f g) :
    IsMonomialEquivFun E g f := by
  rcases hfg with ⟨u, σ, h⟩
  refine ⟨fun i ↦ (u (σ.symm i))⁻¹, σ.symm, fun v ↦ ?_⟩
  rw [h]
  congr 1
  apply E.equivFun.injective
  rw [E.equivFun.apply_symm_apply]
  ext j
  simp [TauCeti.monomialEquiv_apply, Module.Basis.equivFun_apply,
    Module.Basis.equivFun_symm_apply, Finsupp.single_apply]

private lemma optSysLinRedundancy_le_of_isMonomialEquivFun [DecidableEq F] {k l : ℕ}
    {E : Module.Basis (Fin k) F V} {f g : V →ₗ[F] (Fin l → F)}
    (hfg : IsMonomialEquivFun E f g) (d : ℕ) :
    optSysLinRedundancy E g d ≤ optSysLinRedundancy E f d := by
  obtain ⟨r₀, Enc₀, hEnc₀, hSys₀, hsep₀⟩ := exists_sysLinearEncoding_sep E f d
  have hne : { r : ℕ | ∃ Enc : V →ₗ[F] (Fin (k + r) → F),
      IsEncoding Enc ∧ IsSystematic E Enc ∧ (d : ℕ∞) ≤ funcSepDist Enc f }.Nonempty :=
    ⟨r₀, Enc₀, hEnc₀, hSys₀, hsep₀⟩
  refine le_csInf hne ?_
  rintro r ⟨Enc, _, hSys, hsep⟩
  rcases hSys with ⟨p, hp⟩
  rcases hfg with ⟨u, σ, hgf⟩
  let M : V →ₗ[F] V :=
    E.equivFun.symm.toLinearMap.comp
      ((TauCeti.monomialEquiv u σ).toLinearMap.comp E.equivFun.toLinearMap)
  let p' : V →ₗ[F] (Fin r → F) :=
    { toFun := fun v ↦ p (M v)
      map_add' := fun x y ↦ by
        have hlin : ∀ z : V, Fin.append (E.equivFun (M z)) (p (M z)) = Enc (M z) :=
          fun z ↦ (hp (M z)).symm
        have heq : Fin.append (E.equivFun (M (x + y))) (p (M (x + y))) =
            Fin.append (E.equivFun (M x)) (p (M x)) +
            Fin.append (E.equivFun (M y)) (p (M y)) := by
          rw [hlin (x + y), map_add, map_add, hlin x, hlin y]
        ext j
        have hj := congr_fun heq (Fin.natAdd k j)
        simpa [Fin.append_right] using hj
      map_smul' := fun c x ↦ by
        have hlin : ∀ z : V, Fin.append (E.equivFun (M z)) (p (M z)) = Enc (M z) :=
          fun z ↦ (hp (M z)).symm
        have heq : Fin.append (E.equivFun (M (c • x))) (p (M (c • x))) =
            c • Fin.append (E.equivFun (M x)) (p (M x)) := by
          rw [hlin (c • x), map_smul, map_smul, hlin x]
        ext j
        have hj := congr_fun heq (Fin.natAdd k j)
        simpa [Fin.append_right] using hj }
  let Enc' : V →ₗ[F] (Fin (k + r) → F) :=
    { toFun := fun v ↦ Fin.append (E.equivFun v) (p' v)
      map_add' := fun x y ↦ by
        ext idx
        refine Fin.addCases ?_ ?_ idx
        · intro i; simp [Fin.append_left]
        · intro j; simp [Fin.append_right]
      map_smul' := fun c x ↦ by
        ext idx
        refine Fin.addCases ?_ ?_ idx
        · intro i; simp [Fin.append_left]
        · intro j; simp [Fin.append_right] }
  have hSys' : IsSystematic E Enc' := ⟨fun v ↦ p' v, fun _ ↦ rfl⟩
  refine optSysLinRedundancy_le_of_exists hSys'.isEncoding hSys' ?_
  rw [le_funcSepDist_iff] at hsep ⊢
  intro x y hxy
  have hMxy : f (M x) ≠ f (M y) := by
    have hgx : g x = f (M x) := hgf x
    have hgy : g y = f (M y) := hgf y
    rwa [← hgx, ← hgy]
  have hdist_M := hsep (M x) (M y) hMxy
  rw [hp (M x), hp (M y), hammingDist_append] at hdist_M
  have hnorm_eq : hammingDist (E.equivFun x) (E.equivFun y) =
      hammingDist (E.equivFun (M x)) (E.equivFun (M y)) := by
    have hMx : E.equivFun (M x) = TauCeti.monomialEquiv u σ (E.equivFun x) := by
      ext j
      simp [M, Module.Basis.equivFun_apply, Finsupp.single_apply]
    have hMy : E.equivFun (M y) = TauCeti.monomialEquiv u σ (E.equivFun y) := by
      ext j
      simp [M, Module.Basis.equivFun_apply, Finsupp.single_apply]
    rw [hMx, hMy, TauCeti.hammingDist_monomialEquiv]
  change d ≤ hammingDist (Fin.append (E.equivFun x) (p' x))
    (Fin.append (E.equivFun y) (p' y))
  rw [hammingDist_append, hnorm_eq]
  exact hdist_M

/-- Theorem `thm:monomial-invariance`: monomially equivalent linear functions have the same
optimal systematic linear redundancy at every separation `d`. -/
theorem optSysLinRedundancy_eq_of_isMonomialEquivFun [DecidableEq F] {k l : ℕ}
    {E : Module.Basis (Fin k) F V} {f g : V →ₗ[F] (Fin l → F)}
    (hfg : IsMonomialEquivFun E f g) (d : ℕ) :
    optSysLinRedundancy E f d = optSysLinRedundancy E g d :=
  le_antisymm
    (optSysLinRedundancy_le_of_isMonomialEquivFun (isMonomialEquivFun_symm hfg) d)
    (optSysLinRedundancy_le_of_isMonomialEquivFun hfg d)

/-- Theorem `thm:coordinate-kernel-exact`: if `f : V →ₗ[F] (Fin l → F)` is surjective and
`ker f` is spanned by `k - l` vectors of the distinguished basis `E`, then
`r_{f,E}^{sys,lin}(d) = r_f^{free,lin}(d) = N_q^{lin}(l, d) - l` for every `1 ≤ d`. -/
theorem optSysLinRedundancy_eq_of_ker_eq_span_basis [DecidableEq F] {k l : ℕ}
    (hk : Module.finrank F V = k) (E : Module.Basis (Fin k) F V)
    {f : V →ₗ[F] (Fin l → F)} (hf : Function.Surjective f) {d : ℕ} (hd : 1 ≤ d)
    (I : Finset (Fin k))
    (hker : LinearMap.ker f = Submodule.span F (E '' (I : Set (Fin k)))) :
    optSysLinRedundancy E f d = optFreeLinRedundancy (k := k) f d ∧
      optFreeLinRedundancy (k := k) f d = TauCeti.minLinearCodeLength F l d - l := by
  classical
  have hfinV : Module.Finite F V := Module.Finite.of_basis E
  have hfree := optFreeLinRedundancy_eq hk hf hd
  refine ⟨?_, hfree⟩
  apply le_antisymm _ (optFreeLinRedundancy_le_optSysLinRedundancy E f d)
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_fin, hk] at hrk
  have hlk : l ≤ k := by omega
  have hI_card : I.card = k - l := by
    have hli_I : LinearIndependent F (fun i : I ↦ E i.1) :=
      E.linearIndependent.comp Subtype.val Subtype.val_injective
    have hspan_I : Submodule.span F (Set.range fun i : I ↦ E i.1) = LinearMap.ker f := by
      rw [hker]
      congr 1
      ext x
      simp
    have hdim_I : Module.finrank F (LinearMap.ker f) = I.card := by
      rw [← hspan_I, finrank_span_eq_card hli_I, Fintype.card_coe]
    omega
  let S_low : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ i.1 < l)
  let S_high : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ l ≤ i.1)
  have hSlow_card : S_low.card = l := by
    have hbij : S_low = Finset.univ.image (fun j : Fin l ↦ (⟨j.1, by omega⟩ : Fin k)) := by
      ext i
      simp only [S_low, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.2
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ h
      have hval := congrArg (Fin.val : Fin k → ℕ) h
      exact Fin.ext hval
  have hShigh_card : S_high.card = k - l := by
    have hcompl : S_high = S_lowᶜ := by
      ext i
      simp [S_high, S_low]
    rw [hcompl, Finset.card_compl, Fintype.card_fin, hSlow_card]
  let Ic : Finset (Fin k) := Iᶜ
  have hIc_card : Ic.card = l := by
    rw [Finset.card_compl, Fintype.card_fin, hI_card]
    omega
  let eLow : S_low ≃ Ic :=
    (S_low.equivFin.trans (finCongr hSlow_card)).trans (Ic.equivFin.trans (finCongr hIc_card)).symm
  let eHigh : S_high ≃ I :=
    (S_high.equivFin.trans (finCongr hShigh_card)).trans (I.equivFin.trans (finCongr hI_card)).symm
  let σ : Equiv.Perm (Fin k) :=
    { toFun := fun i ↦ if hi : i ∈ S_low then (eLow ⟨i, hi⟩).1 else
        (eHigh ⟨i, by simp only [S_low, S_high, Finset.mem_filter, Finset.mem_univ, true_and,
          not_lt] at hi ⊢; exact hi⟩).1
      invFun := fun j ↦ if hj : j ∈ Ic then (eLow.symm ⟨j, hj⟩).1 else
        (eHigh.symm ⟨j, Finset.notMem_compl.mp hj⟩).1
      left_inv := fun i ↦ by
        by_cases hi : i ∈ S_low
        · have hj : (eLow ⟨i, hi⟩).1 ∈ Ic := (eLow ⟨i, hi⟩).2
          simp [hi, hj]
        · have hi' : i ∈ S_high := by
            simp only [S_low, S_high, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi ⊢
            exact hi
          have hj : (eHigh ⟨i, hi'⟩).1 ∉ Ic := Finset.notMem_compl.mpr (eHigh ⟨i, hi'⟩).2
          simp [hi, hj]
      right_inv := fun j ↦ by
        by_cases hj : j ∈ Ic
        · have hi : (eLow.symm ⟨j, hj⟩).1 ∈ S_low := (eLow.symm ⟨j, hj⟩).2
          simp [hj, hi]
        · have hjI : j ∈ I := Finset.notMem_compl.mp hj
          have hi : (eHigh.symm ⟨j, hjI⟩).1 ∉ S_low := by
            have hmem := (eHigh.symm ⟨j, hjI⟩).2
            simp only [S_low, S_high, Finset.mem_filter, Finset.mem_univ, true_and,
              not_lt] at hmem ⊢
            exact hmem
          simp [hj, hi] }
  let M : V →ₗ[F] V :=
    E.equivFun.symm.toLinearMap.comp
      ((TauCeti.monomialEquiv 1 σ).toLinearMap.comp E.equivFun.toLinearMap)
  let g : V →ₗ[F] (Fin l → F) := f.comp M
  have hfg : IsMonomialEquivFun E f g := ⟨1, σ, fun _ ↦ rfl⟩
  rw [optSysLinRedundancy_eq_of_isMonomialEquivFun hfg d, hfree]
  let r : ℕ := TauCeti.minLinearCodeLength F l d - l
  have hparams : TauCeti.HasLinearCodeParams F (r + l) l d := by
    have hmem : TauCeti.HasLinearCodeParams F (TauCeti.minLinearCodeLength F l d) l d :=
      TauCeti.exists_of_minLinearCodeLength_eq rfl
    rcases TauCeti.hasLinearCodeParams_iff.mp hmem with ⟨C₀, hdim₀, hdist₀⟩
    have hl_le : l ≤ TauCeti.minLinearCodeLength F l d := by
      calc
        l = Module.finrank F C₀ := hdim₀.symm
        _ ≤ Module.finrank F (Fin (TauCeti.minLinearCodeLength F l d) → F) := Submodule.finrank_le _
        _ = TauCeti.minLinearCodeLength F l d := by rw [Module.finrank_pi, Fintype.card_fin]
    have heq : r + l = TauCeti.minLinearCodeLength F l d := Nat.sub_add_cancel hl_le
    rw [heq, TauCeti.hasLinearCodeParams_iff]
    exact ⟨C₀, hdim₀, hdist₀⟩
  rcases TauCeti.hasLinearCodeParams_iff.mp hparams with ⟨C, hdimC, hdistC⟩
  obtain ⟨s, _, hIs⟩ := TauCeti.exists_isInformationSet C
  have hs_ncard : s.ncard = l := by
    rw [hIs.ncard_eq_finrank, hdimC]
  have hs_card : (s.toFinset).card = l := by
    rwa [Set.ncard_eq_toFinset_card'] at hs_ncard
  have hsc_card : (s.toFinsetᶜ).card = r := by
    rw [Finset.card_compl, Fintype.card_fin, hs_card]
    omega
  let es : s ≃ Fin l :=
    ((Equiv.subtypeEquivRight (fun _ ↦ Set.mem_toFinset.symm)).trans
      s.toFinset.equivFin).trans (finCongr hs_card)
  let esc : ↥(sᶜ) ≃ Fin r :=
    ((Equiv.subtypeEquivRight (fun _ ↦ by simp)).trans
      (s.toFinsetᶜ).equivFin).trans (finCongr hsc_card)
  let Q : Matrix (Fin l) (Fin r) F :=
    (hIs.generatorMatrix.submatrix id (Subtype.val : ↥(sᶜ) → Fin (r + l))).submatrix
      es.symm esc.symm
  let P : Matrix (Fin k) (Fin r) F :=
    Matrix.of fun i j ↦ if hi : i.1 < l then Q ⟨i.1, hi⟩ j else 0
  let Enc : V →ₗ[F] (Fin (k + r) → F) :=
    { toFun := fun v ↦ Fin.append (E.equivFun v) (E.equivFun v ᵥ* P)
      map_add' := fun u v ↦ by
        rw [map_add, Matrix.add_vecMul]
        ext idx
        refine Fin.addCases ?_ ?_ idx
        · intro i; simp [Fin.append_left]
        · intro j; simp [Fin.append_right]
      map_smul' := fun c v ↦ by
        rw [map_smul, RingHom.id_apply, Matrix.smul_vecMul]
        ext idx
        refine Fin.addCases ?_ ?_ idx
        · intro i; simp [Fin.append_left]
        · intro j; simp [Fin.append_right] }
  have hSys : IsSystematic E Enc := ⟨fun v ↦ E.equivFun v ᵥ* P, fun _ ↦ rfl⟩
  refine optSysLinRedundancy_le_of_exists hSys.isEncoding hSys ?_
  rw [le_funcSepDist_iff]
  intro u v huv
  have hw_ker : u - v ∉ LinearMap.ker g := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact huv
  have hM_ker : M (u - v) ∉ LinearMap.ker f := hw_ker
  rw [hker] at hM_ker
  have hex_low : ∃ i : Fin l, E.equivFun (u - v) ⟨i.1, by omega⟩ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hM_ker
    have hsum : M (u - v) = ∑ j : Fin k, E.equivFun (M (u - v)) j • E j := by
      simp only [Module.Basis.equivFun_apply]
      exact (E.sum_repr (M (u - v))).symm
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hjI : j ∈ I
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hjI, rfl⟩)
    · have hjIc : j ∈ Ic := Finset.mem_compl.mpr hjI
      have hpre : σ.symm j ∈ S_low := by
        simp [σ, hjIc]
      have hlt : (σ.symm j).1 < l := (Finset.mem_filter.mp hpre).2
      have hzero_coord : E.equivFun (M (u - v)) j = 0 := by
        have hhall := hall ⟨(σ.symm j).1, hlt⟩
        simp only [Module.Basis.equivFun_apply, map_sub, Pi.sub_apply] at hhall
        simp [M, Module.Basis.equivFun_apply, Finsupp.single_apply, hhall]
      rw [hzero_coord, zero_smul]
      exact Submodule.zero_mem _
  let z : Fin l → F := fun i ↦ E.equivFun (u - v) ⟨i.1, by omega⟩
  have hz_ne : z ≠ 0 := by
    rcases hex_low with ⟨i, hi⟩
    exact fun h ↦ hi (congr_fun h i)
  let c : Fin (r + l) → F := (hIs.equiv.symm (z ∘ es) : Fin (r + l) → F)
  have hc_mem : c ∈ C := (hIs.equiv.symm (z ∘ es)).2
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hsub0 : (hIs.equiv.symm (z ∘ es) : C) = 0 := Subtype.ext hc0
    have hz0 : z ∘ es = 0 := hIs.equiv.symm.injective (hsub0.trans (map_zero _).symm)
    apply hz_ne
    ext i
    simpa using congr_fun hz0 (es.symm i)
  have hc_dist : d ≤ hammingNorm c := hdistC c hc_mem hc_ne
  have hc_split : hammingNorm c = hammingNorm z + hammingNorm (z ᵥ* Q) := by
    simp only [hammingNorm]
    have huniv : (Finset.univ : Finset (Fin (r + l))) = s.toFinset ∪ s.toFinsetᶜ :=
      (Finset.union_compl s.toFinset).symm
    have hdisj : Disjoint (s.toFinset.filter (fun idx ↦ c idx ≠ 0))
        ((s.toFinsetᶜ).filter (fun idx ↦ c idx ≠ 0)) := by
      rw [Finset.disjoint_left]
      intro idx h1 h2
      exact Finset.notMem_compl.mpr (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
    have hcard1 : (s.toFinset.filter (fun idx ↦ c idx ≠ 0)).card =
        (Finset.univ.filter (fun i : Fin l ↦ z i ≠ 0)).card := by
      refine Finset.card_bij
        (fun idx h ↦ es ⟨idx, Set.mem_toFinset.mp (Finset.mem_filter.mp h).1⟩) ?_ ?_ ?_
      · intro idx h
        rcases Finset.mem_filter.mp h with ⟨hmem, hne⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hval : c idx = z (es ⟨idx, Set.mem_toFinset.mp hmem⟩) := by
          simpa [c] using hIs.equiv_symm_apply (z ∘ es) ⟨idx, Set.mem_toFinset.mp hmem⟩
        rwa [hval] at hne
      · intro a₁ _ a₂ _ h
        exact congrArg Subtype.val (es.injective h)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨(es.symm i).1, ?_, by simp⟩
        simp only [Finset.mem_filter, Set.mem_toFinset, (es.symm i).2, true_and]
        have hval : c (es.symm i).1 = z i := by
          simp [c]
        rwa [hval]
    have hcard2 : ((s.toFinsetᶜ).filter (fun idx ↦ c idx ≠ 0)).card =
        (Finset.univ.filter (fun j : Fin r ↦ (z ᵥ* Q) j ≠ 0)).card := by
      refine Finset.card_bij
        (fun idx h ↦ esc ⟨idx, by simpa using (Finset.mem_filter.mp h).1⟩) ?_ ?_ ?_
      · intro idx h
        rcases Finset.mem_filter.mp h with ⟨hmem, hne⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hval : c idx = (z ᵥ* Q) (esc ⟨idx, by simpa using hmem⟩) := by
          have hvec := congr_fun (hIs.vecMul_generatorMatrix (z ∘ es)) idx
          simp only [c, ← hvec, Q, Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
          rw [← es.sum_comp]
          refine Finset.sum_congr rfl fun r' _ ↦ ?_
          simp
        rwa [hval] at hne
      · intro a₁ _ a₂ _ h
        exact congrArg Subtype.val (esc.injective h)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨(esc.symm j).1, ?_, by simp⟩
        have hnot : (esc.symm j).1 ∈ s.toFinsetᶜ :=
          Finset.mem_compl.mpr (fun hmem ↦ (esc.symm j).2 (Set.mem_toFinset.mp hmem))
        simp only [Finset.mem_filter, hnot, true_and]
        have hval : c (esc.symm j).1 = (z ᵥ* Q) j := by
          have hvec := congr_fun (hIs.vecMul_generatorMatrix (z ∘ es)) (esc.symm j).1
          simp only [c, ← hvec, Q, Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
          rw [← es.sum_comp]
          refine Finset.sum_congr rfl fun r' _ ↦ ?_
          simp
        rwa [hval]
    rw [huniv, Finset.filter_union, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]
  have hP_eq : E.equivFun (u - v) ᵥ* P = z ᵥ* Q := by
    ext j
    simp only [P, z, Matrix.vecMul, dotProduct, Matrix.of_apply]
    have hsplit : (Finset.univ : Finset (Fin k)) =
        (Finset.univ.filter (fun i : Fin k ↦ i.1 < l)) ∪
        (Finset.univ.filter (fun i : Fin k ↦ l ≤ i.1)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
      exact ⟨fun _ ↦ lt_or_ge i.1 l, fun _ ↦ trivial⟩
    rw [hsplit, Finset.sum_union]
    · have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ l ≤ i.1),
          E.equivFun (u - v) i * (if hi : i.1 < l then Q ⟨i.1, hi⟩ j else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hnot : ¬ (i.1 < l) := not_lt.mpr (Finset.mem_filter.mp hi).2
        simp [hnot]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin l)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h
        exact Fin.ext (congrArg (Fin.val : Fin l → ℕ) h)
      · intro r' _
        exact ⟨⟨r'.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r'.2⟩, Fin.ext rfl⟩
      · intro i hi
        have hlt : i.1 < l := (Finset.mem_filter.mp hi).2
        simp [hlt]
    · rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      omega
  have hz_le_E : hammingNorm z ≤ hammingNorm (E.equivFun (u - v)) := by
    simp only [hammingNorm]
    refine Finset.card_le_card_of_injOn (fun i : Fin l ↦ (⟨i.1, by omega⟩ : Fin k)) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
  have hEnc_dist : hammingDist (Enc u) (Enc v) =
      hammingNorm (E.equivFun (u - v)) + hammingNorm (z ᵥ* Q) := by
    rw [hammingDist_comm, hammingDist_eq_hammingNorm, ← sub_eq_neg_add, ← map_sub]
    change hammingNorm (Fin.append (E.equivFun (u - v)) (E.equivFun (u - v) ᵥ* P)) =
      hammingNorm (E.equivFun (u - v)) + hammingNorm (z ᵥ* Q)
    rw [hammingNorm_append, hP_eq]
  omega

end MonomialAndCoordinate

end

end Papers.arxiv_2608_29389
