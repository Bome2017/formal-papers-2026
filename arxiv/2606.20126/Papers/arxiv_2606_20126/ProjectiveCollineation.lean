module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Semrl, "Order embeddings of real
   matrix domains", arXiv:2606.20126, https://arxiv.org/abs/2606.20126. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20126.ProjectiveCollineationAux

import Mathlib.Algebra.Order.Archimedean.Real.Hom

/-!
# Fundamental Theorem of Projective Geometry for Injective Ortho-Collineations

Upgrades the additive lift `faureRealMap` to a real linear isomorphism on `Fin n → ℝ` (`3 ≤ n`),
proving that every injective orthogonality- and `joinLine`-preserving self-map of
`ℙ ℝ (Fin n → ℝ)` is induced by `Projectivization.mapEquiv e` for a linear equivalence `e`.
All results are proved under standard Lean axioms.

## Main declarations

* `exists_linearEquiv_of_injective_ortho_joinLine`: fundamental theorem of projective geometry over
  `ℝ` (`3 ≤ n`) for injective ortho-collineations.

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`):
* Section 2, Proposition `\ref{nice}` (lines 598–615), citing C.-A. Faure (`\cite{Fa}`):
  linearity of an injective ortho-collineation on `ℙ ℝ (Fin n → ℝ)` (`3 ≤ n`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open Projectivization
open scoped LinearAlgebra.Projectivization

section FundamentalTheoremOrthoCollineation

private lemma exists_smul_eq_faureRealMap_smul {n : ℕ} (hn : 3 ≤ n)
    {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)} (hT : IsOrthoCollineation T)
    {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) {e₁ : Fin n → ℝ} (he₁ : e₁ ∉ ℝ ∙ e₀)
    {v : Fin n → ℝ} (hv : v ≠ 0) (c : ℝ) :
    ∃ r : ℝ, faureRealMap hT he₀ e₁ (c • v) = r • faureRealMap hT he₀ e₁ v := by
  by_cases hc : c = 0
  · subst hc; exact ⟨0, by rw [zero_smul, zero_smul, faureRealMap_zero hn hT he₀ he₁]⟩
  · have hcv : c • v ≠ 0 := smul_ne_zero hc hv
    have hf1 := faureRealMap_ne_zero_and_mk hn hT he₀ he₁ hv
    have hf2 := faureRealMap_ne_zero_and_mk hn hT he₀ he₁ hcv
    have hmk_eq : Projectivization.mk ℝ (faureRealMap hT he₀ e₁ (c • v)) hf2.1 =
        Projectivization.mk ℝ (faureRealMap hT he₀ e₁ v) hf1.1 := by
      rw [hf2.2 hf2.1, hf1.2 hf1.1,
        show Projectivization.mk ℝ (c • v) hcv = Projectivization.mk ℝ v hv from
          (mk_eq_mk_iff_mem_span hcv hv).mpr (Submodule.smul_mem _ c
            (Submodule.mem_span_singleton_self v))]
    exact (Submodule.mem_span_singleton.mp ((mk_eq_mk_iff_mem_span hf2.1 hf1.1).mp hmk_eq)).imp
      fun _ hr ↦ hr.symm

private lemma faureRealMap_smul_scalar_indep {n : ℕ} (hn : 3 ≤ n)
    {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)} (hT : IsOrthoCollineation T)
    {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) {e₁ : Fin n → ℝ} (he₁ : e₁ ∉ ℝ ∙ e₀) (c : ℝ) :
    let r₀ := Classical.choose (exists_smul_eq_faureRealMap_smul hn hT he₀ he₁ he₀ c)
    ∀ v : Fin n → ℝ, faureRealMap hT he₀ e₁ (c • v) = r₀ • faureRealMap hT he₀ e₁ v := by
  intro r₀; let f := faureRealMap hT he₀ e₁
  have hr₀ := Classical.choose_spec (exists_smul_eq_faureRealMap_smul hn hT he₀ he₁ he₀ c)
  have hindep_eq : ∀ {u v : Fin n → ℝ} (hu : u ≠ 0) (hv : v ≠ 0),
      Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ v hv →
      ∀ (ru rv : ℝ), f (c • u) = ru • f u → f (c • v) = rv • f v → ru = rv := by
    intro u v hu hv huv ru rv hru hrv
    have huv0 : u + v ≠ 0 := fun h ↦ huv ((mk_eq_mk_iff_mem_span hu hv).mpr <| by
      rw [show u = (-1 : ℝ) • v by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left h]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
    obtain ⟨ruv, hruv⟩ := exists_smul_eq_faureRealMap_smul hn hT he₀ he₁ huv0 c
    have hfu := faureRealMap_ne_zero_and_mk hn hT he₀ he₁ hu
    have hfv := faureRealMap_ne_zero_and_mk hn hT he₀ he₁ hv
    have hnotMem : f v ∉ ℝ ∙ f u := fun hm ↦ huv <| hT.inj <| by
      rw [← hfu.2 hfu.1, ← hfv.2 hfv.1, mk_eq_mk_iff_mem_span hfu.1 hfv.1]
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hm
      have hk0 : k ≠ 0 := by rintro rfl; rw [zero_smul] at hk; exact hfv.1 hk.symm
      exact Submodule.mem_span_singleton.mpr ⟨k⁻¹, by
        change k⁻¹ • f v = f u; rw [← hk, inv_smul_smul₀ hk0]⟩
    have hsum : ruv • (f u + f v) = ru • f u + rv • f v := by
      rw [← faureRealMap_add hn hT he₀ he₁ u v, ← hruv, smul_add,
        faureRealMap_add hn hT he₀ he₁ (c • u) (c • v)]
      exact congrArg₂ (· + ·) hru hrv
    have hcomb : (ruv - ru) • f u + (ruv - rv) • f v = 0 := by
      calc (ruv - ru) • f u + (ruv - rv) • f v
        _ = ruv • (f u + f v) - (ru • f u + rv • f v) := by simp only [sub_smul, smul_add]; abel
        _ = 0 := sub_eq_zero.mpr hsum
    have hrv_eq : ruv - rv = 0 := by
      by_contra hne
      exact hnotMem (Submodule.mem_span_singleton.mpr ⟨-(ruv - rv)⁻¹ * (ruv - ru), by
        have h1 : (ruv - rv) • f v = -((ruv - ru) • f u) := eq_neg_of_add_eq_zero_right hcomb
        calc (-(ruv - rv)⁻¹ * (ruv - ru)) • f u
          _ = (ruv - rv)⁻¹ • (-((ruv - ru) • f u)) := by simp [smul_neg, neg_smul, smul_smul]
          _ = f v := by rw [← h1, inv_smul_smul₀ hne]⟩)
    have hru_eq : ruv - ru = 0 := by
      rw [hrv_eq, zero_smul, add_zero, smul_eq_zero] at hcomb; exact hcomb.resolve_right hfu.1
    exact (sub_eq_zero.mp hru_eq).symm.trans (sub_eq_zero.mp hrv_eq)
  intro v; by_cases hv : v = 0
  · subst hv; rw [smul_zero, faureRealMap_zero hn hT he₀ he₁, smul_zero]
  · obtain ⟨r, hr⟩ := exists_smul_eq_faureRealMap_smul hn hT he₀ he₁ hv c
    by_cases hv_mem : v ∈ ℝ ∙ e₀
    · have he10 : e₁ ≠ 0 := fun h ↦ he₁ (h ▸ Submodule.zero_mem _)
      obtain ⟨r₁, hr₁⟩ := exists_smul_eq_faureRealMap_smul hn hT he₀ he₁ he10 c
      have hne01 : Projectivization.mk ℝ e₀ he₀ ≠ Projectivization.mk ℝ e₁ he10 := fun h ↦
        he₁ ((mk_eq_mk_iff_mem_span he10 he₀).mp h.symm)
      have hne1v : Projectivization.mk ℝ e₁ he10 ≠ Projectivization.mk ℝ v hv := fun h ↦ he₁ <| by
        obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp ((mk_eq_mk_iff_mem_span he10 hv).mp h)
        exact Submodule.smul_mem _ k hv_mem
      rw [hr, (hindep_eq he10 hv hne1v r₁ r hr₁ hr).symm.trans
        (hindep_eq he₀ he10 hne01 r₀ r₁ hr₀ hr₁).symm]
    · have hne0v : Projectivization.mk ℝ e₀ he₀ ≠ Projectivization.mk ℝ v hv := fun h ↦
        hv_mem ((mk_eq_mk_iff_mem_span hv he₀).mp h.symm)
      rw [hr, (hindep_eq he₀ hv hne0v r₀ r hr₀ hr).symm]

private noncomputable def faureRealRingHom {n : ℕ} (hn : 3 ≤ n)
    {T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)} (hT : IsOrthoCollineation T)
    {e₀ : Fin n → ℝ} (he₀ : e₀ ≠ 0) {e₁ : Fin n → ℝ} (he₁ : e₁ ∉ ℝ ∙ e₀) : ℝ →+* ℝ where
  toFun c := Classical.choose (exists_smul_eq_faureRealMap_smul hn hT he₀ he₁ he₀ c)
  map_one' := by
    have hsm := faureRealMap_smul_scalar_indep hn hT he₀ he₁ 1 e₀
    conv at hsm => lhs; rw [one_smul, faureRealMap_e₀ hn hT he₀ he₁]
    conv at hsm => rhs; arg 2; rw [faureRealMap_e₀ hn hT he₀ he₁]
    exact smul_left_injective ℝ (rep_ne_zero _) (hsm.symm.trans (one_smul ℝ _).symm)
  map_mul' a b := by
    let σ := fun c ↦ Classical.choose (exists_smul_eq_faureRealMap_smul hn hT he₀ he₁ he₀ c)
    have h1 := faureRealMap_smul_scalar_indep hn hT he₀ he₁ (a * b) e₀
    have h2 := faureRealMap_smul_scalar_indep hn hT he₀ he₁ a (b • e₀)
    have h3 := faureRealMap_smul_scalar_indep hn hT he₀ he₁ b e₀
    have heq : σ (a * b) • (T (Projectivization.mk ℝ e₀ he₀)).rep =
        (σ a * σ b) • (T (Projectivization.mk ℝ e₀ he₀)).rep := by
      rw [← faureRealMap_e₀ hn hT he₀ he₁, ← h1, mul_smul, h2, h3, smul_smul]
    exact smul_left_injective ℝ (rep_ne_zero _) heq
  map_zero' := by
    have hsm := faureRealMap_smul_scalar_indep hn hT he₀ he₁ 0 e₀
    conv at hsm => lhs; rw [zero_smul, faureRealMap_zero hn hT he₀ he₁]
    conv at hsm => rhs; arg 2; rw [faureRealMap_e₀ hn hT he₀ he₁]
    exact smul_left_injective ℝ (rep_ne_zero _) (hsm.symm.trans (zero_smul ℝ _).symm)
  map_add' a b := by
    let σ := fun c ↦ Classical.choose (exists_smul_eq_faureRealMap_smul hn hT he₀ he₁ he₀ c)
    have h1 := faureRealMap_smul_scalar_indep hn hT he₀ he₁ (a + b) e₀
    have h2 := faureRealMap_smul_scalar_indep hn hT he₀ he₁ a e₀
    have h3 := faureRealMap_smul_scalar_indep hn hT he₀ he₁ b e₀
    have heq : σ (a + b) • (T (Projectivization.mk ℝ e₀ he₀)).rep =
        (σ a + σ b) • (T (Projectivization.mk ℝ e₀ he₀)).rep := by
      rw [← faureRealMap_e₀ hn hT he₀ he₁, ← h1, add_smul, faureRealMap_add hn hT he₀ he₁,
        h2, h3, add_smul]
    exact smul_left_injective ℝ (rep_ne_zero _) heq

/-- **Fundamental Theorem of Projective Geometry over `ℝ` (`3 ≤ n`)**: every injective self-map
`T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)` preserving orthogonality and `joinLine` is induced by a
`ℝ`-linear isomorphism `e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)`. -/
theorem exists_linearEquiv_of_injective_ortho_joinLine {n : ℕ} (hn : 3 ≤ n)
    (T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ)) (hT_inj : Function.Injective T)
    (hT_ortho : ∀ p q, p.rep ⬝ᵥ q.rep = 0 → (T p).rep ⬝ᵥ (T q).rep = 0)
    (hT_line : ∀ p q r, r ∈ joinLine p q → T r ∈ joinLine (T p) (T q)) :
    ∃ e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ), T = Projectivization.mapEquiv e := by
  let hT : IsOrthoCollineation T := ⟨hT_inj, hT_ortho, hT_line⟩
  let e₀ : Fin n → ℝ := Pi.single ⟨0, by omega⟩ 1
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by have := congr_fun h0 ⟨0, by omega⟩; simp [e₀] at this
  obtain ⟨e₁, he₁⟩ := exists_notMem_span_two hn e₀ 0
  have he₁' : e₁ ∉ ℝ ∙ e₀ := fun h ↦ he₁ (Submodule.mem_sup_left h)
  let σ := faureRealRingHom hn hT he₀ he₁'; let fFun := faureRealMap hT he₀ e₁
  have hf_smul : ∀ (c : ℝ) (x : Fin n → ℝ), fFun (c • x) = c • fFun x := fun c x ↦ by
    have hsm := faureRealMap_smul_scalar_indep hn hT he₀ he₁' c x
    change fFun (c • x) = σ c • fFun x at hsm; rwa [Real.ringHom_apply] at hsm
  let fLin : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := ⟨⟨fFun, faureRealMap_add hn hT he₀ he₁'⟩, hf_smul⟩
  have hf_inj : Function.Injective fLin := fun x y hxy ↦ by
    have hsub : fLin (x - y) = 0 := by rw [map_sub fLin, hxy, sub_self]
    by_contra hne
    exact (faureRealMap_ne_zero_and_mk hn hT he₀ he₁' (sub_ne_zero.mpr hne)).1 hsub
  refine ⟨LinearEquiv.ofInjectiveEndo fLin hf_inj, funext fun p ↦ ?_⟩
  induction p using ind with | h v hv =>
  rw [mapEquiv_mk]; exact ((faureRealMap_ne_zero_and_mk hn hT he₀ he₁' hv).2 _).symm

end FundamentalTheoremOrthoCollineation

end Papers.arxiv_2606_20126
