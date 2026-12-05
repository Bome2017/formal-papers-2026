module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2609_40291.MuruaChainAndStar
public import Papers.arxiv_2609_40291.MuruaChainAndStarBase
public import Papers.arxiv_2609_40291.MuruaTreeCoefficients
public import Papers.arxiv_2609_40291.TreePosets

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_40291.LoopMuruaAndMagicIdentity
import Papers.arxiv_2609_40291.MuruaBootstrap
import Papers.arxiv_2609_40291.MuruaTreeCoefficientsBase
import Papers.arxiv_2609_40291.TreeContraction
import Papers.arxiv_2609_40291.TreeMuruaContractionBridge

/-!
# Star Bernoulli Murua Formula Bridge

This module closes the bridge between `treeMurua` and the Bernoulli `n`-star formula
`starMuruaBernoulli` from Appendix `app:Murua-chain` (line 4042) of `arXiv:2609.40291v1`,
proved under standard Lean axioms:

- **Incoming leaf count**: `starInCount`.
- **Linear-extension count**: `card_linearExtensionFinset_star` showing `φ(g) = k! * (n - k)!`.
- **Star Bernoulli formula (`line 4042`)**: `treeMurua_star_eq_starMuruaBernoulli` and
  `treeMurua_starGraph_eq_starMuruaBernoulli`.

## Main declarations

- `Papers.«arxiv-2609.40291».starInCount`,
  `Papers.«arxiv-2609.40291».starInCount_def`,
  `Papers.«arxiv-2609.40291».card_linearExtensionFinset_star`,
  `Papers.«arxiv-2609.40291».treeMurua_star_eq_starMuruaBernoulli`,
  `Papers.«arxiv-2609.40291».treeMurua_starGraph_eq_starMuruaBernoulli`.

## Source correspondence

- `arXiv:2609.40291v1`, Appendix `app:Murua-chain` (line 4042).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open scoped BigOperators

/-! ### Star Bernoulli Murua formula bridge (`App B`, `line 4042`) -/

/-- Number of incoming leaf arcs `s.succ → 0` in an oriented star on `Fin (n + 1)` centered
at `0`. -/
def starInCount {n : ℕ} (g : OrientedMultigraph (n + 1)) : ℕ :=
  (Finset.univ.filter fun s : Fin n ↦ 0 < g.dirMult s.succ 0).card

/-- Unfolding characterization of `starInCount`. -/
lemma starInCount_def {n : ℕ} (g : OrientedMultigraph (n + 1)) :
    starInCount g = (Finset.univ.filter fun s : Fin n ↦ 0 < g.dirMult s.succ 0).card := by
  rfl

private lemma starInCount_le {n : ℕ} (g : OrientedMultigraph (n + 1)) : starInCount g ≤ n := by
  rw [starInCount_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma contractVertexMap_v_star {n : ℕ} (u v : Fin (n + 1)) (huv : u < v) :
    contractVertexMap u v huv v = contractMergedVertex u v huv := by
  rw [contractVertexMap_def, dite_eq_left rfl]

private lemma contractVertexMap_succAbove_star {n : ℕ} (u v : Fin (n + 1)) (huv : u < v)
    (a : Fin n) : contractVertexMap u v huv (v.succAbove a) = a := by
  have hne : v.succAbove a ≠ v := Fin.succAbove_ne v a
  by_cases hlt : a.castSucc < v
  · have hsv : v.succAbove a = a.castSucc := Fin.succAbove_of_castSucc_lt v a hlt
    have hne' : a.castSucc ≠ v := hsv ▸ hne
    rw [hsv]
    have hval : (contractVertexMap u v huv a.castSucc : ℕ) = a.1 := by
      rw [contractVertexMap_def, dite_eq_right hne', dite_eq_left hlt]
      simp
    exact Fin.ext hval
  · have hsv : v.succAbove a = a.succ := Fin.succAbove_of_le_castSucc v a (not_lt.mp hlt)
    have hne' : a.succ ≠ v := hsv ▸ hne
    have hnotlt : ¬ a.succ < v := by
      have : v ≤ a.castSucc := not_lt.mp hlt
      rw [Fin.lt_def, Fin.le_def] at *; simp at *; omega
    rw [hsv]
    have hval : (contractVertexMap u v huv a.succ : ℕ) = a.1 := by
      rw [contractVertexMap_def, dite_eq_right hne', dite_eq_right hnotlt]
      simp
    exact Fin.ext hval

private lemma succAbove_contractMergedVertex_star {n : ℕ} (u v : Fin (n + 1)) (huv : u < v) :
    v.succAbove (contractMergedVertex u v huv) = u := by
  have hlt : (contractMergedVertex u v huv).castSucc < v := by
    rw [Fin.lt_def, contractMergedVertex_def]; exact huv
  rw [Fin.succAbove_of_castSucc_lt v _ hlt]
  ext; simp [contractMergedVertex_def]

private lemma contractVertexMap_eq_merged_iff_star {n : ℕ} (u v : Fin (n + 1)) (huv : u < v)
    (x : Fin (n + 1)) :
    contractVertexMap u v huv x = contractMergedVertex u v huv ↔ x = u ∨ x = v := by
  by_cases hxv : x = v
  · subst hxv; simp [contractVertexMap_v_star]
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxv
    rw [contractVertexMap_succAbove_star]
    constructor
    · intro ha; subst ha; exact Or.inl (succAbove_contractMergedVertex_star u v huv)
    · rintro (hu | hv)
      · exact Fin.succAbove_right_injective
          (hu.trans (succAbove_contractMergedVertex_star u v huv).symm)
      · exact absurd hv hxv

private lemma contractVertexMap_eq_of_ne_star {n : ℕ} (u v : Fin (n + 1)) (huv : u < v)
    (x : Fin (n + 1)) {a : Fin n} (ha : a ≠ contractMergedVertex u v huv) :
    contractVertexMap u v huv x = a ↔ x = v.succAbove a := by
  by_cases hxv : x = v
  · subst hxv
    rw [contractVertexMap_v_star]
    exact ⟨fun h ↦ absurd h.symm ha, fun h ↦ absurd h.symm (Fin.succAbove_ne x a)⟩
  · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hxv
    rw [contractVertexMap_succAbove_star]
    exact ⟨fun h ↦ congrArg v.succAbove h, fun h ↦ Fin.succAbove_right_injective h⟩

private lemma flipCount_starGraph_zero {n : ℕ} {g : OrientedMultigraph (n + 1)}
    (hg : g ∈ orientationsOf (starGraph n 0).underlying) :
    OrientedMultigraph.flipCount (starGraph n 0) g = starInCount g := by
  have hg' := (OrientedMultigraph.isOrientationOf_iff g _).mp ((mem_orientationsOf_iff).mp hg)
  rw [OrientedMultigraph.flipCount_def, starInCount_def, Fin.sum_univ_succ]
  have hrest : (∑ s : Fin n, ∑ j : Fin (n + 1),
        if 0 < (starGraph n 0).dirMult s.succ j then g.dirMult j s.succ else 0) = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    simp [starGraph_dirMult, Fin.succ_ne_zero s]
  rw [hrest, add_zero, Fin.sum_univ_succ]
  have h00 : (if 0 < (starGraph n 0).dirMult 0 0 then g.dirMult 0 0 else 0) = 0 := by
    simp [starGraph_dirMult]
  rw [h00, zero_add, Finset.card_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs0 : 0 < (starGraph n 0).dirMult 0 s.succ := by simp [starGraph_dirMult]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hs0 h]
  have hu := congr_fun₂ (congr_arg UndirectedMultigraph.mult hg'.1) 0 s.succ
  have hstar : (starGraph n 0).underlying.mult 0 s.succ = 1 := by
    simp [OrientedMultigraph.underlying_mult, starGraph_dirMult, Fin.succ_ne_zero s]
  rw [OrientedMultigraph.underlying_mult, hstar] at hu
  rcases hg'.2 0 s.succ with h0 | h0 <;> split_ifs <;> omega

/-- Exact linear-extension count `φ(g) = k! * (n - k)!` for any orientation `g` of the
`(n + 1)`-vertex star with `k = starInCount g` incoming leaves. -/
theorem card_linearExtensionFinset_star {n : ℕ} {g : OrientedMultigraph (n + 1)}
    (hg : g ∈ orientationsOf (starGraph n 0).underlying) :
    (linearExtensionFinset g).card = (starInCount g).factorial * (n - starInCount g).factorial := by
  classical
  have hg' := (OrientedMultigraph.isOrientationOf_iff g _).mp ((mem_orientationsOf_iff).mp hg)
  let I : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ 0 < g.dirMult s.succ 0
  have hk : I.card = starInCount g := rfl
  have hIc : (Iᶜ : Finset (Fin n)).card = n - I.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hleaf_in : ∀ s ∈ I, 0 < g.dirMult s.succ 0 := fun s hs ↦ (Finset.mem_filter.mp hs).2
  have hleaf_out : ∀ s ∈ Iᶜ, 0 < g.dirMult 0 s.succ := fun s hs ↦ by
    have hnot : g.dirMult s.succ 0 = 0 := by
      have hs' := Finset.mem_compl.mp hs
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hs'
      omega
    have hu := congr_fun₂ (congr_arg UndirectedMultigraph.mult hg'.1) 0 s.succ
    have hstar : (starGraph n 0).underlying.mult 0 s.succ = 1 := by
      simp [OrientedMultigraph.underlying_mult, starGraph_dirMult, Fin.succ_ne_zero s]
    rw [OrientedMultigraph.underlying_mult, hstar] at hu
    omega
  have h0_pos (ρ : Equiv.Perm (Fin (n + 1))) (hρ : ρ ∈ linearExtensionFinset g) :
      (ρ⁻¹ 0 : ℕ) = I.card := by
    have hle1 : I.card ≤ (ρ⁻¹ 0 : ℕ) := by
      have hinj : Function.Injective (fun s : ↥I ↦
          (⟨(ρ⁻¹ s.1.succ : ℕ), by
            have hlt := (isGraphLinearExtension_iff g ρ).mp ((mem_linearExtensionFinset g ρ).mp hρ)
              s.1.succ 0 ((OrientedMultigraph.hasArc_iff g _ _).mpr (hleaf_in s.1 s.2))
            exact hlt⟩ : Fin (ρ⁻¹ 0 : ℕ))) := fun s₁ s₂ h ↦ by
        have hv : (ρ⁻¹ s₁.1.succ : ℕ) = (ρ⁻¹ s₂.1.succ : ℕ) :=
          congr_arg (fun x : Fin (ρ⁻¹ 0 : ℕ) ↦ (x : ℕ)) h
        exact Subtype.ext (Fin.succ_injective n (ρ⁻¹.injective (Fin.ext hv)))
      have hc := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_coe, Fintype.card_fin] at hc
      exact hc
    have hle2 : (Iᶜ : Finset (Fin n)).card ≤ n - (ρ⁻¹ 0 : ℕ) := by
      have hinj : Function.Injective (fun s : ↥(Iᶜ) ↦
          (⟨(ρ⁻¹ s.1.succ : ℕ) - ((ρ⁻¹ 0 : ℕ) + 1), by
            have hlt := (isGraphLinearExtension_iff g ρ).mp ((mem_linearExtensionFinset g ρ).mp hρ)
              0 s.1.succ ((OrientedMultigraph.hasArc_iff g _ _).mpr (hleaf_out s.1 s.2))
            have hlt2 := (ρ⁻¹ s.1.succ).isLt
            rw [Fin.lt_def] at hlt
            omega⟩ : Fin (n - (ρ⁻¹ 0 : ℕ)))) := fun s₁ s₂ h ↦ by
        have hlt1 := (isGraphLinearExtension_iff g ρ).mp ((mem_linearExtensionFinset g ρ).mp hρ)
          0 s₁.1.succ ((OrientedMultigraph.hasArc_iff g _ _).mpr (hleaf_out s₁.1 s₁.2))
        have hlt2 := (isGraphLinearExtension_iff g ρ).mp ((mem_linearExtensionFinset g ρ).mp hρ)
          0 s₂.1.succ ((OrientedMultigraph.hasArc_iff g _ _).mpr (hleaf_out s₂.1 s₂.2))
        rw [Fin.lt_def] at hlt1 hlt2
        have hv := congr_arg (fun x : Fin (n - (ρ⁻¹ 0 : ℕ)) ↦ (x : ℕ)) h
        dsimp only at hv
        exact Subtype.ext (Fin.succ_injective n (ρ⁻¹.injective (Fin.ext (by omega))))
      have hc := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_coe, Fintype.card_fin] at hc
      exact hc
    have hlt0 := (ρ⁻¹ 0).isLt
    omega
  have hperm_inv_apply (ρ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1)) : ρ⁻¹ (ρ x) = x :=
    ρ.symm_apply_apply x
  have hperm_apply_inv (ρ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1)) : ρ (ρ⁻¹ x) = x :=
    ρ.apply_symm_apply x
  let toFun (r : {ρ : Equiv.Perm (Fin (n + 1)) // ρ ∈ linearExtensionFinset g}) :
      (Fin I.card ≃ ↥I) × (Fin (n - I.card) ≃ ↥(Iᶜ)) :=
    let ρ := r.1
    let hρ := r.2
    have h0 := h0_pos ρ hρ
    let f1 : Fin I.card → ↥I := fun i ↦
      have hi_lt : i.1 < n + 1 := by have := (ρ⁻¹ 0).isLt; omega
      have hne0 : ρ ⟨i.1, hi_lt⟩ ≠ 0 := fun h ↦ by
        have hinv : ρ⁻¹ (ρ ⟨i.1, hi_lt⟩) = ρ⁻¹ 0 := congrArg (fun x ↦ ρ⁻¹ x) h
        rw [hperm_inv_apply] at hinv
        have := congr_arg Fin.val hinv
        dsimp only at this
        omega
      let s : Fin n := (ρ ⟨i.1, hi_lt⟩).pred hne0
      have hsI : s ∈ I := by
        by_contra hnot
        have hlt := (isGraphLinearExtension_iff g ρ).mp ((mem_linearExtensionFinset g ρ).mp hρ)
          0 s.succ ((OrientedMultigraph.hasArc_iff g _ _).mpr
            (hleaf_out s (Finset.mem_compl.mpr hnot)))
        have hss : s.succ = ρ ⟨i.1, hi_lt⟩ := Fin.succ_pred _ _
        rw [hss, hperm_inv_apply, Fin.lt_def] at hlt
        dsimp only at hlt
        omega
      ⟨s, hsI⟩
    have hf1_bij : Function.Bijective f1 := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun i₁ i₂ heq ↦ ?_, by rw [Fintype.card_fin, Fintype.card_coe]⟩
      have hsucc_eq : ∀ i : Fin I.card,
          (f1 i).1.succ = ρ ⟨i.1, by have := (ρ⁻¹ 0).isLt; omega⟩ := fun i ↦ by
        dsimp only [f1]
        exact Fin.succ_pred _ _
      have hsucc : ρ ⟨i₁.1, by have := (ρ⁻¹ 0).isLt; omega⟩ =
          ρ ⟨i₂.1, by have := (ρ⁻¹ 0).isLt; omega⟩ :=
        (hsucc_eq i₁).symm.trans ((congr_arg Fin.succ (congr_arg Subtype.val heq)).trans
          (hsucc_eq i₂))
      have hv : (⟨i₁.1, by have := (ρ⁻¹ 0).isLt; omega⟩ : Fin (n + 1)).1 =
          (⟨i₂.1, by have := (ρ⁻¹ 0).isLt; omega⟩ : Fin (n + 1)).1 :=
        congr_arg (fun x : Fin (n + 1) ↦ (x : ℕ)) (ρ.injective hsucc)
      exact Fin.ext hv
    let f2 : Fin (n - I.card) → ↥(Iᶜ) := fun j ↦
      have hj_lt : I.card + 1 + j.1 < n + 1 := by omega
      have hne0 : ρ ⟨I.card + 1 + j.1, hj_lt⟩ ≠ 0 := fun h ↦ by
        have hinv : ρ⁻¹ (ρ ⟨I.card + 1 + j.1, hj_lt⟩) = ρ⁻¹ 0 := congrArg (fun x ↦ ρ⁻¹ x) h
        rw [hperm_inv_apply] at hinv
        have := congr_arg Fin.val hinv
        dsimp only at this
        omega
      let s : Fin n := (ρ ⟨I.card + 1 + j.1, hj_lt⟩).pred hne0
      have hsIc : s ∈ Iᶜ := by
        rw [Finset.mem_compl]
        intro hsI
        have hlt := (isGraphLinearExtension_iff g ρ).mp ((mem_linearExtensionFinset g ρ).mp hρ)
          s.succ 0 ((OrientedMultigraph.hasArc_iff g _ _).mpr (hleaf_in s hsI))
        have hss : s.succ = ρ ⟨I.card + 1 + j.1, hj_lt⟩ := Fin.succ_pred _ _
        rw [hss, hperm_inv_apply, Fin.lt_def] at hlt
        dsimp only at hlt
        omega
      ⟨s, hsIc⟩
    have hf2_bij : Function.Bijective f2 := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun j₁ j₂ heq ↦ ?_, by rw [Fintype.card_fin, Fintype.card_coe, hIc]⟩
      have hsucc_eq : ∀ j : Fin (n - I.card),
          (f2 j).1.succ = ρ ⟨I.card + 1 + j.1, by omega⟩ := fun j ↦ by
        dsimp only [f2]
        exact Fin.succ_pred _ _
      have hsucc : ρ ⟨I.card + 1 + j₁.1, by omega⟩ = ρ ⟨I.card + 1 + j₂.1, by omega⟩ :=
        (hsucc_eq j₁).symm.trans ((congr_arg Fin.succ (congr_arg Subtype.val heq)).trans
          (hsucc_eq j₂))
      have hv : (⟨I.card + 1 + j₁.1, by omega⟩ : Fin (n + 1)).1 =
          (⟨I.card + 1 + j₂.1, by omega⟩ : Fin (n + 1)).1 :=
        congr_arg (fun x : Fin (n + 1) ↦ (x : ℕ)) (ρ.injective hsucc)
      dsimp only at hv
      exact Fin.ext (by omega)
    (Equiv.ofBijective f1 hf1_bij, Equiv.ofBijective f2 hf2_bij)
  let invFun (pq : (Fin I.card ≃ ↥I) × (Fin (n - I.card) ≃ ↥(Iᶜ))) :
      {ρ : Equiv.Perm (Fin (n + 1)) // ρ ∈ linearExtensionFinset g} :=
    let p := pq.1
    let q := pq.2
    let f : Fin (n + 1) → Fin (n + 1) := fun t ↦
      if h1 : t.1 < I.card then (p ⟨t.1, h1⟩).1.succ
      else if h2 : t.1 = I.card then 0
      else (q ⟨t.1 - (I.card + 1), by omega⟩).1.succ
    have hf_bij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun t₁ t₂ heq ↦ ?_, rfl⟩
      dsimp only [f] at heq
      by_cases h11 : t₁.1 < I.card <;> by_cases h21 : t₂.1 < I.card
      · rw [dite_eq_left h11, dite_eq_left h21] at heq
        have hp : p ⟨t₁.1, h11⟩ = p ⟨t₂.1, h21⟩ := Subtype.ext (Fin.succ_injective n heq)
        have hv : (⟨t₁.1, h11⟩ : Fin I.card).1 = (⟨t₂.1, h21⟩ : Fin I.card).1 :=
          congr_arg (fun x : Fin I.card ↦ (x : ℕ)) (p.injective hp)
        exact Fin.ext hv
      · by_cases h22 : t₂.1 = I.card
        · rw [dite_eq_left h11, dite_eq_right h21, dite_eq_left h22] at heq
          exact absurd heq (Fin.succ_ne_zero _)
        · rw [dite_eq_left h11, dite_eq_right h21, dite_eq_right h22] at heq
          have hp_in : (p ⟨t₁.1, h11⟩).1 ∈ I := (p ⟨t₁.1, h11⟩).2
          have hq_in : (q ⟨t₂.1 - (I.card + 1), by omega⟩).1 ∈ Iᶜ :=
            (q ⟨t₂.1 - (I.card + 1), by omega⟩).2
          rw [Fin.succ_inj.mp heq] at hp_in
          exact absurd hp_in (Finset.mem_compl.mp hq_in)
      · by_cases h12 : t₁.1 = I.card
        · rw [dite_eq_right h11, dite_eq_left h12, dite_eq_left h21] at heq
          exact absurd heq.symm (Fin.succ_ne_zero _)
        · rw [dite_eq_right h11, dite_eq_right h12, dite_eq_left h21] at heq
          have hq_in : (q ⟨t₁.1 - (I.card + 1), by omega⟩).1 ∈ Iᶜ :=
            (q ⟨t₁.1 - (I.card + 1), by omega⟩).2
          have hp_in : (p ⟨t₂.1, h21⟩).1 ∈ I := (p ⟨t₂.1, h21⟩).2
          rw [Fin.succ_inj.mp heq] at hq_in
          exact absurd hp_in (Finset.mem_compl.mp hq_in)
      · by_cases h12 : t₁.1 = I.card <;> by_cases h22 : t₂.1 = I.card
        · exact Fin.ext (h12.trans h22.symm)
        · rw [dite_eq_right h11, dite_eq_left h12, dite_eq_right h21, dite_eq_right h22] at heq
          exact absurd heq.symm (Fin.succ_ne_zero _)
        · rw [dite_eq_right h11, dite_eq_right h12, dite_eq_right h21, dite_eq_left h22] at heq
          exact absurd heq (Fin.succ_ne_zero _)
        · rw [dite_eq_right h11, dite_eq_right h12, dite_eq_right h21, dite_eq_right h22] at heq
          have hq : q ⟨t₁.1 - (I.card + 1), by omega⟩ = q ⟨t₂.1 - (I.card + 1), by omega⟩ :=
            Subtype.ext (Fin.succ_injective n heq)
          have hv : (⟨t₁.1 - (I.card + 1), by omega⟩ : Fin (n - I.card)).1 =
              (⟨t₂.1 - (I.card + 1), by omega⟩ : Fin (n - I.card)).1 :=
            congr_arg (fun x : Fin (n - I.card) ↦ (x : ℕ)) (q.injective hq)
          dsimp only at hv
          exact Fin.ext (by omega)
    let ρ : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective f hf_bij
    have hρ0 : ρ ⟨I.card, Nat.lt_succ_of_le (Finset.card_le_univ I |>.trans_eq (by simp))⟩ = 0 := by
      change f ⟨I.card, _⟩ = 0
      simp [f]
    have hρ_inv0 : ρ⁻¹ 0 = ⟨I.card, Nat.lt_succ_of_le (Finset.card_le_univ I |>.trans_eq
        (by simp))⟩ := ρ.symm_apply_eq.mpr hρ0.symm
    have hρ_mem : ρ ∈ linearExtensionFinset g := by
      rw [mem_linearExtensionFinset, isGraphLinearExtension_iff]
      intro i j hij
      rw [OrientedMultigraph.hasArc_iff] at hij
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hj0 : j = 0
        · subst hj0; rw [g.loopless 0] at hij; exact absurd hij (Nat.lt_irrefl 0)
        · obtain ⟨s, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
          have hsnot : s ∉ I := by
            intro hs
            have := hleaf_in s hs
            rcases hg'.2 0 s.succ with h0 | h0 <;> omega
          have hsIc : s ∈ Iᶜ := Finset.mem_compl.mpr hsnot
          let t := q.symm ⟨s, hsIc⟩
          have hlt_k : I.card + 1 + t.1 < n + 1 := by omega
          have hρt : ρ ⟨I.card + 1 + t.1, hlt_k⟩ = s.succ := by
            change f ⟨I.card + 1 + t.1, hlt_k⟩ = s.succ
            have h1 : ¬ I.card + 1 + t.1 < I.card := by omega
            have h2 : I.card + 1 + t.1 ≠ I.card := by omega
            simp only [f, h1, h2, ↓reduceDIte]
            have hsub : (⟨I.card + 1 + t.1 - (I.card + 1), by omega⟩ : Fin (n - I.card)) = t :=
              Fin.ext (by simp)
            rw [hsub, show (q t).1 = s from congr_arg Subtype.val (q.apply_symm_apply ⟨s, hsIc⟩)]
          have hinv_s : ρ⁻¹ s.succ = ⟨I.card + 1 + t.1, hlt_k⟩ := ρ.symm_apply_eq.mpr hρt.symm
          rw [hρ_inv0, hinv_s, Fin.lt_def]
          dsimp only
          omega
      · by_cases hj0 : j = 0
        · subst hj0
          obtain ⟨s, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
          have hsI : s ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hij⟩
          let t := p.symm ⟨s, hsI⟩
          have hlt_k : t.1 < n + 1 := by
            have := Finset.card_le_univ I; simp at this; omega
          have hρt : ρ ⟨t.1, hlt_k⟩ = s.succ := by
            change f ⟨t.1, hlt_k⟩ = s.succ
            have h1 : t.1 < I.card := t.isLt
            simp only [f, h1, ↓reduceDIte]
            exact congr_arg Fin.succ (congr_arg Subtype.val (p.apply_symm_apply ⟨s, hsI⟩))
          have hinv_s : ρ⁻¹ s.succ = ⟨t.1, hlt_k⟩ := ρ.symm_apply_eq.mpr hρt.symm
          rw [hinv_s, hρ_inv0, Fin.lt_def]
          exact t.isLt
        · have hu := congr_fun₂ (congr_arg UndirectedMultigraph.mult hg'.1) i j
          have hstar : (starGraph n 0).underlying.mult i j = 0 := by
            simp [OrientedMultigraph.underlying_mult, starGraph_dirMult, hi0, hj0]
          rw [OrientedMultigraph.underlying_mult, hstar] at hu
          omega
    ⟨ρ, hρ_mem⟩
  let φ : {ρ : Equiv.Perm (Fin (n + 1)) // ρ ∈ linearExtensionFinset g} ≃
      (Fin I.card ≃ ↥I) × (Fin (n - I.card) ≃ ↥(Iᶜ)) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨ρ, hρ⟩ ↦ Subtype.ext <| Equiv.ext fun t ↦ by
        have h0 := h0_pos ρ hρ
        change (invFun (toFun ⟨ρ, hρ⟩)).1 t = ρ t
        dsimp only [invFun]
        rw [Equiv.ofBijective_apply]
        by_cases h1 : t.1 < I.card
        · rw [dite_eq_left h1]
          dsimp only [toFun]
          rw [Equiv.ofBijective_apply]
          dsimp only
          exact Fin.succ_pred _ _
        · by_cases h2 : t.1 = I.card
          · rw [dite_eq_right h1, dite_eq_left h2]
            have ht0 : t = ρ⁻¹ 0 := Fin.ext (h2.trans h0.symm)
            rw [ht0, hperm_apply_inv]
          · rw [dite_eq_right h1, dite_eq_right h2]
            dsimp only [toFun]
            rw [Equiv.ofBijective_apply]
            dsimp only
            have heq : (⟨I.card + 1 + (t.1 - (I.card + 1)), by omega⟩ : Fin (n + 1)) = t :=
              Fin.ext (by dsimp only; omega)
            exact (Fin.succ_pred _ _).trans (congrArg ρ heq)
      right_inv := fun ⟨p, q⟩ ↦ Prod.ext
        (Equiv.ext fun i ↦ Subtype.ext <| by
          dsimp only [toFun]
          rw [Equiv.ofBijective_apply]
          dsimp only
          have hi_lt : i.1 < n + 1 := by
            have := Finset.card_le_univ I; simp at this; omega
          have hval : (invFun (p, q)).1 ⟨i.1, hi_lt⟩ = (p i).1.succ := by
            dsimp only [invFun]
            rw [Equiv.ofBijective_apply]
            dsimp only
            rw [dite_eq_left i.isLt]
          exact Fin.succ_inj.mp ((Fin.succ_pred _ _).trans hval))
        (Equiv.ext fun j ↦ Subtype.ext <| by
          dsimp only [toFun]
          rw [Equiv.ofBijective_apply]
          dsimp only
          have hj_lt : I.card + 1 + j.1 < n + 1 := by omega
          have hval : (invFun (p, q)).1 ⟨I.card + 1 + j.1, hj_lt⟩ = (q j).1.succ := by
            have h1 : ¬ I.card + 1 + j.1 < I.card := by omega
            have h2 : I.card + 1 + j.1 ≠ I.card := by omega
            dsimp only [invFun]
            rw [Equiv.ofBijective_apply]
            dsimp only
            rw [dite_eq_right h1, dite_eq_right h2]
            exact congr_arg (fun t : Fin (n - I.card) ↦ (q t).1.succ)
              (Fin.ext (Nat.add_sub_cancel_left _ _))
          exact Fin.succ_inj.mp ((Fin.succ_pred _ _).trans hval)) }
  have eI : ↥I ≃ Fin I.card :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_fin])).symm
  have eIc : ↥(Iᶜ) ≃ Fin (n - I.card) :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_fin, hIc])).symm
  have cI : Fintype.card (Fin I.card ≃ ↥I) = I.card.factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin I.card)) eI),
      Fintype.card_perm, Fintype.card_fin]
  have cIc : Fintype.card (Fin (n - I.card) ≃ ↥(Iᶜ)) = (n - I.card).factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin (n - I.card))) eIc),
      Fintype.card_perm, Fintype.card_fin]
  rw [← Fintype.card_coe (linearExtensionFinset g), Fintype.card_congr φ,
    Fintype.card_prod, cI, cIc, hk]

private lemma card_upperEdgeFinset_star (n : ℕ) :
    (upperEdgeFinset (starGraph n 0).underlying).card = n := by
  symm
  conv_lhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
  refine Finset.card_bij (fun (s : Fin n) _ ↦ (0, s.succ)) ?_ ?_ ?_
  · intro s _
    rw [mem_upperEdgeFinset]
    refine ⟨Fin.succ_pos s, ?_⟩
    simp [OrientedMultigraph.underlying_mult, starGraph_dirMult, Fin.succ_ne_zero s]
  · intro s₁ _ s₂ _ heq
    exact Fin.succ_injective n (Prod.mk.inj heq).2
  · intro ⟨i, j⟩ hp
    rw [mem_upperEdgeFinset] at hp
    have hij : i < j := hp.1
    have hpos : 0 < (starGraph n 0).dirMult i j + (starGraph n 0).dirMult j i := by
      simpa [OrientedMultigraph.underlying_mult] using hp.2
    have hi0 : i = 0 := by
      by_contra hne
      have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
      simp [starGraph_dirMult, hne, hj0] at hpos
    subst hi0
    obtain ⟨s, rfl⟩ := Fin.eq_succ_of_ne_zero hij.ne'
    exact ⟨s, Finset.mem_univ s, rfl⟩

private lemma card_filter_starInCount (n k : ℕ) :
    ((orientationsOf (starGraph n 0).underlying).filter fun g ↦ starInCount g = k).card =
      n.choose k := by
  classical
  let G := (starGraph n 0).underlying
  let e := orientationFlipEquiv G (starGraph n 0) (starGraph_mem_orientationsOf n 0)
  have hn : n = (Finset.univ : Finset (upperEdgeFinset G)).card := by
    rw [Finset.card_univ, Fintype.card_coe, card_upperEdgeFinset_star]
  conv_rhs => rw [hn, ← Finset.card_powersetCard]
  symm
  refine Finset.card_bij (fun S _ ↦ (e (fun x : upperEdgeFinset G ↦ decide (x ∈ S))).1) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.mem_filter]
    refine ⟨(e _).2, ?_⟩
    rw [← flipCount_starGraph_zero (e _).2,
      flipCount_orientationFlipEquiv (starGraph_simple n 0) (starGraph_mem_orientationsOf n 0)]
    have hfilt : (Finset.univ.filter fun x : upperEdgeFinset G ↦ decide (x ∈ S) = true) = S := by
      ext x; simp
    rw [hfilt, hS.2]
  · intro S₁ _ S₂ _ heq
    have hsub : e (fun x : upperEdgeFinset G ↦ decide (x ∈ S₁)) =
        e (fun x : upperEdgeFinset G ↦ decide (x ∈ S₂)) := Subtype.ext heq
    have hfun := congr_fun (e.injective hsub)
    ext x
    simpa using congr_arg (· = true) (hfun x)
  · intro g hg
    rw [Finset.mem_filter] at hg
    let b : upperEdgeFinset G → Bool := e.symm ⟨g, hg.1⟩
    let S : Finset (upperEdgeFinset G) := Finset.univ.filter fun x ↦ b x = true
    have hS_card : S.card = k := by
      have hflip := flipCount_orientationFlipEquiv (starGraph_simple n 0)
        (starGraph_mem_orientationsOf n 0) b
      have hgb : (e b).1 = g := congr_arg Subtype.val (e.apply_symm_apply ⟨g, hg.1⟩)
      rw [hgb, flipCount_starGraph_zero hg.1, hg.2] at hflip
      exact hflip.symm
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩, ?_⟩
    have hdec : (fun x : upperEdgeFinset G ↦ decide (x ∈ S)) = b := by
      funext x
      cases hbx : b x <;> simp [S, hbx]
    rw [hdec]
    exact congr_arg Subtype.val (e.apply_symm_apply ⟨g, hg.1⟩)

private lemma star_magic_sum_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ g ∈ orientationsOf (starGraph n 0).underlying,
      (-1 : ℝ) ^ OrientedMultigraph.flipCount (starGraph n 0) g *
        ((linearExtensionFinset g).card : ℝ) * starMuruaBernoulli ℝ n (starInCount g) = 0 := by
  have hmaps : ∀ g ∈ orientationsOf (starGraph n 0).underlying,
      starInCount g ∈ Finset.range (n + 1) := fun g _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (starInCount_le g))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm :
      (∑ k ∈ Finset.range (n + 1),
          ∑ g ∈ (orientationsOf (starGraph n 0).underlying).filter (fun g ↦ starInCount g = k),
            (-1 : ℝ) ^ OrientedMultigraph.flipCount (starGraph n 0) g *
              ((linearExtensionFinset g).card : ℝ) * starMuruaBernoulli ℝ n (starInCount g)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.factorial : ℝ) * ((-1 : ℝ) ^ k * starMuruaBernoulli ℝ n k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hconst :
        (∑ g ∈ (orientationsOf (starGraph n 0).underlying).filter (fun g ↦ starInCount g = k),
            (-1 : ℝ) ^ OrientedMultigraph.flipCount (starGraph n 0) g *
              ((linearExtensionFinset g).card : ℝ) * starMuruaBernoulli ℝ n (starInCount g)) =
          ∑ _ ∈ (orientationsOf (starGraph n 0).underlying).filter (fun g ↦ starInCount g = k),
            (-1 : ℝ) ^ k * (((k.factorial * (n - k).factorial : ℕ) : ℝ)) *
              starMuruaBernoulli ℝ n k := by
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hg_mem := (Finset.mem_filter.mp hg).1
      have hsk := (Finset.mem_filter.mp hg).2
      rw [flipCount_starGraph_zero hg_mem, card_linearExtensionFinset_star hg_mem, hsk]
    rw [hconst, Finset.sum_const, card_filter_starInCount n k, nsmul_eq_mul]
    have hch : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have hch_real : (n.choose k : ℝ) * ((k.factorial * (n - k).factorial : ℕ) : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast (by rw [← mul_assoc]; exact hch :
        n.choose k * (k.factorial * (n - k).factorial) = n.factorial)
    calc
      (n.choose k : ℝ) *
          ((-1 : ℝ) ^ k * ((k.factorial * (n - k).factorial : ℕ) : ℝ) *
            starMuruaBernoulli ℝ n k)
        = ((n.choose k : ℝ) * ((k.factorial * (n - k).factorial : ℕ) : ℝ)) *
            ((-1 : ℝ) ^ k * starMuruaBernoulli ℝ n k) := by ring
      _ = (n.factorial : ℝ) * ((-1 : ℝ) ^ k * starMuruaBernoulli ℝ n k) := by rw [hch_real]
  rw [hterm, ← Finset.mul_sum, sum_signed_starMuruaBernoulli_eq_zero ℝ hn, mul_zero]

private lemma succAbove_succ_eq_succ_succAbove {m : ℕ} (s : Fin (m + 1)) (t : Fin m) :
    s.succ.succAbove t.succ = (s.succAbove t).succ := by
  by_cases hlt : t.castSucc < s
  · have h1 : t.succ.castSucc < s.succ := by rw [Fin.lt_def] at hlt ⊢; simp at *; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ hlt]
    rfl
  · have h1 : s.succ ≤ t.succ.castSucc := by
      have := not_lt.mp hlt
      rw [Fin.le_def] at this ⊢; simp at *; omega
    rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]

private lemma contractEdge_star_mem_and_inCount {m : ℕ}
    {g : OrientedMultigraph (m + 2)} (hg : g ∈ orientationsOf (starGraph (m + 1) 0).underlying)
    (s : Fin (m + 1)) (hs_out : g.dirMult 0 s.succ = 1) :
    contractEdge g 0 s.succ (Fin.succ_pos s) ∈ orientationsOf (starGraph m 0).underlying ∧
      starInCount (contractEdge g 0 s.succ (Fin.succ_pos s)) = starInCount g := by
  have hg' := (OrientedMultigraph.isOrientationOf_iff g _).mp ((mem_orientationsOf_iff).mp hg)
  have hs_in0 : g.dirMult s.succ 0 = 0 := by
    have hu := congr_fun₂ (congr_arg UndirectedMultigraph.mult hg'.1) 0 s.succ
    have hstar : (starGraph (m + 1) 0).underlying.mult 0 s.succ = 1 := by
      simp [OrientedMultigraph.underlying_mult, starGraph_dirMult, Fin.succ_ne_zero s]
    rw [OrientedMultigraph.underlying_mult, hstar] at hu
    rcases hg'.2 0 s.succ with h0 | h0 <;> omega
  let gc := contractEdge g 0 s.succ (Fin.succ_pos s)
  have hmerged : contractMergedVertex 0 s.succ (Fin.succ_pos s) = 0 :=
    Fin.ext (by simp [contractMergedVertex_def])
  have hfilter0 :
      Finset.univ.filter (contractVertexMap 0 s.succ (Fin.succ_pos s) · = 0) = {0, s.succ} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [← hmerged, contractVertexMap_eq_merged_iff_star 0 s.succ (Fin.succ_pos s) x]
  have hfilter_succ (t : Fin m) :
      Finset.univ.filter (contractVertexMap 0 s.succ (Fin.succ_pos s) · = t.succ) =
        {(s.succAbove t).succ} := by
    ext x
    have hne : t.succ ≠ contractMergedVertex 0 s.succ (Fin.succ_pos s) := by
      rw [hmerged]; exact Fin.succ_ne_zero t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [contractVertexMap_eq_of_ne_star 0 s.succ (Fin.succ_pos s) x hne,
      succAbove_succ_eq_succ_succAbove]
  have hgc_0t (t : Fin m) : gc.dirMult 0 t.succ = g.dirMult 0 (s.succAbove t).succ := by
    simp only [gc, contractEdge_dirMult, (Fin.succ_ne_zero t).symm, ite_false, hfilter0,
      hfilter_succ, Finset.sum_pair (Fin.succ_pos s).ne, Finset.sum_singleton]
    have hs_leaf : g.dirMult s.succ (s.succAbove t).succ = 0 := by
      have hu := congr_fun₂ (congr_arg UndirectedMultigraph.mult hg'.1) s.succ
        (s.succAbove t).succ
      have hstar : (starGraph (m + 1) 0).underlying.mult s.succ (s.succAbove t).succ = 0 := by
        simp [OrientedMultigraph.underlying_mult, starGraph_dirMult, Fin.succ_ne_zero s,
          Fin.succ_ne_zero _]
      rw [OrientedMultigraph.underlying_mult, hstar] at hu
      omega
    rw [hs_leaf, add_zero]
  have hgc_t0 (t : Fin m) : gc.dirMult t.succ 0 = g.dirMult (s.succAbove t).succ 0 := by
    simp only [gc, contractEdge_dirMult, Fin.succ_ne_zero t, ite_false, hfilter0,
      hfilter_succ, Finset.sum_singleton, Finset.sum_pair (Fin.succ_pos s).ne]
    have hs_leaf : g.dirMult (s.succAbove t).succ s.succ = 0 := by
      have hu := congr_fun₂ (congr_arg UndirectedMultigraph.mult hg'.1)
        (s.succAbove t).succ s.succ
      have hstar : (starGraph (m + 1) 0).underlying.mult (s.succAbove t).succ s.succ = 0 := by
        simp [OrientedMultigraph.underlying_mult, starGraph_dirMult, Fin.succ_ne_zero s,
          Fin.succ_ne_zero _]
      rw [OrientedMultigraph.underlying_mult, hstar] at hu
      omega
    rw [hs_leaf, add_zero]
  have hgc_tt (t₁ t₂ : Fin m) : gc.dirMult t₁.succ t₂.succ = 0 := by
    simp only [gc, contractEdge_dirMult]
    split_ifs with h
    · rfl
    · rw [hfilter_succ, hfilter_succ, Finset.sum_singleton, Finset.sum_singleton]
      have hu := congr_fun₂ (congr_arg UndirectedMultigraph.mult hg'.1)
        (s.succAbove t₁).succ (s.succAbove t₂).succ
      have hstar : (starGraph (m + 1) 0).underlying.mult (s.succAbove t₁).succ
          (s.succAbove t₂).succ = 0 := by
        simp [OrientedMultigraph.underlying_mult, starGraph_dirMult, Fin.succ_ne_zero _]
      rw [OrientedMultigraph.underlying_mult, hstar] at hu
      omega
  refine ⟨?_, ?_⟩
  · have hc := contractEdge_isPureOrientation_and_simple hg (isTree_starGraph (m + 1) 0)
      (starGraph_simple (m + 1) 0) (Fin.succ_pos s) (by
        simp [OrientedMultigraph.underlying_mult, starGraph_dirMult, Fin.succ_ne_zero s])
    rw [mem_orientationsOf_iff, OrientedMultigraph.isOrientationOf_iff]
    refine ⟨?_, (OrientedMultigraph.isPureOrientation_iff _).mp hc.1⟩
    dsimp only [gc] at hgc_0t hgc_t0 hgc_tt
    ext i j
    rw [OrientedMultigraph.underlying_mult, OrientedMultigraph.underlying_mult]
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · subst hi0 hj0; rw [gc.loopless, zero_add]; simp [starGraph_dirMult]
    · subst hi0
      obtain ⟨t₂, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
      rw [hgc_0t, hgc_t0]
      have hu := congr_fun₂ (congr_arg UndirectedMultigraph.mult hg'.1) 0 (s.succAbove t₂).succ
      simp only [OrientedMultigraph.underlying_mult, starGraph_dirMult, Fin.succ_ne_zero] at hu ⊢
      exact hu
    · subst hj0
      obtain ⟨t₁, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
      rw [hgc_t0, hgc_0t]
      have hu := congr_fun₂ (congr_arg UndirectedMultigraph.mult hg'.1) (s.succAbove t₁).succ 0
      simp only [OrientedMultigraph.underlying_mult, starGraph_dirMult, Fin.succ_ne_zero] at hu ⊢
      exact hu
    · obtain ⟨t₁, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
      obtain ⟨t₂, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
      rw [hgc_tt, hgc_tt, zero_add]
      simp [starGraph_dirMult, Fin.succ_ne_zero]
  · rw [starInCount_def, starInCount_def]
    dsimp only [gc] at hgc_t0
    simp_rw [hgc_t0]
    refine Finset.card_bij (fun t _ ↦ s.succAbove t) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_univ _, ht.2⟩
    · intro t₁ _ t₂ _ h
      exact Fin.succAbove_right_injective h
    · intro x hx
      rw [Finset.mem_filter] at hx
      have hne_s : x ≠ s := by
        intro h; subst h; omega
      obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hne_s
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hx.2⟩, rfl⟩

/-- **Bernoulli formula for tree-level `n`-star Murua coefficients** (`App B`, `line 4042`): for
every pure orientation `g ∈ orientationsOf (starGraph n 0).underlying`,
`treeMurua g = starMuruaBernoulli ℝ n (starInCount g)`. -/
theorem treeMurua_star_eq_starMuruaBernoulli :
    ∀ (n : ℕ) {g : OrientedMultigraph (n + 1)},
      g ∈ orientationsOf (starGraph n 0).underlying →
      treeMurua g = starMuruaBernoulli ℝ n (starInCount g)
  | 0, g, _ => by
    have hk0 : starInCount g = 0 := by have := starInCount_le g; omega
    rw [hk0, treeMurua_one g, starMuruaBernoulli_def]
    norm_num [Finset.sum_range_succ]
  | m + 1, g, hg => by
    have ih : ∀ {h : OrientedMultigraph (m + 1)}, h ∈ orientationsOf (starGraph m 0).underlying →
        treeMurua h = starMuruaBernoulli ℝ m (starInCount h) :=
      fun hh ↦ treeMurua_star_eq_starMuruaBernoulli m hh
    refine fixed_tree_murua_unique (starGraph_simple (m + 1) 0)
      (starGraph_mem_orientationsOf (m + 1) 0) (fun h hh p hp ↦ ?_)
      (sum_orientationsOf_treeMurua_eq_zero (by omega : 2 ≤ m + 2) (isTree_starGraph (m + 1) 0)
        (starGraph_simple (m + 1) 0) (starGraph_mem_orientationsOf (m + 1) 0))
      (star_magic_sum_eq_zero (by omega : 1 ≤ m + 1)) g hg
    rcases p with ⟨u, v⟩
    rw [mem_upperEdgeFinset] at hp
    have hu0 : u = 0 := by
      by_contra hne
      have hv0 : v ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le u) hp.1)
      simp [OrientedMultigraph.underlying_mult, starGraph_dirMult, hne, hv0] at hp
    subst hu0
    obtain ⟨s, rfl⟩ := Fin.eq_succ_of_ne_zero hp.1.ne'
    dsimp only
    have hh' := (OrientedMultigraph.isOrientationOf_iff h _).mp ((mem_orientationsOf_iff).mp hh)
    have hstar : (starGraph (m + 1) 0).underlying.mult 0 s.succ = 1 := by
      simp [OrientedMultigraph.underlying_mult, starGraph_dirMult, Fin.succ_ne_zero s]
    have hu_h : h.dirMult 0 s.succ + h.dirMult s.succ 0 = 1 := by
      rw [← OrientedMultigraph.underlying_mult, hh'.1, hstar]
    let contrStep (h₁ : OrientedMultigraph (m + 2))
        (hh₁ : h₁ ∈ orientationsOf (starGraph (m + 1) 0).underlying)
        (hs1 : h₁.dirMult 0 s.succ = 1) :
        treeMurua h₁ + treeMurua (flipEdge h₁ 0 s.succ) =
          starMuruaBernoulli ℝ (m + 1) (starInCount h₁) +
            starMuruaBernoulli ℝ (m + 1) (starInCount (flipEdge h₁ 0 s.succ)) := by
      have hh₁' := (OrientedMultigraph.isOrientationOf_iff h₁ _).mp
        ((mem_orientationsOf_iff).mp hh₁)
      have hs0 : h₁.dirMult s.succ 0 = 0 := by
        have hu1 := congr_fun₂ (congr_arg UndirectedMultigraph.mult hh₁'.1) 0 s.succ
        rw [OrientedMultigraph.underlying_mult, hstar] at hu1
        omega
      have hcontr := treeMurua_contraction_rule (isTree_starGraph (m + 1) 0)
        (starGraph_simple (m + 1) 0) hh₁ (Fin.succ_pos s) hstar
      obtain ⟨hgc_mem, hgc_in⟩ := contractEdge_star_mem_and_inCount hh₁ s hs1
      have hih := ih hgc_mem
      rw [hgc_in] at hih
      have hflip_in : starInCount (flipEdge h₁ 0 s.succ) = starInCount h₁ + 1 := by
        rw [starInCount_def, starInCount_def]
        have hfilt : (Finset.univ.filter fun t : Fin (m + 1) ↦
              0 < (flipEdge h₁ 0 s.succ).dirMult t.succ 0) =
            insert s (Finset.univ.filter fun t : Fin (m + 1) ↦ 0 < h₁.dirMult t.succ 0) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            flipEdge_dirMult]
          by_cases hts : t = s
          · subst hts
            simp [Fin.succ_ne_zero t, hs1]
          · simp [hts]
        have hnot : s ∉ Finset.univ.filter fun t : Fin (m + 1) ↦ 0 < h₁.dirMult t.succ 0 := by
          simp [hs0]
        rw [hfilt, Finset.card_insert_of_notMem hnot]
      have hk_lt : starInCount h₁ < m + 1 := by
        have hle := starInCount_le (flipEdge h₁ 0 s.succ)
        omega
      rw [hflip_in, hcontr, hih, starMuruaBernoulli_add_succ ℝ hk_lt, Nat.add_sub_cancel]
    rcases hh'.2 0 s.succ with h0 | h0
    · have h1 : (flipEdge h 0 s.succ).dirMult 0 s.succ = 1 := by
        have hvu : h.dirMult s.succ 0 = 1 := by omega
        simp [flipEdge_dirMult, (Fin.succ_ne_zero s).symm, hvu]
      have hc := contrStep (flipEdge h 0 s.succ) (flipEdge_mem_orientationsOf hh 0 s.succ) h1
      rw [flipEdge_involutive] at hc
      linarith
    · have h1 : h.dirMult 0 s.succ = 1 := by omega
      exact contrStep h hh h1

/-- Explicit `starGraph n k` specialization (`App B`, `line 4042`): for `k ≤ n`,
`treeMurua (starGraph n k) = starMuruaBernoulli ℝ n k`. -/
theorem treeMurua_starGraph_eq_starMuruaBernoulli {n k : ℕ} (hk : k ≤ n) :
    treeMurua (starGraph n k) = starMuruaBernoulli ℝ n k := by
  have hin : starInCount (starGraph n k) = k := by
    rw [starInCount_def]
    have hfilt : (Finset.univ.filter fun s : Fin n ↦ 0 < (starGraph n k).dirMult s.succ 0) =
        Finset.univ.filter fun s : Fin n ↦ s.1 < k := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, starGraph_dirMult,
        Fin.succ_ne_zero s, false_and, or_false, Fin.val_succ]
      by_cases hs : s.1 < k <;> simp [hs]
    rw [hfilt]
    symm
    conv_lhs => rw [← Finset.card_range k]
    refine Finset.card_bij (fun (i : ℕ) hi ↦ ⟨i, by rw [Finset.mem_range] at hi; omega⟩) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    · intro i₁ _ i₂ _ h
      exact congr_arg Fin.val h
    · intro s hs
      rw [Finset.mem_filter] at hs
      exact ⟨s.1, Finset.mem_range.mpr hs.2, Fin.ext rfl⟩
  rw [treeMurua_star_eq_starMuruaBernoulli n (starGraph_mem_orientationsOf n k), hin]

end Papers.arxiv_2609_40291
