module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Ke Wei, "On the Policy
   Convergence of Policy Mirror Descent Methods", arXiv:2607.11626v1,
   https://arxiv.org/abs/2607.11626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11626.Legendre1D

import Mathlib.Topology.Order.IntermediateValue

/-!
# Monotone Inverse Machinery for Potential Derivatives

Sections 3.2–3.5 of Li & Wei (*On the Policy Convergence of Policy Mirror Descent Methods*,
`arXiv:2607.11626v1`): classical inverses `strictAntiInv` and `strictMonoInv` on intervals,
continuity and monotonicity of inverses, intermediate-value range characterizations for `ψ'`, and
domain/image/comparison APIs for $\varphi(x) = -\psi'(x)$ (`phiFun`, `phiInv`) and
$\chi(x) = \psi'(1 - x)$ (`chiFun`, `chiInv`).

## Main declarations

- `strictAntiInv`, `strictMonoInv`, `continuousOn_strictMonoInv_of_ordConnected`,
  `Ici_subset_image_Ioc_of_strictAntiOn`, `image_Ioo_eq_univ_of_strictAntiOn`,
  `mem_image_deriv_interior`: general monotone inverse construction and range theorems.
- `phiFun`, `phiInv`, `strictAntiOn_phiFun`, `continuousOn_phiFun`, `mem_image_phiFun_of_gt`,
  `mem_image_phiFun_of_case4`: Case 2 and Case 4 inverse map $\varphi^{-1}$.
- `chiFun`, `chiInv`, `strictAntiOn_chiFun`, `continuousOn_chiFun`, `mem_image_chiFun_of_gt`,
  `mem_image_chiFun_of_case4`: Case 3 and Case 4 inverse map $\chi^{-1}$.

## Source correspondence

- `main.tex`:
  - Sections 3.2–3.5 (lines 679–981): `phiFun`, `phiInv`, `chiFun`, `chiInv`, `strictMonoInv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_2607_11626

/-! ### General Monotone Inverses on Intervals -/

section GeneralMonotoneInverses

/-- Classical inverse of a strictly antitone function on a set $I \subseteq \mathbb{R}$,
defined on $f(I)$ and equal to $0$ outside $f(I)$. -/
def strictAntiInv (I : Set ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ := by
  classical
  exact if h : ∃ x ∈ I, f x = y then h.choose else 0

lemma strictAntiInv_mem_and_apply {I : Set ℝ} {f : ℝ → ℝ} {y : ℝ} (hy : y ∈ f '' I) :
    strictAntiInv I f y ∈ I ∧ f (strictAntiInv I f y) = y := by
  classical
  have hex : ∃ x ∈ I, f x = y := hy
  simpa only [strictAntiInv, hex, ↓reduceDIte] using hex.choose_spec

lemma strictAntiInv_mem {I : Set ℝ} {f : ℝ → ℝ} {y : ℝ} (hy : y ∈ f '' I) :
    strictAntiInv I f y ∈ I :=
  (strictAntiInv_mem_and_apply hy).1

lemma apply_strictAntiInv {I : Set ℝ} {f : ℝ → ℝ} {y : ℝ} (hy : y ∈ f '' I) :
    f (strictAntiInv I f y) = y :=
  (strictAntiInv_mem_and_apply hy).2

@[simp] lemma strictAntiInv_apply {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictAntiOn f I)
    {x : ℝ} (hx : x ∈ I) :
    strictAntiInv I f (f x) = x := by
  obtain ⟨hx', hfx'⟩ := strictAntiInv_mem_and_apply ⟨x, hx, rfl⟩
  exact hf.injOn hx' hx hfx'

lemma strictAntiOn_strictAntiInv {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictAntiOn f I) :
    StrictAntiOn (strictAntiInv I f) (f '' I) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  obtain ⟨hx₁, hfx₁⟩ := strictAntiInv_mem_and_apply hy₁
  obtain ⟨hx₂, hfx₂⟩ := strictAntiInv_mem_and_apply hy₂
  by_contra hge
  have hle : strictAntiInv I f y₁ ≤ strictAntiInv I f y₂ := not_lt.mp hge
  rcases hle.eq_or_lt with heq | hlt'
  · rw [← hfx₁, ← hfx₂, heq] at hlt; exact lt_irrefl _ hlt
  · have := hf hx₁ hx₂ hlt'
    rw [hfx₁, hfx₂] at this
    linarith

lemma strictAntiInv_le_iff {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictAntiOn f I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ f '' I) :
    strictAntiInv I f y ≤ x ↔ f x ≤ y := by
  have hyx := strictAntiInv_mem_and_apply hy
  constructor
  · intro hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq, hyx.2]
    · linarith [hf hyx.1 hx hlt, hyx.2]
  · intro hle
    by_contra hgt
    have := hf hx hyx.1 (not_le.mp hgt)
    linarith [hyx.2]

lemma le_strictAntiInv_iff {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictAntiOn f I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ f '' I) :
    x ≤ strictAntiInv I f y ↔ y ≤ f x := by
  have hyx := strictAntiInv_mem_and_apply hy
  constructor
  · intro hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq, hyx.2]
    · exact hyx.2.symm.le.trans (hf hx hyx.1 hlt).le
  · intro hle
    by_contra hgt
    have := hf hyx.1 hx (not_le.mp hgt)
    linarith [hyx.2]

/-- Classical inverse of a strictly monotone function on $I \subseteq \mathbb{R}$. -/
def strictMonoInv (I : Set ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  strictAntiInv I (fun x ↦ -f x) (-y)

lemma strictMonoInv_mem_and_apply {I : Set ℝ} {f : ℝ → ℝ} {y : ℝ} (hy : y ∈ f '' I) :
    strictMonoInv I f y ∈ I ∧ f (strictMonoInv I f y) = y := by
  have hy' : -y ∈ (fun x ↦ -f x) '' I := let ⟨x, hx, hfx⟩ := hy; ⟨x, hx, by simp [hfx]⟩
  obtain ⟨hx, hfx⟩ := strictAntiInv_mem_and_apply hy'
  rw [strictMonoInv]
  exact ⟨hx, by linarith⟩

lemma strictMonoInv_mem {I : Set ℝ} {f : ℝ → ℝ} {y : ℝ} (hy : y ∈ f '' I) :
    strictMonoInv I f y ∈ I :=
  (strictMonoInv_mem_and_apply hy).1

lemma apply_strictMonoInv {I : Set ℝ} {f : ℝ → ℝ} {y : ℝ} (hy : y ∈ f '' I) :
    f (strictMonoInv I f y) = y :=
  (strictMonoInv_mem_and_apply hy).2

@[simp] lemma strictMonoInv_apply {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictMonoOn f I)
    {x : ℝ} (hx : x ∈ I) :
    strictMonoInv I f (f x) = x :=
  strictAntiInv_apply hf.neg hx

lemma strictMonoOn_strictMonoInv {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictMonoOn f I) :
    StrictMonoOn (strictMonoInv I f) (f '' I) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hy₁' : -y₁ ∈ (fun x ↦ -f x) '' I := let ⟨x, hx, hfx⟩ := hy₁; ⟨x, hx, by simp [hfx]⟩
  have hy₂' : -y₂ ∈ (fun x ↦ -f x) '' I := let ⟨x, hx, hfx⟩ := hy₂; ⟨x, hx, by simp [hfx]⟩
  exact strictAntiOn_strictAntiInv hf.neg hy₂' hy₁' (neg_lt_neg hlt)

lemma strictMonoInv_le_iff {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictMonoOn f I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ f '' I) :
    strictMonoInv I f y ≤ x ↔ y ≤ f x := by
  have hy' : -y ∈ (fun z ↦ -f z) '' I := let ⟨z, hz, hfz⟩ := hy; ⟨z, hz, by simp [hfz]⟩
  simpa only [strictMonoInv, neg_le_neg_iff] using strictAntiInv_le_iff hf.neg hx hy'

lemma le_strictMonoInv_iff {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictMonoOn f I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ f '' I) :
    x ≤ strictMonoInv I f y ↔ f x ≤ y := by
  have hy' : -y ∈ (fun z ↦ -f z) '' I := let ⟨z, hz, hfz⟩ := hy; ⟨z, hz, by simp [hfz]⟩
  simpa only [strictMonoInv, neg_le_neg_iff] using le_strictAntiInv_iff hf.neg hx hy'

lemma continuousOn_strictMonoInv_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f I) :
    ContinuousOn (strictMonoInv I f) (f '' I) := by
  rw [Metric.continuousOn_iff]
  intro y hy ε hε
  obtain ⟨x, hx, rfl⟩ := hy
  by_cases hleft : ∃ a ∈ I, a < x
  · by_cases hright : ∃ b ∈ I, x < b
    · obtain ⟨a, ha, hax⟩ := hleft
      obtain ⟨b, hb, hxb⟩ := hright
      let a' := max a (x - ε / 2)
      let b' := min b (x + ε / 2)
      have ha'I : a' ∈ I := hI.out ha hx ⟨le_max_left _ _, max_le hax.le (by linarith)⟩
      have hb'I : b' ∈ I := hI.out hx hb ⟨le_min hxb.le (by linarith), min_le_left _ _⟩
      have ha'x : a' < x := max_lt hax (by linarith)
      have hxb' : x < b' := lt_min hxb (by linarith)
      let δ := min (f x - f a') (f b' - f x)
      have hδ : 0 < δ := lt_min (sub_pos.mpr (hf_mono ha'I hx ha'x))
        (sub_pos.mpr (hf_mono hx hb'I hxb'))
      refine ⟨δ, hδ, fun y' hy' hdist ↦ ?_⟩
      obtain ⟨x', hx', rfl⟩ := hy'
      rw [strictMonoInv_apply hf_mono hx, strictMonoInv_apply hf_mono hx']
      rw [Real.dist_eq, abs_lt] at hdist ⊢
      have ha'lt : a' < x' := by
        by_contra hle
        have := hf_mono.monotoneOn hx' ha'I (not_lt.mp hle)
        linarith [min_le_left (f x - f a') (f b' - f x)]
      have hltb' : x' < b' := by
        by_contra hle
        have := hf_mono.monotoneOn hb'I hx' (not_lt.mp hle)
        linarith [min_le_right (f x - f a') (f b' - f x)]
      have h1 : x - ε / 2 ≤ a' := le_max_right _ _
      have h2 : b' ≤ x + ε / 2 := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    · push Not at hright
      obtain ⟨a, ha, hax⟩ := hleft
      let a' := max a (x - ε / 2)
      have ha'I : a' ∈ I := hI.out ha hx ⟨le_max_left _ _, max_le hax.le (by linarith)⟩
      have ha'x : a' < x := max_lt hax (by linarith)
      refine ⟨f x - f a', sub_pos.mpr (hf_mono ha'I hx ha'x), fun y' hy' hdist ↦ ?_⟩
      obtain ⟨x', hx', rfl⟩ := hy'
      rw [strictMonoInv_apply hf_mono hx, strictMonoInv_apply hf_mono hx']
      rw [Real.dist_eq, abs_lt] at hdist ⊢
      have ha'lt : a' < x' := by
        by_contra hle
        have := hf_mono.monotoneOn hx' ha'I (not_lt.mp hle)
        linarith
      have hle_x : x' ≤ x := hright x' hx'
      have h1 : x - ε / 2 ≤ a' := le_max_right _ _
      exact ⟨by linarith, by linarith⟩
  · push Not at hleft
    by_cases hright : ∃ b ∈ I, x < b
    · obtain ⟨b, hb, hxb⟩ := hright
      let b' := min b (x + ε / 2)
      have hb'I : b' ∈ I := hI.out hx hb ⟨le_min hxb.le (by linarith), min_le_left _ _⟩
      have hxb' : x < b' := lt_min hxb (by linarith)
      refine ⟨f b' - f x, sub_pos.mpr (hf_mono hx hb'I hxb'), fun y' hy' hdist ↦ ?_⟩
      obtain ⟨x', hx', rfl⟩ := hy'
      rw [strictMonoInv_apply hf_mono hx, strictMonoInv_apply hf_mono hx']
      rw [Real.dist_eq, abs_lt] at hdist ⊢
      have hltb' : x' < b' := by
        by_contra hle
        have := hf_mono.monotoneOn hb'I hx' (not_lt.mp hle)
        linarith
      have hx_le : x ≤ x' := hleft x' hx'
      have h2 : b' ≤ x + ε / 2 := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    · push Not at hright
      refine ⟨1, zero_lt_one, fun y' hy' _ ↦ ?_⟩
      obtain ⟨x', hx', rfl⟩ := hy'
      have heq : x' = x := le_antisymm (hright x' hx') (hleft x' hx')
      subst heq
      simpa [strictMonoInv_apply hf_mono hx] using hε

lemma continuousOn_strictAntiInv_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ}
    (hf_anti : StrictAntiOn f I) :
    ContinuousOn (strictAntiInv I f) (f '' I) := by
  have hmono : ContinuousOn (strictMonoInv I (fun x ↦ -f x)) ((fun x ↦ -f x) '' I) :=
    continuousOn_strictMonoInv_of_ordConnected hI hf_anti.neg
  have heq : strictAntiInv I f = fun y ↦ strictMonoInv I (fun x ↦ -f x) (-y) := by
    ext y; simp [strictMonoInv]
  rw [heq]
  refine hmono.comp continuous_neg.continuousOn fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, hx, rfl⟩

/-- Image characterization for continuous function on `(0, b]` with blowup at
`0⁺`: `[f b, ∞) ⊆ f '' Ioc 0 b`. -/
lemma Ici_subset_image_Ioc_of_strictAntiOn {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioc 0 b))
    (hblow : Tendsto f (𝓝[>] 0) atTop) :
    Set.Ici (f b) ⊆ f '' Set.Ioc 0 b := by
  intro y hy
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hy) with rfl | hgt
  · exact ⟨b, ⟨hb, le_rfl⟩, rfl⟩
  · obtain ⟨t, hyt, ht0, htb⟩ :=
      ((Filter.tendsto_atTop.mp hblow (y + 1)).and (Ioo_mem_nhdsGT hb)).exists
    have hcont' : ContinuousOn (fun x ↦ -f x) (Set.Icc t b) :=
      (hcont.mono (Set.Icc_subset_Ioc_left ht0)).neg
    have hle : -f t ≤ -y := by linarith
    have hge : -y ≤ -f b := by linarith
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc htb.le hcont' ⟨hle, hge⟩
    exact ⟨x, ⟨ht0.trans_le hx.1, hx.2⟩, by linarith⟩

/-- Image characterization for continuous strictly antitone function on `(0, 1)` with blowups
`0⁺ → +∞` and `1⁻ → -∞`: every `y : ℝ` lies in `f '' Ioo 0 1`. -/
lemma image_Ioo_eq_univ_of_strictAntiOn {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioo 0 1)) (hanti : StrictAntiOn f (Set.Ioo 0 1))
    (htop : Tendsto f (𝓝[>] 0) atTop) (hbot : Tendsto f (𝓝[<] 1) atBot) (y : ℝ) :
    y ∈ f '' Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨t₁, hyt₁, ht₁0, ht₁1⟩ :=
    ((Filter.tendsto_atTop.mp htop (y + 1)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨t₂, hyt₂, ht₂0, ht₂1⟩ :=
    ((Filter.tendsto_atBot.mp hbot (y - 1)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  rcases lt_or_ge t₁ t₂ with ht12 | ht21
  · have hcont' : ContinuousOn (fun x ↦ -f x) (Set.Icc t₁ t₂) :=
      (hcont.mono (Set.Icc_subset_Ioo ht₁0 ht₂1)).neg
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc ht12.le hcont'
      (show -y ∈ Set.Icc (-f t₁) (-f t₂) from ⟨by linarith, by linarith⟩)
    exact ⟨x, ⟨ht₁0.trans_le hx.1, hx.2.trans_lt ht₂1⟩, by linarith⟩
  · have hlt := hanti ⟨ht₂0, ht₂1⟩ ⟨ht₁0, ht₁1⟩
    by_cases heq : t₁ = t₂
    · subst heq; linarith
    · have := hlt (lt_of_le_of_ne ht21 (Ne.symm heq))
      linarith

/-- Image characterization for continuous strictly increasing `ψ'` on `interior (dom ψ)`. -/
lemma mem_image_deriv_interior {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ)
    {y : ℝ} (hlow : ∃ x₁ ∈ interior {z : ℝ | ψ z ≠ ⊤}, deriv (fun z ↦ (ψ z).toReal) x₁ ≤ y)
    (hhigh : ∃ x₂ ∈ interior {z : ℝ | ψ z ≠ ⊤}, y ≤ deriv (fun z ↦ (ψ z).toReal) x₂) :
    y ∈ (deriv (fun z ↦ (ψ z).toReal)) '' interior {z : ℝ | ψ z ≠ ⊤} := by
  obtain ⟨x₁, hx₁, h₁⟩ := hlow
  obtain ⟨x₂, hx₂, h₂⟩ := hhigh
  rcases le_or_gt x₁ x₂ with h12 | h21
  · have hsub : Set.Icc x₁ x₂ ⊆ interior {z : ℝ | ψ z ≠ ⊤} :=
      hψ.convex_interior_dom.ordConnected.out hx₁ hx₂
    have hcont := hψ.continuousOn_deriv_interior.mono hsub
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc h12 hcont ⟨h₁, h₂⟩
    exact ⟨x, hsub hx, hfx⟩
  · have := hψ.strictMonoOn_deriv_interior hx₂ hx₁ h21
    have heq : y = deriv (fun z ↦ (ψ z).toReal) x₁ := by linarith
    exact ⟨x₁, hx₁, heq.symm⟩

end GeneralMonotoneInverses

/-! ### Inverse Functions `phiInv` and `chiInv` for Cases 2, 3, and 4 -/

section PhiChiTheory

/-- $\varphi(x) = -\psi'(x)$ used in Cases 2 and 4. -/
def phiFun (ψ : ℝ → EReal) (x : ℝ) : ℝ := -deriv (fun z ↦ (ψ z).toReal) x

/-- Inverse $\varphi^{-1}$ of $\varphi = -\psi'$ on $(0, 1)$. -/
def phiInv (ψ : ℝ → EReal) (y : ℝ) : ℝ :=
  strictAntiInv (Set.Ioo (0 : ℝ) 1) (phiFun ψ) y

/-- $\chi(x) = \psi'(1 - x)$ used in Cases 3 and 4. -/
def chiFun (ψ : ℝ → EReal) (x : ℝ) : ℝ := deriv (fun z ↦ (ψ z).toReal) (1 - x)

/-- Inverse $\chi^{-1}$ of $\chi(x) = \psi'(1 - x)$ on $(0, 1)$. -/
def chiInv (ψ : ℝ → EReal) (y : ℝ) : ℝ :=
  strictAntiInv (Set.Ioo (0 : ℝ) 1) (chiFun ψ) y

lemma phiFun_def (ψ : ℝ → EReal) (x : ℝ) : phiFun ψ x = -deriv (fun z ↦ (ψ z).toReal) x := rfl
lemma phiInv_def (ψ : ℝ → EReal) (y : ℝ) :
    phiInv ψ y = strictAntiInv (Set.Ioo (0 : ℝ) 1) (phiFun ψ) y := rfl
lemma chiFun_def (ψ : ℝ → EReal) (x : ℝ) : chiFun ψ x = deriv (fun z ↦ (ψ z).toReal) (1 - x) := rfl
lemma chiInv_def (ψ : ℝ → EReal) (y : ℝ) :
    chiInv ψ y = strictAntiInv (Set.Ioo (0 : ℝ) 1) (chiFun ψ) y := rfl

section PhiChiAPI

variable {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ)
include hψ

theorem strictAntiOn_phiFun : StrictAntiOn (phiFun ψ) (Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [phiFun_def, phiFun_def]
  exact neg_lt_neg (hψ.strictMonoOn_deriv_interior (hψ.Ioo_subset_interior_dom hx)
    (hψ.Ioo_subset_interior_dom hy) hxy)

theorem continuousOn_phiFun : ContinuousOn (phiFun ψ) (Set.Ioo (0 : ℝ) 1) :=
  (hψ.continuousOn_deriv_interior.mono hψ.Ioo_subset_interior_dom).neg

theorem strictAntiOn_chiFun : StrictAntiOn (chiFun ψ) (Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [chiFun_def, chiFun_def]
  exact hψ.strictMonoOn_deriv_interior
    (hψ.Ioo_subset_interior_dom ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    (hψ.Ioo_subset_interior_dom ⟨by linarith [hx.2], by linarith [hx.1]⟩) (by linarith)

theorem continuousOn_chiFun : ContinuousOn (chiFun ψ) (Set.Ioo (0 : ℝ) 1) :=
  hψ.continuousOn_deriv_interior.comp (continuous_const.sub continuous_id).continuousOn
    fun _ hx ↦ hψ.Ioo_subset_interior_dom ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem strictAntiOn_phiInv : StrictAntiOn (phiInv ψ) (phiFun ψ '' Set.Ioo (0 : ℝ) 1) :=
  strictAntiOn_strictAntiInv (strictAntiOn_phiFun hψ)

theorem continuousOn_phiInv : ContinuousOn (phiInv ψ) (phiFun ψ '' Set.Ioo (0 : ℝ) 1) :=
  continuousOn_strictAntiInv_of_ordConnected ordConnected_Ioo (strictAntiOn_phiFun hψ)

theorem strictAntiOn_chiInv : StrictAntiOn (chiInv ψ) (chiFun ψ '' Set.Ioo (0 : ℝ) 1) :=
  strictAntiOn_strictAntiInv (strictAntiOn_chiFun hψ)

theorem continuousOn_chiInv : ContinuousOn (chiInv ψ) (chiFun ψ '' Set.Ioo (0 : ℝ) 1) :=
  continuousOn_strictAntiInv_of_ordConnected ordConnected_Ioo (strictAntiOn_chiFun hψ)

omit hψ in
lemma phiInv_mem_Ioo {y : ℝ} (hy : y ∈ phiFun ψ '' Set.Ioo (0 : ℝ) 1) :
    phiInv ψ y ∈ Set.Ioo (0 : ℝ) 1 :=
  strictAntiInv_mem hy

omit hψ in
lemma chiInv_mem_Ioo {y : ℝ} (hy : y ∈ chiFun ψ '' Set.Ioo (0 : ℝ) 1) :
    chiInv ψ y ∈ Set.Ioo (0 : ℝ) 1 :=
  strictAntiInv_mem hy

omit hψ in
lemma phiFun_phiInv {y : ℝ} (hy : y ∈ phiFun ψ '' Set.Ioo (0 : ℝ) 1) :
    phiFun ψ (phiInv ψ y) = y :=
  apply_strictAntiInv hy

omit hψ in
lemma chiFun_chiInv {y : ℝ} (hy : y ∈ chiFun ψ '' Set.Ioo (0 : ℝ) 1) :
    chiFun ψ (chiInv ψ y) = y :=
  apply_strictAntiInv hy

lemma phiInv_le_iff {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ phiFun ψ '' Set.Ioo (0 : ℝ) 1) :
    phiInv ψ y ≤ x ↔ phiFun ψ x ≤ y :=
  strictAntiInv_le_iff (strictAntiOn_phiFun hψ) hx hy

lemma le_phiInv_iff {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ phiFun ψ '' Set.Ioo (0 : ℝ) 1) :
    x ≤ phiInv ψ y ↔ y ≤ phiFun ψ x :=
  le_strictAntiInv_iff (strictAntiOn_phiFun hψ) hx hy

lemma chiInv_le_iff {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ chiFun ψ '' Set.Ioo (0 : ℝ) 1) :
    chiInv ψ y ≤ x ↔ chiFun ψ x ≤ y :=
  strictAntiInv_le_iff (strictAntiOn_chiFun hψ) hx hy

lemma le_chiInv_iff {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ chiFun ψ '' Set.Ioo (0 : ℝ) 1) :
    x ≤ chiInv ψ y ↔ y ≤ chiFun ψ x :=
  le_strictAntiInv_iff (strictAntiOn_chiFun hψ) hx hy

omit hψ in
private lemma tendsto_one_sub_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[>] 0) (𝓝[<] 1) := by
  rw [tendsto_nhdsWithin_iff]
  have hc : ContinuousAt (fun x : ℝ ↦ 1 - x) 0 := (continuous_const.sub continuous_id).continuousAt
  have ht : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨ht, eventually_nhdsWithin_of_forall fun x hx ↦
    show 1 - x < 1 by linarith [Set.mem_Ioi.mp hx]⟩

omit hψ in
private lemma tendsto_one_sub_nhdsLT_one :
    Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  have hc : ContinuousAt (fun x : ℝ ↦ 1 - x) 1 := (continuous_const.sub continuous_id).continuousAt
  have ht : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝 0) := by
    simpa only [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨ht, eventually_nhdsWithin_of_forall fun x hx ↦
    show 0 < 1 - x by linarith [Set.mem_Iio.mp hx]⟩

/-- For Case 2 ($0 \notin \mathrm{int}\,\mathrm{dom}\,\psi$ and
$1 \in \mathrm{int}\,\mathrm{dom}\,\psi$), any $y > -\psi'(1)$ lies in $\varphi((0, 1))$. -/
theorem mem_image_phiFun_of_gt (h0 : (0 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤})
    (h1 : (1 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤}) {y : ℝ}
    (hy : -deriv (fun z ↦ (ψ z).toReal) 1 < y) :
    y ∈ phiFun ψ '' Set.Ioo (0 : ℝ) 1 := by
  have hblow : Tendsto (phiFun ψ) (𝓝[>] 0) atTop := by
    change Tendsto (fun x ↦ -deriv (fun z ↦ (ψ z).toReal) x) (𝓝[>] 0) atTop
    exact tendsto_neg_atTop_iff.mpr (tendsto_deriv_nhdsGT_zero_atBot hψ h0)
  obtain ⟨t, hyt, ht0, ht1⟩ :=
    ((Filter.tendsto_atTop.mp hblow (y + 1)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hlim1 : Tendsto (phiFun ψ) (𝓝[<] 1) (𝓝 (-deriv (fun z ↦ (ψ z).toReal) 1)) :=
    (tendsto_deriv_nhdsLT_one_of_mem_interior hψ h1).neg
  obtain ⟨s, hsy, hs, hs1⟩ :=
    ((hlim1.eventually (Iio_mem_nhds hy)).and (Ioo_mem_nhdsLT (by linarith : t < 1))).exists
  have hcont : ContinuousOn (fun x ↦ -phiFun ψ x) (Set.Icc t s) :=
    ((continuousOn_phiFun hψ).mono (Set.Icc_subset_Ioo ht0 hs1)).neg
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hs.le hcont
    (show -y ∈ Set.Icc (-phiFun ψ t) (-phiFun ψ s) from ⟨by linarith, by linarith⟩)
  exact ⟨x, ⟨ht0.trans_le hx.1, hx.2.trans_lt hs1⟩, by linarith⟩

/-- For Case 3 ($0 \in \mathrm{int}\,\mathrm{dom}\,\psi$ and
$1 \notin \mathrm{int}\,\mathrm{dom}\,\psi$), any $y > \psi'(0)$ lies in $\chi((0, 1))$. -/
theorem mem_image_chiFun_of_gt (h0 : (0 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (h1 : (1 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤}) {y : ℝ}
    (hy : deriv (fun z ↦ (ψ z).toReal) 0 < y) :
    y ∈ chiFun ψ '' Set.Ioo (0 : ℝ) 1 := by
  have hblow : Tendsto (chiFun ψ) (𝓝[>] 0) atTop :=
    (tendsto_deriv_nhdsLT_one_atTop hψ h1).comp tendsto_one_sub_nhdsGT_zero
  obtain ⟨t, hyt, ht0, ht1⟩ :=
    ((Filter.tendsto_atTop.mp hblow (y + 1)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hlim0 : Tendsto (chiFun ψ) (𝓝[<] 1) (𝓝 (deriv (fun z ↦ (ψ z).toReal) 0)) :=
    (tendsto_deriv_nhdsGT_zero_of_mem_interior hψ h0).comp tendsto_one_sub_nhdsLT_one
  obtain ⟨s, hsy, hs, hs1⟩ :=
    ((hlim0.eventually (Iio_mem_nhds hy)).and (Ioo_mem_nhdsLT (by linarith : t < 1))).exists
  have hcont : ContinuousOn (fun x ↦ -chiFun ψ x) (Set.Icc t s) :=
    ((continuousOn_chiFun hψ).mono (Set.Icc_subset_Ioo ht0 hs1)).neg
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hs.le hcont
    (show -y ∈ Set.Icc (-chiFun ψ t) (-chiFun ψ s) from ⟨by linarith, by linarith⟩)
  exact ⟨x, ⟨ht0.trans_le hx.1, hx.2.trans_lt hs1⟩, by linarith⟩

/-- For Case 4 ($0, 1 \notin \mathrm{int}\,\mathrm{dom}\,\psi$), every $y \in \mathbb{R}$
lies in $\varphi((0, 1))$. -/
theorem mem_image_phiFun_of_case4 (h4 : IsCase4 ψ) (y : ℝ) :
    y ∈ phiFun ψ '' Set.Ioo (0 : ℝ) 1 := by
  have htop : Tendsto (phiFun ψ) (𝓝[>] 0) atTop := by
    change Tendsto (fun x ↦ -deriv (fun z ↦ (ψ z).toReal) x) (𝓝[>] 0) atTop
    exact tendsto_neg_atTop_iff.mpr (tendsto_deriv_nhdsGT_zero_atBot hψ h4.1)
  have hbot : Tendsto (phiFun ψ) (𝓝[<] 1) atBot := by
    change Tendsto (fun x ↦ -deriv (fun z ↦ (ψ z).toReal) x) (𝓝[<] 1) atBot
    exact tendsto_neg_atBot_iff.mpr (tendsto_deriv_nhdsLT_one_atTop hψ h4.2)
  exact image_Ioo_eq_univ_of_strictAntiOn (continuousOn_phiFun hψ) (strictAntiOn_phiFun hψ)
    htop hbot y

/-- For Case 4 ($0, 1 \notin \mathrm{int}\,\mathrm{dom}\,\psi$), every $y \in \mathbb{R}$
lies in $\chi((0, 1))$. -/
theorem mem_image_chiFun_of_case4 (h4 : IsCase4 ψ) (y : ℝ) :
    y ∈ chiFun ψ '' Set.Ioo (0 : ℝ) 1 :=
  image_Ioo_eq_univ_of_strictAntiOn (continuousOn_chiFun hψ) (strictAntiOn_chiFun hψ)
    ((tendsto_deriv_nhdsLT_one_atTop hψ h4.2).comp tendsto_one_sub_nhdsGT_zero)
    ((tendsto_deriv_nhdsGT_zero_atBot hψ h4.1).comp tendsto_one_sub_nhdsLT_one) y

end PhiChiAPI

end PhiChiTheory

end Papers.arxiv_2607_11626
