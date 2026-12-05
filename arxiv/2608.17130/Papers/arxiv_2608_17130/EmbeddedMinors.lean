module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Pomeranz, "Caged Retractions of
   Polymatroids", arXiv:2608.17130, https://arxiv.org/abs/2608.17130. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17130.Cryptomorphism

import Mathlib.Data.Fin.VecNotation

/-!
# Embedded Minors of Discrete Polymatroids

This module formalizes Section 2.2 of Ari Pomeranz, *Caged Retractions of Polymatroids*
(`arXiv:2608.17130`): coordinatewise extrema (`maxVec`, `minVec`), effective independence and
coindependence, contraction, deletion, and translation of M-convex sets, minimal-cage formulas, and
reflexivity/transitivity of embedded minors.

## Main declarations

- `maxVec`, `minVec`, `le_maxVec`, `minVec_le`, `exists_mem_eq_maxVec`, `exists_mem_eq_minVec`,
  `isCaged_iff_maxVec_le`.
- `IsEffIndep`, `IsEffCoindep`, `contractMConvex`, `deleteMConvex`, `IsValidTrans`,
  `translateMConvex`.
- `isMConvexSet_contractMConvex`, `isMConvexSet_deleteMConvex`, `isMConvexSet_translateMConvex`,
  `maxVec_deleteMConvex`, `maxVec_translateMConvex`, `minVec_translateMConvex`,
  `minVec_contractMConvex`, `example_contraction_cage`.
- `contractMConvex_add`, `deleteMConvex_add`, `translateMConvex_add`,
  `deleteMConvex_translateMConvex`, `contractMConvex_translateMConvex`.
- `EmbeddedMinor`, `EmbeddedMinor.embed`, `EmbeddedMinor.embed_injective`, `IsEmbeddedMinor`,
  `IsEmbeddedMinor.refl`, `IsEmbeddedMinor.trans`.

## Source correspondence

In `Caged_Retraction.tex` (`arXiv:2608.17130`):
- `\label{def:embedded_minor}`: `maxVec`, `minVec`, `IsEffIndep`, `IsEffCoindep`,
  `contractMConvex`, `deleteMConvex`, `IsValidTrans`, `translateMConvex`, `EmbeddedMinor`,
  `EmbeddedMinor.embed`, `EmbeddedMinor.embed_injective`, `IsEmbeddedMinor`,
  `isMConvexSet_contractMConvex`, `isMConvexSet_deleteMConvex`, `isMConvexSet_translateMConvex`,
  `contractMConvex_add`, `deleteMConvex_add`, `translateMConvex_add`,
  `deleteMConvex_translateMConvex`, `contractMConvex_translateMConvex`,
  `IsEmbeddedMinor.refl`, `IsEmbeddedMinor.trans`.
- `\label{remark:embedded_minor_cage}` & Example 2.10: `maxVec_deleteMConvex`,
  `maxVec_translateMConvex`, `minVec_translateMConvex`, `minVec_contractMConvex`,
  `example_contraction_cage`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_17130

public section

open Set Function

section EmbeddedMinors

/-- Coordinatewise maximum vector $\delta_J^+$ (minimal cage of `J`):
$(\delta_J^+)_i = \sup_{\alpha \in J} \alpha_i$. -/
noncomputable def maxVec {n : ℕ} (J : Set (Fin n → ℕ)) (i : Fin n) : ℕ :=
  sSup ((fun α : Fin n → ℕ ↦ α i) '' J)

lemma maxVec_def {n : ℕ} (J : Set (Fin n → ℕ)) (i : Fin n) :
    maxVec J i = sSup ((fun α : Fin n → ℕ ↦ α i) '' J) := by rfl

/-- Coordinatewise minimum vector $\delta_J^-$:
$(\delta_J^-)_i = \inf_{\alpha \in J} \alpha_i$. -/
noncomputable def minVec {n : ℕ} (J : Set (Fin n → ℕ)) (i : Fin n) : ℕ :=
  sInf ((fun α : Fin n → ℕ ↦ α i) '' J)

lemma minVec_def {n : ℕ} (J : Set (Fin n → ℕ)) (i : Fin n) :
    minVec J i = sInf ((fun α : Fin n → ℕ ↦ α i) '' J) := by rfl

lemma maxVec_eq_sup' {n : ℕ} {J : Set (Fin n → ℕ)} (hne : J.Nonempty) (hfin : J.Finite)
    (i : Fin n) :
    maxVec J i = hfin.toFinset.sup' (hfin.toFinset_nonempty.mpr hne) (fun α ↦ α i) := by
  have hne' := hfin.toFinset_nonempty.mpr hne
  have hbdd : BddAbove ((fun α : Fin n → ℕ ↦ α i) '' J) := (hfin.image _).bddAbove
  refine le_antisymm ?_ ?_
  · rw [maxVec_def]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨α, hα, rfl⟩
    exact Finset.le_sup' (fun β : Fin n → ℕ ↦ β i) (hfin.mem_toFinset.mpr hα)
  · obtain ⟨α, hα, hαeq⟩ := hfin.toFinset.exists_mem_eq_sup' hne' (fun β : Fin n → ℕ ↦ β i)
    rw [maxVec_def]
    exact le_csSup hbdd ⟨α, hfin.mem_toFinset.mp hα, hαeq.symm⟩

lemma minVec_eq_inf' {n : ℕ} {J : Set (Fin n → ℕ)} (hne : J.Nonempty) (hfin : J.Finite)
    (i : Fin n) :
    minVec J i = hfin.toFinset.inf' (hfin.toFinset_nonempty.mpr hne) (fun α ↦ α i) := by
  have hne' := hfin.toFinset_nonempty.mpr hne
  refine le_antisymm ?_ ?_
  · obtain ⟨α, hα, hαeq⟩ := hfin.toFinset.exists_mem_eq_inf' hne' (fun β : Fin n → ℕ ↦ β i)
    rw [minVec_def]
    exact Nat.sInf_le ⟨α, hfin.mem_toFinset.mp hα, hαeq.symm⟩
  · rw [minVec_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨α, hα, rfl⟩
    exact Finset.inf'_le (fun β : Fin n → ℕ ↦ β i) (hfin.mem_toFinset.mpr hα)

lemma le_maxVec {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) {α : Fin n → ℕ}
    (hα : α ∈ J) : α ≤ maxVec J := fun i ↦ by
  rw [maxVec_eq_sup' hJ.nonempty hJ.finite i]
  exact Finset.le_sup' (fun β : Fin n → ℕ ↦ β i) (hJ.finite.mem_toFinset.mpr hα)

lemma minVec_le {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) {α : Fin n → ℕ}
    (hα : α ∈ J) : minVec J ≤ α := fun i ↦ by
  rw [minVec_eq_inf' hJ.nonempty hJ.finite i]
  exact Finset.inf'_le (fun β : Fin n → ℕ ↦ β i) (hJ.finite.mem_toFinset.mpr hα)

lemma exists_mem_eq_maxVec {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) (i : Fin n) :
    ∃ α ∈ J, α i = maxVec J i := by
  have hfin := hJ.finite
  rw [maxVec_eq_sup' hJ.nonempty hfin i]
  obtain ⟨α, hα, hαeq⟩ := hfin.toFinset.exists_mem_eq_sup'
    (hfin.toFinset_nonempty.mpr hJ.nonempty) (fun β : Fin n → ℕ ↦ β i)
  exact ⟨α, hfin.mem_toFinset.mp hα, hαeq.symm⟩

lemma exists_mem_eq_minVec {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) (i : Fin n) :
    ∃ α ∈ J, α i = minVec J i := by
  have hfin := hJ.finite
  rw [minVec_eq_inf' hJ.nonempty hfin i]
  obtain ⟨α, hα, hαeq⟩ := hfin.toFinset.exists_mem_eq_inf'
    (hfin.toFinset_nonempty.mpr hJ.nonempty) (fun β : Fin n → ℕ ↦ β i)
  exact ⟨α, hfin.mem_toFinset.mp hα, hαeq.symm⟩

lemma minVec_le_maxVec {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) :
    minVec J ≤ maxVec J := by
  obtain ⟨α, hα⟩ := hJ.nonempty
  exact (minVec_le hJ hα).trans (le_maxVec hJ hα)

lemma maxVec_eq_rankOfMConvex_singleton {n : ℕ} {J : Set (Fin n → ℕ)} (i : Fin n) :
    maxVec J i = rankOfMConvex J {i} := by
  rw [maxVec_def, rankOfMConvex_def]
  simp only [vecSum_singleton]

/-- `maxVec J` is the minimal cage of an M-convex set `J`: `IsCaged κ J ↔ maxVec J ≤ κ`. -/
theorem isCaged_iff_maxVec_le {n : ℕ} {κ : Fin n → ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) :
    IsCaged κ J ↔ maxVec J ≤ κ := by
  rw [isCaged_def]
  refine ⟨fun h i ↦ ?_, fun h α hα ↦ (le_maxVec hJ hα).trans h⟩
  obtain ⟨α, hα, hαi⟩ := exists_mem_eq_maxVec hJ i
  exact hαi ▸ h α hα i

/-- A vector $\mu \in \mathbb{N}^n$ is *effectively independent* in `J` if there exists
$\alpha \in J$ with $\mu + \delta_J^- \le \alpha$. -/
def IsEffIndep {n : ℕ} (J : Set (Fin n → ℕ)) (μ : Fin n → ℕ) : Prop :=
  ∃ α ∈ J, μ + minVec J ≤ α

lemma isEffIndep_def {n : ℕ} (J : Set (Fin n → ℕ)) (μ : Fin n → ℕ) :
    IsEffIndep J μ ↔ ∃ α ∈ J, μ + minVec J ≤ α := Iff.rfl

/-- A vector $\nu \in \mathbb{N}^n$ is *effectively coindependent* in `J` if there exists
$\alpha \in J$ with $\alpha + \nu \le \delta_J^+$. -/
def IsEffCoindep {n : ℕ} (J : Set (Fin n → ℕ)) (ν : Fin n → ℕ) : Prop :=
  ∃ α ∈ J, α + ν ≤ maxVec J

lemma isEffCoindep_def {n : ℕ} (J : Set (Fin n → ℕ)) (ν : Fin n → ℕ) :
    IsEffCoindep J ν ↔ ∃ α ∈ J, α + ν ≤ maxVec J := Iff.rfl

lemma add_le_maxVec_iff_int {n : ℕ} {J : Set (Fin n → ℕ)} {α ν : Fin n → ℕ} :
    α + ν ≤ maxVec J ↔ ∀ i : Fin n, (α i : ℤ) ≤ (maxVec J i : ℤ) - (ν i : ℤ) := by
  constructor <;> intro h i <;> have hi := h i <;> simp only [Pi.add_apply] at hi ⊢ <;> omega

/-- **Definition 2.8 (Contraction)**: $J / \mu = \{\alpha - \mu \mid \alpha \in J,\,
\mu + \delta_J^- \le \alpha\}$. -/
def contractMConvex {n : ℕ} (J : Set (Fin n → ℕ)) (μ : Fin n → ℕ) : Set (Fin n → ℕ) :=
  {β | ∃ α ∈ J, μ + minVec J ≤ α ∧ β = α - μ}

lemma contractMConvex_def {n : ℕ} (J : Set (Fin n → ℕ)) (μ : Fin n → ℕ) :
    contractMConvex J μ = {β | ∃ α ∈ J, μ + minVec J ≤ α ∧ β = α - μ} := by rfl

@[simp] lemma mem_contractMConvex_iff {n : ℕ} {J : Set (Fin n → ℕ)} {μ β : Fin n → ℕ} :
    β ∈ contractMConvex J μ ↔ ∃ α ∈ J, μ + minVec J ≤ α ∧ β = α - μ := Iff.rfl

/-- **Definition 2.8 (Deletion)**: $J \setminus \nu = \{\alpha \in J \mid
\alpha + \nu \le \delta_J^+\}$. -/
def deleteMConvex {n : ℕ} (J : Set (Fin n → ℕ)) (ν : Fin n → ℕ) : Set (Fin n → ℕ) :=
  {α ∈ J | α + ν ≤ maxVec J}

lemma deleteMConvex_def {n : ℕ} (J : Set (Fin n → ℕ)) (ν : Fin n → ℕ) :
    deleteMConvex J ν = {α ∈ J | α + ν ≤ maxVec J} := by rfl

@[simp] lemma mem_deleteMConvex_iff {n : ℕ} {J : Set (Fin n → ℕ)} {ν α : Fin n → ℕ} :
    α ∈ deleteMConvex J ν ↔ α ∈ J ∧ α + ν ≤ maxVec J := Iff.rfl

/-- Translation admissibility $\tau \ge -\delta_J^-$ ensuring $J + \tau \subseteq \mathbb{N}^n$. -/
def IsValidTrans {n : ℕ} (J : Set (Fin n → ℕ)) (τ : Fin n → ℤ) : Prop :=
  ∀ i : Fin n, -(minVec J i : ℤ) ≤ τ i

lemma isValidTrans_def {n : ℕ} (J : Set (Fin n → ℕ)) (τ : Fin n → ℤ) :
    IsValidTrans J τ ↔ ∀ i : Fin n, -(minVec J i : ℤ) ≤ τ i := Iff.rfl

/-- **Definition 2.8 (Translation)**: $J + \tau = \{\beta \in \mathbb{N}^n \mid
\exists \alpha \in J,\, \beta = \alpha + \tau \text{ in } \mathbb{Z}^n\}$. -/
def translateMConvex {n : ℕ} (J : Set (Fin n → ℕ)) (τ : Fin n → ℤ) : Set (Fin n → ℕ) :=
  {β | ∃ α ∈ J, ∀ i : Fin n, (β i : ℤ) = (α i : ℤ) + τ i}

lemma translateMConvex_def {n : ℕ} (J : Set (Fin n → ℕ)) (τ : Fin n → ℤ) :
    translateMConvex J τ = {β | ∃ α ∈ J, ∀ i : Fin n, (β i : ℤ) = (α i : ℤ) + τ i} := by rfl

@[simp] lemma mem_translateMConvex_iff {n : ℕ} {J : Set (Fin n → ℕ)} {τ : Fin n → ℤ}
    {β : Fin n → ℕ} :
    β ∈ translateMConvex J τ ↔ ∃ α ∈ J, ∀ i : Fin n, (β i : ℤ) = (α i : ℤ) + τ i := Iff.rfl

/-- Contraction preserves M-convexity whenever `μ` is effectively independent in `J`. -/
theorem isMConvexSet_contractMConvex {n : ℕ} {J : Set (Fin n → ℕ)} {μ : Fin n → ℕ}
    (hJ : IsMConvexSet J) (hμ : IsEffIndep J μ) :
    IsMConvexSet (contractMConvex J μ) := by
  obtain ⟨α₀, hα₀, hμ₀⟩ := hμ
  rw [isMConvexSet_iff_weakExchange]
  refine ⟨⟨α₀ - μ, α₀, hα₀, hμ₀, rfl⟩, (weakExchangeAxiom_def _).mpr ?_⟩
  rintro _ ⟨α, hα, hμα, rfl⟩ _ ⟨β, hβ, hμβ, rfl⟩ i hi
  have hαi : μ i ≤ α i := (Nat.le_add_right _ _).trans (hμα i)
  have hβi : μ i ≤ β i := (Nat.le_add_right _ _).trans (hμβ i)
  have hlt : α i < β i := by simp only [Pi.sub_apply] at hi; omega
  obtain ⟨j, hjlt, hα'J, _⟩ := hJ.exchange hα hβ hlt
  have hαj : μ j + minVec J j ≤ α j := hμα j
  have hβj : μ j + minVec J j ≤ β j := hμβ j
  have hij : i ≠ j := fun h ↦ by subst h; omega
  refine ⟨j, by simp only [Pi.sub_apply]; omega, elemExch α i j, hα'J, ?_, ?_⟩
  · intro k
    have hk := hμα k
    rw [elemExch_apply]
    by_cases hkj : k = j
    · subst hkj; have hki : k ≠ i := hij.symm
      simp only [hki, ↓reduceIte, add_zero]
      simp only [Pi.add_apply] at hβj ⊢; omega
    · by_cases hki : k = i
      · subst hki; simp only [hkj, ↓reduceIte]; simp only [Pi.add_apply] at hk ⊢; omega
      · simp only [hki, hkj, ↓reduceIte]; exact hk
  · ext k
    simp only [Pi.sub_apply, elemExch_apply]
    have hμk : μ k ≤ α k := (Nat.le_add_right _ _).trans (hμα k)
    by_cases hki : k = i
    · subst hki; simp only [hij, ↓reduceIte]; omega
    · by_cases hkj : k = j
      · subst hkj; simp only [hij.symm, ↓reduceIte]; omega
      · simp [hki, hkj]

/-- Deletion preserves M-convexity whenever `ν` is effectively coindependent in `J`. -/
theorem isMConvexSet_deleteMConvex {n : ℕ} {J : Set (Fin n → ℕ)} {ν : Fin n → ℕ}
    (hJ : IsMConvexSet J) (hν : IsEffCoindep J ν) :
    IsMConvexSet (deleteMConvex J ν) := by
  obtain ⟨α₀, hα₀, hν₀⟩ := hν
  rw [isMConvexSet_iff_weakExchange]
  refine ⟨⟨α₀, hα₀, hν₀⟩, (weakExchangeAxiom_def _).mpr ?_⟩
  rintro α ⟨hα, hνα⟩ β ⟨hβ, hνβ⟩ i hi
  obtain ⟨j, hjlt, hα'J, _⟩ := hJ.exchange hα hβ hi
  have hij : i ≠ j := fun h ↦ by subst h; omega
  refine ⟨j, hjlt, hα'J, fun k ↦ ?_⟩
  have hαk := hνα k; have hβk := hνβ k
  simp only [Pi.add_apply] at hαk hβk ⊢
  rw [elemExch_apply]
  by_cases hki : k = i
  · subst hki; simp only [hij, ↓reduceIte]; omega
  · by_cases hkj : k = j
    · subst hkj; simp only [hij.symm, ↓reduceIte]; omega
    · simp only [hki, hkj, ↓reduceIte]; omega

/-- Translation preserves M-convexity whenever `τ` is valid (`τ ≥ -δ_J^-`). -/
theorem isMConvexSet_translateMConvex {n : ℕ} {J : Set (Fin n → ℕ)} {τ : Fin n → ℤ}
    (hJ : IsMConvexSet J) (hτ : IsValidTrans J τ) :
    IsMConvexSet (translateMConvex J τ) := by
  obtain ⟨α₀, hα₀⟩ := hJ.nonempty
  have hne : (translateMConvex J τ).Nonempty := by
    refine ⟨fun i ↦ ((α₀ i : ℤ) + τ i).toNat, α₀, hα₀, fun i ↦ ?_⟩
    have hmin : minVec J i ≤ α₀ i := minVec_le hJ hα₀ i
    have hv : -(minVec J i : ℤ) ≤ τ i := hτ i
    exact Int.toNat_of_nonneg (by omega)
  rw [isMConvexSet_iff_weakExchange]
  refine ⟨hne, (weakExchangeAxiom_def _).mpr ?_⟩
  rintro β₁ ⟨α₁, hα₁, h1⟩ β₂ ⟨α₂, hα₂, h2⟩ i hi
  have hlt : α₁ i < α₂ i := by have := h1 i; have := h2 i; omega
  obtain ⟨j, hjlt, hα'J, _⟩ := hJ.exchange hα₁ hα₂ hlt
  have hij : i ≠ j := fun h ↦ by subst h; omega
  refine ⟨j, by have := h1 j; have := h2 j; omega, elemExch α₁ i j, hα'J, fun k ↦ ?_⟩
  have hk := h1 k; have hkj_val := h1 j; have h2j := h2 j
  rw [elemExch_apply, elemExch_apply]
  by_cases hki : k = i
  · subst hki; simp only [hij, ↓reduceIte]; omega
  · by_cases hkj : k = j
    · subst hkj; simp only [hij.symm, ↓reduceIte]; omega
    · simp only [hki, hkj, ↓reduceIte]; omega

/-- **Remark 2.9 (Deletion minimal cage)**: $\delta_{J \setminus \nu}^+ = \delta_J^+ - \nu$
whenever $\nu$ is effectively coindependent in $J$. -/
theorem maxVec_deleteMConvex {n : ℕ} {J : Set (Fin n → ℕ)} {ν : Fin n → ℕ}
    (hJ : IsMConvexSet J) (hν : IsEffCoindep J ν) :
    maxVec (deleteMConvex J ν) = maxVec J - ν := by
  have hD : IsMConvexSet (deleteMConvex J ν) := isMConvexSet_deleteMConvex hJ hν
  ext i
  obtain ⟨α₀, hα₀, hα₀_del⟩ := hν
  have hν_le : ν i ≤ maxVec J i := by
    have := hα₀_del i; simp only [Pi.add_apply] at this; omega
  refine le_antisymm ?_ ?_
  · obtain ⟨α, ⟨_, hα_le⟩, hαi⟩ := exists_mem_eq_maxVec hD i
    have := hα_le i; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega
  · obtain ⟨β, hβJ, hβi⟩ := exists_mem_eq_maxVec hJ i
    let Dfin := hD.finite.toFinset
    have hDne : Dfin.Nonempty := hD.finite.toFinset_nonempty.mpr hD.nonempty
    obtain ⟨α, hαDfin, hαmax⟩ :=
      Dfin.exists_max_image (fun γ : Fin n → ℕ ↦ γ i) hDne
    have hαD : α ∈ deleteMConvex J ν := hD.finite.mem_toFinset.mp hαDfin
    have hαi_eq : α i = maxVec (deleteMConvex J ν) i := by
      refine le_antisymm (le_maxVec hD hαD i) ?_
      obtain ⟨γ, hγD, hγi⟩ := exists_mem_eq_maxVec hD i
      exact hγi ▸ hαmax γ (hD.finite.mem_toFinset.mpr hγD)
    by_contra! hlt
    simp only [Pi.sub_apply] at hlt
    have hαi_lt : α i < β i := by omega
    obtain ⟨j, hjlt, hα'J, _⟩ := hJ.exchange hαD.1 hβJ hαi_lt
    have hij : i ≠ j := fun h ↦ by subst h; omega
    have hα'D : elemExch α i j ∈ deleteMConvex J ν := by
      refine ⟨hα'J, fun k ↦ ?_⟩
      have hk := hαD.2 k
      simp only [Pi.add_apply] at hk ⊢
      rw [elemExch_apply]
      by_cases hki : k = i
      · subst hki; simp only [hij, ↓reduceIte]; omega
      · by_cases hkj : k = j
        · subst hkj; simp only [hij.symm, ↓reduceIte]; omega
        · simp only [hki, hkj, ↓reduceIte]; omega
    have hle := hαmax (elemExch α i j) (hD.finite.mem_toFinset.mpr hα'D)
    rw [elemExch_apply_left α hij] at hle
    omega

/-- **Remark 2.9 (Translation minimal cage)**:
$(\delta_{J + \tau}^+)_i = (\delta_J^+)_i + \tau_i$ in $\mathbb{Z}$. -/
theorem maxVec_translateMConvex {n : ℕ} {J : Set (Fin n → ℕ)} {τ : Fin n → ℤ}
    (hJ : IsMConvexSet J) (hτ : IsValidTrans J τ) (i : Fin n) :
    (maxVec (translateMConvex J τ) i : ℤ) = (maxVec J i : ℤ) + τ i := by
  have hT := isMConvexSet_translateMConvex hJ hτ
  obtain ⟨β, ⟨α, hαJ, hαβ⟩, hβi⟩ := exists_mem_eq_maxVec hT i
  obtain ⟨γ, hγJ, hγi⟩ := exists_mem_eq_maxVec hJ i
  have hle1 : (maxVec (translateMConvex J τ) i : ℤ) ≤ (maxVec J i : ℤ) + τ i := by
    have h1 : α i ≤ maxVec J i := le_maxVec hJ hαJ i
    have h2 := hαβ i
    omega
  have hγT : (fun k ↦ ((γ k : ℤ) + τ k).toNat) ∈ translateMConvex J τ :=
    ⟨γ, hγJ, fun k ↦ Int.toNat_of_nonneg (by
      have hmin : minVec J k ≤ γ k := minVec_le hJ hγJ k
      have hk := hτ k
      omega)⟩
  have hle2 : (maxVec J i : ℤ) + τ i ≤ (maxVec (translateMConvex J τ) i : ℤ) := by
    have h1 : ((γ i : ℤ) + τ i).toNat ≤ maxVec (translateMConvex J τ) i := le_maxVec hT hγT i
    have h2 : (((γ i : ℤ) + τ i).toNat : ℤ) = (γ i : ℤ) + τ i :=
      Int.toNat_of_nonneg (by
        have hmin : minVec J i ≤ γ i := minVec_le hJ hγJ i
        have hi := hτ i
        omega)
    omega
  omega

/-- Minimal coordinate under translation:
$(\delta_{J + \tau}^-)_i = (\delta_J^-)_i + \tau_i$ in $\mathbb{Z}$. -/
theorem minVec_translateMConvex {n : ℕ} {J : Set (Fin n → ℕ)} {τ : Fin n → ℤ}
    (hJ : IsMConvexSet J) (hτ : IsValidTrans J τ) (i : Fin n) :
    (minVec (translateMConvex J τ) i : ℤ) = (minVec J i : ℤ) + τ i := by
  have hT := isMConvexSet_translateMConvex hJ hτ
  obtain ⟨β, ⟨α, hαJ, hαβ⟩, hβi⟩ := exists_mem_eq_minVec hT i
  obtain ⟨γ, hγJ, hγi⟩ := exists_mem_eq_minVec hJ i
  have hle1 : (minVec J i : ℤ) + τ i ≤ (minVec (translateMConvex J τ) i : ℤ) := by
    have h1 : minVec J i ≤ α i := minVec_le hJ hαJ i
    have h2 := hαβ i
    omega
  have hγT : (fun k ↦ ((γ k : ℤ) + τ k).toNat) ∈ translateMConvex J τ :=
    ⟨γ, hγJ, fun k ↦ Int.toNat_of_nonneg (by
      have hmin : minVec J k ≤ γ k := minVec_le hJ hγJ k
      have hk := hτ k
      omega)⟩
  have hle2 : (minVec (translateMConvex J τ) i : ℤ) ≤ (minVec J i : ℤ) + τ i := by
    have h1 : minVec (translateMConvex J τ) i ≤ ((γ i : ℤ) + τ i).toNat := minVec_le hT hγT i
    have h2 : (((γ i : ℤ) + τ i).toNat : ℤ) = (γ i : ℤ) + τ i :=
      Int.toNat_of_nonneg (by
        have hmin : minVec J i ≤ γ i := minVec_le hJ hγJ i
        have hi := hτ i
        omega)
    omega
  omega

/-- Minimal coordinate under contraction: $\delta_{J / \mu}^- = \delta_J^-$ whenever $\mu$ is
effectively independent in $J$. -/
theorem minVec_contractMConvex {n : ℕ} {J : Set (Fin n → ℕ)} {μ : Fin n → ℕ}
    (hJ : IsMConvexSet J) (hμ : IsEffIndep J μ) :
    minVec (contractMConvex J μ) = minVec J := by
  have hC := isMConvexSet_contractMConvex hJ hμ
  ext i
  refine le_antisymm ?_ ?_
  · obtain ⟨β, hβJ, hβi⟩ := exists_mem_eq_minVec hJ i
    let Cfin := hC.finite.toFinset
    have hCne : Cfin.Nonempty := hC.finite.toFinset_nonempty.mpr hC.nonempty
    obtain ⟨γ, hγCfin, hγmin⟩ :=
      Cfin.exists_min_image (fun x : Fin n → ℕ ↦ x i) hCne
    obtain ⟨α, hαJ, hμα, rfl⟩ := hC.finite.mem_toFinset.mp hγCfin
    have hαi_eq : (α - μ) i = minVec (contractMConvex J μ) i := by
      refine le_antisymm ?_ (minVec_le hC ⟨α, hαJ, hμα, rfl⟩ i)
      obtain ⟨δ, hδC, hδi⟩ := exists_mem_eq_minVec hC i
      exact hδi ▸ hγmin δ (hC.finite.mem_toFinset.mpr hδC)
    by_contra! hlt
    simp only [Pi.sub_apply] at hαi_eq
    have hβi_lt : β i < α i := by omega
    obtain ⟨j, hjlt, _, hα'J⟩ := hJ.exchange hβJ hαJ hβi_lt
    have hij : i ≠ j := fun h ↦ by subst h; omega
    have hα'C : elemExch α j i - μ ∈ contractMConvex J μ := by
      refine ⟨elemExch α j i, hα'J, fun k ↦ ?_, rfl⟩
      have hk := hμα k
      simp only [Pi.add_apply] at hk ⊢
      rw [elemExch_apply]
      by_cases hki : k = i
      · subst hki; have hkj : k ≠ j := hij
        simp only [hkj, ↓reduceIte, add_zero]; omega
      · by_cases hkj : k = j
        · subst hkj; simp only [hij.symm, ↓reduceIte]; omega
        · simp only [hki, hkj, ↓reduceIte, add_zero, tsub_zero]; exact hk
    have hle := hγmin (elemExch α j i - μ) (hC.finite.mem_toFinset.mpr hα'C)
    simp only [Pi.sub_apply] at hle
    rw [elemExch_apply_right α hij.symm] at hle
    have hμi : μ i + minVec J i ≤ α i := hμα i
    omega
  · obtain ⟨γ, ⟨α, _, hμα, rfl⟩, hγi⟩ := exists_mem_eq_minVec hC i
    have := hμα i
    simp only [Pi.sub_apply, Pi.add_apply] at hγi this
    omega

/-- **Example 2.10**: for $J = \{(0, 2), (1, 1)\}$ and $\mu = e_1$, we have
$J / e_1 = \{(0, 1)\}$ and $\delta_{J / e_1}^+ = (0, 1) \ne (0, 2) = \delta_J^+ - e_1$. -/
theorem example_contraction_cage :
    let J : Set (Fin 2 → ℕ) := {![0, 2], ![1, 1]}
    let e₁ : Fin 2 → ℕ := ![1, 0]
    IsMConvexSet J ∧ contractMConvex J e₁ = {![0, 1]} ∧
      maxVec (contractMConvex J e₁) = ![0, 1] ∧ maxVec J - e₁ = ![0, 2] := by
  intro J e₁
  have hJ : IsMConvexSet J := by
    rw [isMConvexSet_iff_weakExchange]
    refine ⟨⟨![0, 2], by simp [J]⟩, (weakExchangeAxiom_def _).mpr ?_⟩
    rintro α (rfl | rfl) β (rfl | rfl) i hi
    · exact (lt_irrefl _ hi).elim
    · fin_cases i
      · refine ⟨1, by decide, Or.inr ?_⟩
        ext k; fin_cases k <;> simp
      · simp at hi
    · fin_cases i
      · simp at hi
      · refine ⟨0, by decide, Or.inl ?_⟩
        ext k; fin_cases k <;> simp
    · exact (lt_irrefl _ hi).elim
  have hmin : minVec J = ![0, 1] := by
    ext k
    have hle := fun α (hα : α ∈ J) ↦ minVec_le hJ hα k
    obtain ⟨α, hα, hαk⟩ := exists_mem_eq_minVec hJ k
    fin_cases k
    · have h0 := hle ![0, 2] (by simp [J]); simp at h0 ⊢; omega
    · have h1 := hle ![1, 1] (by simp [J])
      rcases hα with rfl | rfl <;> simp at h1 hαk ⊢ <;> omega
  have hmax : maxVec J = ![1, 2] := by
    ext k
    have hle := fun α (hα : α ∈ J) ↦ le_maxVec hJ hα k
    obtain ⟨α, hα, hαk⟩ := exists_mem_eq_maxVec hJ k
    fin_cases k
    · have h1 := hle ![1, 1] (by simp [J])
      rcases hα with rfl | rfl <;> simp at h1 hαk ⊢ <;> omega
    · have h2 := hle ![0, 2] (by simp [J])
      rcases hα with rfl | rfl <;> simp at h2 hαk ⊢ <;> omega
  have hcon : contractMConvex J e₁ = {![0, 1]} := by
    ext β
    simp only [mem_contractMConvex_iff, mem_singleton_iff, J, mem_insert_iff, hmin]
    constructor
    · rintro ⟨α, rfl | rfl, hle, rfl⟩
      · have h0 := hle 0; simp [e₁] at h0
      · ext k; fin_cases k <;> decide
    · rintro rfl
      refine ⟨![1, 1], Or.inr rfl, ?_, ?_⟩
      · intro k; fin_cases k <;> decide
      · ext k; fin_cases k <;> decide
  have hmax_con : maxVec (contractMConvex J e₁) = ![0, 1] := by
    rw [hcon]
    ext k
    rw [maxVec_def, Set.image_singleton, csSup_singleton]
  have hsub : maxVec J - e₁ = ![0, 2] := by
    rw [hmax]; ext k; fin_cases k <;> decide
  exact ⟨hJ, hcon, hmax_con, hsub⟩

/-- Contraction composition: `(J / μ₁) / μ₂ = J / (μ₁ + μ₂)` when `μ₁` is effectively independent
in `J`. -/
theorem contractMConvex_add {n : ℕ} {J : Set (Fin n → ℕ)} {μ₁ μ₂ : Fin n → ℕ}
    (hJ : IsMConvexSet J) (hμ₁ : IsEffIndep J μ₁) :
    contractMConvex (contractMConvex J μ₁) μ₂ = contractMConvex J (μ₁ + μ₂) := by
  have hmin : minVec (contractMConvex J μ₁) = minVec J := minVec_contractMConvex hJ hμ₁
  ext γ
  simp only [mem_contractMConvex_iff, hmin]
  constructor
  · rintro ⟨β, ⟨α, hα, hμα, rfl⟩, hμβ, rfl⟩
    refine ⟨α, hα, fun k ↦ ?_, ?_⟩
    · have h1 := hμα k; have h2 := hμβ k
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢; omega
    · ext k; simp only [Pi.sub_apply, Pi.add_apply]; omega
  · rintro ⟨α, hα, hμ, rfl⟩
    refine ⟨α - μ₁, ⟨α, hα, fun k ↦ ?_, rfl⟩, fun k ↦ ?_, ?_⟩
    · have h1 := hμ k; simp only [Pi.add_apply] at h1 ⊢; omega
    · have h1 := hμ k; simp only [Pi.add_apply, Pi.sub_apply] at h1 ⊢; omega
    · ext k; simp only [Pi.sub_apply, Pi.add_apply]; omega

/-- Deletion composition: `(J \ ν₁) \ ν₂ = J \ (ν₁ + ν₂)` when `ν₁` is effectively coindependent
in `J`. -/
theorem deleteMConvex_add {n : ℕ} {J : Set (Fin n → ℕ)} {ν₁ ν₂ : Fin n → ℕ}
    (hJ : IsMConvexSet J) (hν₁ : IsEffCoindep J ν₁) :
    deleteMConvex (deleteMConvex J ν₁) ν₂ = deleteMConvex J (ν₁ + ν₂) := by
  have hmax : maxVec (deleteMConvex J ν₁) = maxVec J - ν₁ := maxVec_deleteMConvex hJ hν₁
  obtain ⟨α₀, _, hα₀⟩ := hν₁
  ext α
  simp only [mem_deleteMConvex_iff, hmax]
  constructor
  · rintro ⟨⟨hαJ, h1⟩, h2⟩
    refine ⟨hαJ, fun k ↦ ?_⟩
    have ha := h1 k; have hb := h2 k; have hc := hα₀ k
    simp only [Pi.add_apply, Pi.sub_apply] at ha hb hc ⊢; omega
  · rintro ⟨hαJ, h⟩
    refine ⟨⟨hαJ, fun k ↦ ?_⟩, fun k ↦ ?_⟩
    · have hk := h k; simp only [Pi.add_apply] at hk ⊢; omega
    · have hk := h k; have hc := hα₀ k
      simp only [Pi.add_apply, Pi.sub_apply] at hk hc ⊢; omega

/-- Translation composition: `(J + τ₁) + τ₂ = J + (τ₁ + τ₂)`. -/
theorem translateMConvex_add {n : ℕ} {J : Set (Fin n → ℕ)} {τ₁ τ₂ : Fin n → ℤ}
    (hJ : IsMConvexSet J) (hτ₁ : IsValidTrans J τ₁) :
    translateMConvex (translateMConvex J τ₁) τ₂ = translateMConvex J (τ₁ + τ₂) := by
  ext γ
  simp only [mem_translateMConvex_iff]
  constructor
  · rintro ⟨β, ⟨α, hα, h1⟩, h2⟩
    exact ⟨α, hα, fun k ↦ by have := h1 k; have := h2 k; simp only [Pi.add_apply]; omega⟩
  · rintro ⟨α, hα, h⟩
    refine ⟨fun k ↦ ((α k : ℤ) + τ₁ k).toNat, ⟨α, hα, fun k ↦ ?_⟩, fun k ↦ ?_⟩
    · have hmin : minVec J k ≤ α k := minVec_le hJ hα k
      have htv : -(minVec J k : ℤ) ≤ τ₁ k := hτ₁ k
      exact Int.toNat_of_nonneg (by omega)
    · have hmin : minVec J k ≤ α k := minVec_le hJ hα k
      have htv : -(minVec J k : ℤ) ≤ τ₁ k := hτ₁ k
      have hnn : (((α k : ℤ) + τ₁ k).toNat : ℤ) = (α k : ℤ) + τ₁ k :=
        Int.toNat_of_nonneg (by omega)
      have hk := h k; simp only [Pi.add_apply] at hk
      rw [hk]; dsimp only; omega

/-- Translation and deletion commute: `(J + τ) \ ν = (J \ ν) + τ`. -/
theorem deleteMConvex_translateMConvex {n : ℕ} {J : Set (Fin n → ℕ)} {τ : Fin n → ℤ}
    {ν : Fin n → ℕ} (hJ : IsMConvexSet J) (hτ : IsValidTrans J τ) :
    deleteMConvex (translateMConvex J τ) ν = translateMConvex (deleteMConvex J ν) τ := by
  ext β
  simp only [mem_deleteMConvex_iff, mem_translateMConvex_iff]
  constructor
  · rintro ⟨⟨α, hαJ, hαβ⟩, hβν⟩
    refine ⟨α, ⟨hαJ, fun k ↦ ?_⟩, hαβ⟩
    have hm := maxVec_translateMConvex hJ hτ k
    have h1 := hαβ k; have h2 := hβν k
    simp only [Pi.add_apply] at h2 ⊢; omega
  · rintro ⟨α, ⟨hαJ, hαν⟩, hαβ⟩
    refine ⟨⟨α, hαJ, hαβ⟩, fun k ↦ ?_⟩
    have hm := maxVec_translateMConvex hJ hτ k
    have h1 := hαβ k; have h2 := hαν k
    simp only [Pi.add_apply] at h2 ⊢; omega

/-- Translation and contraction commute: `(J + τ) / μ = (J / μ) + τ`. -/
theorem contractMConvex_translateMConvex {n : ℕ} {J : Set (Fin n → ℕ)} {τ : Fin n → ℤ}
    {μ : Fin n → ℕ} (hJ : IsMConvexSet J) (hτ : IsValidTrans J τ) :
    contractMConvex (translateMConvex J τ) μ = translateMConvex (contractMConvex J μ) τ := by
  ext γ
  simp only [mem_contractMConvex_iff, mem_translateMConvex_iff]
  constructor
  · rintro ⟨β, ⟨α, hαJ, hαβ⟩, hμβ, rfl⟩
    have hμα : μ + minVec J ≤ α := fun k ↦ by
      have hm := minVec_translateMConvex hJ hτ k
      have h1 := hαβ k; have h2 := hμβ k
      simp only [Pi.add_apply] at h2 ⊢; omega
    refine ⟨α - μ, ⟨α, hαJ, hμα, rfl⟩, fun k ↦ ?_⟩
    have h1 := hαβ k; have h2 := hμβ k; have h3 := hμα k
    simp only [Pi.sub_apply, Pi.add_apply] at h2 h3 ⊢; omega
  · rintro ⟨δ, ⟨α, hαJ, hμα, rfl⟩, hδγ⟩
    let β : Fin n → ℕ := fun k ↦ ((α k : ℤ) + τ k).toNat
    have hβ_eq : ∀ k, (β k : ℤ) = (α k : ℤ) + τ k := fun k ↦ by
      have hmin : minVec J k ≤ α k := minVec_le hJ hαJ k
      have htv : -(minVec J k : ℤ) ≤ τ k := hτ k
      exact Int.toNat_of_nonneg (by omega)
    refine ⟨β, ⟨α, hαJ, hβ_eq⟩, fun k ↦ ?_, ?_⟩
    · have hm := minVec_translateMConvex hJ hτ k
      have h1 := hβ_eq k; have h2 := hμα k
      simp only [Pi.add_apply] at h2 ⊢; omega
    · ext k
      have h1 := hβ_eq k; have h2 := hδγ k; have h3 := hμα k
      simp only [Pi.sub_apply, Pi.add_apply] at h2 h3 ⊢; omega

/-- **Definition 2.8**: an embedded minor `K = (J \ ν) / μ + τ` of `J` equipped with its
contraction, deletion, and translation parameters and minor embedding `γ ↦ γ + μ - τ`. -/
structure EmbeddedMinor {n : ℕ} (J : Set (Fin n → ℕ)) where
  /-- Underlying M-convex set `K = (J \ ν) / μ + τ`. -/
  carrier : Set (Fin n → ℕ)
  /-- Contraction vector $\mu \in \mathbb{N}^n$. -/
  μ : Fin n → ℕ
  /-- Deletion vector $\nu \in \mathbb{N}^n$. -/
  ν : Fin n → ℕ
  /-- Translation vector $\tau \in \mathbb{Z}^n$. -/
  τ : Fin n → ℤ
  /-- Combined nonemptiness witness: $\exists \alpha \in J$,
  $\mu + \delta_{J \setminus \nu}^- \le \alpha$ and $\alpha + \nu \le \delta_J^+$. -/
  exists_witness : ∃ α ∈ J, μ + minVec (deleteMConvex J ν) ≤ α ∧ α + ν ≤ maxVec J
  /-- Admissibility of the translation vector: $\tau \ge -\delta_{(J \setminus \nu) / \mu}^-$. -/
  hτ : IsValidTrans (contractMConvex (deleteMConvex J ν) μ) τ
  /-- Realization equality $K = (J \setminus \nu) / μ + \tau$. -/
  carrier_eq : carrier = translateMConvex (contractMConvex (deleteMConvex J ν) μ) τ

namespace EmbeddedMinor

/-- Deletion witness extracted from `M.exists_witness`. -/
lemma isEffCoindep {n : ℕ} {J : Set (Fin n → ℕ)} (M : EmbeddedMinor J) :
    IsEffCoindep J M.ν :=
  let ⟨α, hα, _, hν⟩ := M.exists_witness
  ⟨α, hα, hν⟩

/-- Contraction witness on `J \ M.ν` extracted from `M.exists_witness`. -/
lemma isEffIndep_delete {n : ℕ} {J : Set (Fin n → ℕ)} (M : EmbeddedMinor J) :
    IsEffIndep (deleteMConvex J M.ν) M.μ :=
  let ⟨α, hα, hμ, hν⟩ := M.exists_witness
  ⟨α, ⟨hα, hν⟩, hμ⟩

/-- The underlying set of an embedded minor of an M-convex set is M-convex. -/
theorem isMConvexSet {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) (M : EmbeddedMinor J) :
    IsMConvexSet M.carrier := by
  rw [M.carrier_eq]
  exact isMConvexSet_translateMConvex
    (isMConvexSet_contractMConvex (isMConvexSet_deleteMConvex hJ M.isEffCoindep)
      M.isEffIndep_delete) M.hτ

/-- The canonical minor embedding $\iota_K \colon K \to J$ sending
$\gamma \mapsto \gamma + \mu - \tau$. -/
def embed {n : ℕ} {J : Set (Fin n → ℕ)} (M : EmbeddedMinor J) (γ : M.carrier) : J :=
  ⟨fun i ↦ ((γ.1 i : ℤ) + (M.μ i : ℤ) - M.τ i).toNat, by
    have hγ : γ.1 ∈ translateMConvex (contractMConvex (deleteMConvex J M.ν) M.μ) M.τ :=
      M.carrier_eq ▸ γ.2
    obtain ⟨β, ⟨α, ⟨hαJ, _⟩, hμα, rfl⟩, hβγ⟩ := hγ
    have heq : (fun i ↦ ((γ.1 i : ℤ) + (M.μ i : ℤ) - M.τ i).toNat) = α := by
      ext i
      have h1 := hβγ i; have h2 := hμα i
      simp only [Pi.sub_apply, Pi.add_apply] at h1 h2
      have h3 : (γ.1 i : ℤ) + (M.μ i : ℤ) - M.τ i = (α i : ℤ) := by omega
      rw [h3, Int.toNat_natCast]
    exact heq ▸ hαJ⟩

lemma embed_apply_int {n : ℕ} {J : Set (Fin n → ℕ)} (M : EmbeddedMinor J) (γ : M.carrier)
    (i : Fin n) : ((M.embed γ).1 i : ℤ) = (γ.1 i : ℤ) + (M.μ i : ℤ) - M.τ i := by
  have hγ : γ.1 ∈ translateMConvex (contractMConvex (deleteMConvex J M.ν) M.μ) M.τ :=
    M.carrier_eq ▸ γ.2
  obtain ⟨β, ⟨α, _, hμα, rfl⟩, hβγ⟩ := hγ
  have h1 := hβγ i; have h2 := hμα i
  simp only [Pi.sub_apply, Pi.add_apply] at h1 h2
  exact Int.toNat_of_nonneg (by omega)

/-- The minor embedding $\iota_K \colon K \to J$ is injective. -/
theorem embed_injective {n : ℕ} {J : Set (Fin n → ℕ)} (M : EmbeddedMinor J) :
    Injective M.embed := by
  intro γ₁ γ₂ h
  refine Subtype.ext <| funext fun i ↦ ?_
  have h1 := M.embed_apply_int γ₁ i
  have h2 := M.embed_apply_int γ₂ i
  have h3 := congrArg (fun x : J ↦ (x.1 i : ℤ)) h
  omega

end EmbeddedMinor

/-- `K` is an embedded minor of `J` if there exists `M : EmbeddedMinor J` with `M.carrier = K`. -/
def IsEmbeddedMinor {n : ℕ} (K J : Set (Fin n → ℕ)) : Prop :=
  Nonempty {M : EmbeddedMinor J // M.carrier = K}

lemma isEmbeddedMinor_def {n : ℕ} (K J : Set (Fin n → ℕ)) :
    IsEmbeddedMinor K J ↔ Nonempty {M : EmbeddedMinor J // M.carrier = K} := Iff.rfl

/-- Every M-convex set is an embedded minor of itself (`μ = 0, ν = 0, τ = 0`). -/
theorem IsEmbeddedMinor.refl {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) :
    IsEmbeddedMinor J J := by
  have hdel : deleteMConvex J 0 = J := by
    ext α; simp only [mem_deleteMConvex_iff, add_zero, and_iff_left_iff_imp]
    exact fun hα ↦ le_maxVec hJ hα
  have hcon : contractMConvex J 0 = J := by
    ext β; simp only [mem_contractMConvex_iff, zero_add]
    exact ⟨fun ⟨α, hα, _, hEq⟩ ↦ hEq ▸ hα, fun hβ ↦ ⟨β, hβ, minVec_le hJ hβ, rfl⟩⟩
  have htr : translateMConvex J 0 = J := by
    ext β; simp only [mem_translateMConvex_iff, Pi.zero_apply, add_zero, Int.ofNat_inj]
    exact ⟨fun ⟨α, hα, hEq⟩ ↦ (funext fun i ↦ (hEq i).symm) ▸ hα, fun hβ ↦ ⟨β, hβ, fun _ ↦ rfl⟩⟩
  obtain ⟨α₀, hα₀⟩ := hJ.nonempty
  refine ⟨⟨{
    carrier := J
    μ := 0
    ν := 0
    τ := 0
    exists_witness := ⟨α₀, hα₀, by simpa [hdel] using minVec_le hJ hα₀,
      by simpa using le_maxVec hJ hα₀⟩
    hτ := fun i ↦ by simp
    carrier_eq := by rw [hdel, hcon, htr] }, rfl⟩⟩

private lemma deleteMConvex_contractMConvex {n : ℕ} {J : Set (Fin n → ℕ)} {μ ν : Fin n → ℕ}
    (hJ : IsMConvexSet J) (hμ : IsEffIndep J μ)
    (hν : IsEffCoindep (contractMConvex J μ) ν) :
    ∃ (ν' μ' : Fin n → ℕ) (τ' : Fin n → ℤ),
      (∃ α ∈ J, μ' + minVec (deleteMConvex J ν') ≤ α ∧ α + ν' ≤ maxVec J) ∧
      IsValidTrans (contractMConvex (deleteMConvex J ν') μ') τ' ∧
      deleteMConvex (contractMConvex J μ) ν =
        translateMConvex (contractMConvex (deleteMConvex J ν') μ') τ' := by
  have hC : IsMConvexSet (contractMConvex J μ) := isMConvexSet_contractMConvex hJ hμ
  obtain ⟨γ₀, hγ₀C, hγ₀ν⟩ := hν
  have hC_bound : ∀ k, maxVec (contractMConvex J μ) k + μ k ≤ maxVec J k := fun k ↦ by
    obtain ⟨γ, ⟨α, hαJ, hμα, rfl⟩, hγk⟩ := exists_mem_eq_maxVec hC k
    have h1 : α k ≤ maxVec J k := le_maxVec hJ hαJ k
    have h2 := hμα k
    simp only [Pi.sub_apply, Pi.add_apply] at hγk h2; omega
  have hν_le_C : ∀ k, ν k ≤ maxVec (contractMConvex J μ) k := fun k ↦ by
    have h0 := hγ₀ν k; simp only [Pi.add_apply] at h0; omega
  let ν' : Fin n → ℕ := fun k ↦ maxVec J k + ν k - (maxVec (contractMConvex J μ) k + μ k)
  have hmem_J1 : ∀ α ∈ J, μ + minVec J ≤ α →
      (α - μ ∈ deleteMConvex (contractMConvex J μ) ν ↔ α ∈ deleteMConvex J ν') := by
    intro α hαJ hμα
    simp only [mem_deleteMConvex_iff, mem_contractMConvex_iff]
    refine ⟨fun ⟨_, hle⟩ ↦ ⟨hαJ, fun k ↦ ?_⟩, fun ⟨_, hle⟩ ↦ ⟨⟨α, hαJ, hμα, rfl⟩, fun k ↦ ?_⟩⟩
    · have h1 := hle k; have h2 := hμα k; have h3 := hC_bound k; have h4 := hν_le_C k
      simp only [Pi.add_apply, Pi.sub_apply, ν'] at h1 h2 ⊢; omega
    · have h1 := hle k; have h2 := hμα k; have h3 := hC_bound k; have h4 := hν_le_C k
      simp only [Pi.add_apply, Pi.sub_apply, ν'] at h1 h2 ⊢; omega
  obtain ⟨α₀, hα₀J, hμα₀, hγ₀eq⟩ := hγ₀C
  have hα₀_J1 : α₀ ∈ deleteMConvex J ν' :=
    (hmem_J1 α₀ hα₀J hμα₀).mp ⟨⟨α₀, hα₀J, hμα₀, rfl⟩, hγ₀eq ▸ hγ₀ν⟩
  have hJ1 : IsMConvexSet (deleteMConvex J ν') :=
    isMConvexSet_deleteMConvex hJ ⟨α₀, hα₀J, hα₀_J1.2⟩
  have hmin_le : minVec J ≤ minVec (deleteMConvex J ν') := fun k ↦ by
    obtain ⟨α, hαJ1, hαk⟩ := exists_mem_eq_minVec hJ1 k
    exact hαk ▸ minVec_le hJ hαJ1.1 k
  let d : Fin n → ℕ := fun k ↦ minVec (deleteMConvex J ν') k - minVec J k
  let μ' : Fin n → ℕ := fun k ↦ μ k - d k
  let τ' : Fin n → ℤ := fun k ↦ -(min (μ k) (d k) : ℤ)
  have hμ'_add : ∀ k, μ' k + minVec (deleteMConvex J ν') k =
      max (μ k + minVec J k) (minVec (deleteMConvex J ν') k) := fun k ↦ by
    have hmk : minVec J k ≤ minVec (deleteMConvex J ν') k := hmin_le k
    dsimp only [μ', d]; omega
  have hcond_iff : ∀ α ∈ deleteMConvex J ν',
      μ' + minVec (deleteMConvex J ν') ≤ α ↔ μ + minVec J ≤ α := fun α hαJ1 ↦ by
    constructor <;> intro h k <;> have hk := h k <;>
      have hmin1 : minVec (deleteMConvex J ν') k ≤ α k := minVec_le hJ1 hαJ1 k <;>
      have hmin0 := hmin_le k <;> have hadd := hμ'_add k <;>
      simp only [Pi.add_apply] at hk hadd ⊢ <;> omega
  have hα₀_wit : μ' + minVec (deleteMConvex J ν') ≤ α₀ :=
    (hcond_iff α₀ hα₀_J1).mpr hμα₀
  have hminC1 : minVec (contractMConvex (deleteMConvex J ν') μ') =
      minVec (deleteMConvex J ν') := minVec_contractMConvex hJ1 ⟨α₀, hα₀_J1, hα₀_wit⟩
  have hτ'_valid : IsValidTrans (contractMConvex (deleteMConvex J ν') μ') τ' := fun k ↦ by
    rw [hminC1]
    have := hmin_le k
    dsimp only [τ', d]; omega
  refine ⟨ν', μ', τ', ⟨α₀, hα₀J, hα₀_wit, hα₀_J1.2⟩, hτ'_valid, ?_⟩
  ext γ
  simp only [mem_translateMConvex_iff, mem_contractMConvex_iff]
  constructor
  · intro hγD
    obtain ⟨⟨α, hαJ, hμα, rfl⟩, hγν⟩ := hγD
    have hαJ1 : α ∈ deleteMConvex J ν' :=
      (hmem_J1 α hαJ hμα).mp ⟨⟨α, hαJ, hμα, rfl⟩, hγν⟩
    refine ⟨α - μ', ⟨α, hαJ1, (hcond_iff α hαJ1).mpr hμα, rfl⟩, fun k ↦ ?_⟩
    have h1 := hμα k; have h2 := hmin_le k
    have h3 : minVec (deleteMConvex J ν') k ≤ α k := minVec_le hJ1 hαJ1 k
    simp only [Pi.sub_apply, Pi.add_apply, μ', τ', d] at h1 ⊢; omega
  · rintro ⟨β, ⟨α, hαJ1, hμ'α, rfl⟩, hβγ⟩
    have hμα : μ + minVec J ≤ α := (hcond_iff α hαJ1).mp hμ'α
    have hγeq : γ = α - μ := by
      ext k
      have h1 := hβγ k; have h2 := hμα k; have h3 := hmin_le k
      have h4 : minVec (deleteMConvex J ν') k ≤ α k := minVec_le hJ1 hαJ1 k
      simp only [Pi.sub_apply, Pi.add_apply, μ', τ', d] at h1 h2 ⊢; omega
    exact hγeq ▸ (hmem_J1 α hαJ1.1 hμα).mpr hαJ1

/-- Transitivity of the embedded-minor relation on M-convex sets. -/
theorem IsEmbeddedMinor.trans {n : ℕ} {L K J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    (hLK : IsEmbeddedMinor L K) (hKJ : IsEmbeddedMinor K J) :
    IsEmbeddedMinor L J := by
  obtain ⟨⟨M₁, rfl⟩⟩ := hKJ
  obtain ⟨⟨M₂, rfl⟩⟩ := hLK
  have hJ1 : IsMConvexSet (deleteMConvex J M₁.ν) := isMConvexSet_deleteMConvex hJ M₁.isEffCoindep
  have hC1 : IsMConvexSet (contractMConvex (deleteMConvex J M₁.ν) M₁.μ) :=
    isMConvexSet_contractMConvex hJ1 M₁.isEffIndep_delete
  have hdel_tr : deleteMConvex M₁.carrier M₂.ν =
      translateMConvex (deleteMConvex (contractMConvex (deleteMConvex J M₁.ν) M₁.μ) M₂.ν)
        M₁.τ := by
    calc deleteMConvex M₁.carrier M₂.ν
        = deleteMConvex (translateMConvex (contractMConvex (deleteMConvex J M₁.ν) M₁.μ) M₁.τ)
            M₂.ν := congrArg (fun S ↦ deleteMConvex S M₂.ν) M₁.carrier_eq
      _ = translateMConvex (deleteMConvex (contractMConvex (deleteMConvex J M₁.ν) M₁.μ) M₂.ν)
            M₁.τ := deleteMConvex_translateMConvex hC1 M₁.hτ
  have hν₂_C1 : IsEffCoindep (contractMConvex (deleteMConvex J M₁.ν) M₁.μ) M₂.ν := by
    obtain ⟨β, hβM₁, hβν₂⟩ := M₂.isEffCoindep
    have hβ' : β ∈ translateMConvex
        (deleteMConvex (contractMConvex (deleteMConvex J M₁.ν) M₁.μ) M₂.ν) M₁.τ :=
      hdel_tr ▸ ⟨hβM₁, hβν₂⟩
    obtain ⟨α, hαD, _⟩ := hβ'
    exact ⟨α, hαD.1, hαD.2⟩
  obtain ⟨ν', μ', τ', hwit, hτ', hcomm⟩ :=
    deleteMConvex_contractMConvex hJ1 M₁.isEffIndep_delete hν₂_C1
  have hJ2 : IsMConvexSet (deleteMConvex (deleteMConvex J M₁.ν) ν') :=
    isMConvexSet_deleteMConvex hJ1 (let ⟨α, hα, _, hν⟩ := hwit; ⟨α, hα, hν⟩)
  have hμ'_eff : IsEffIndep (deleteMConvex (deleteMConvex J M₁.ν) ν') μ' :=
    let ⟨α, hα, hμ, hν⟩ := hwit; ⟨α, ⟨hα, hν⟩, hμ⟩
  have hC2 : IsMConvexSet (contractMConvex (deleteMConvex (deleteMConvex J M₁.ν) ν') μ') :=
    isMConvexSet_contractMConvex hJ2 hμ'_eff
  have hdel_eq : deleteMConvex (deleteMConvex J M₁.ν) ν' = deleteMConvex J (M₁.ν + ν') :=
    deleteMConvex_add hJ M₁.isEffCoindep
  have hτ'_add : IsValidTrans (contractMConvex (deleteMConvex (deleteMConvex J M₁.ν) ν') μ')
      (τ' + M₁.τ) := by
    intro k
    have hm := minVec_translateMConvex hC2 hτ' k
    have h1 : -(minVec (deleteMConvex (contractMConvex (deleteMConvex J M₁.ν) M₁.μ) M₂.ν) k : ℤ) ≤
        M₁.τ k := by
      have hle : minVec (contractMConvex (deleteMConvex J M₁.ν) M₁.μ) k ≤
          minVec (deleteMConvex (contractMConvex (deleteMConvex J M₁.ν) M₁.μ) M₂.ν) k := by
        obtain ⟨α, hα, hαk⟩ := exists_mem_eq_minVec (isMConvexSet_deleteMConvex hC1 hν₂_C1) k
        exact hαk ▸ minVec_le hC1 hα.1 k
      have := M₁.hτ k; omega
    rw [hcomm] at h1
    simp only [Pi.add_apply]; omega
  have hEff_J2 : IsEffIndep (deleteMConvex (deleteMConvex J M₁.ν) ν') (μ' + M₂.μ) := by
    obtain ⟨β, hβM₁, hμ₂β, hβν₂⟩ := M₂.exists_witness
    have hβ_con : β - M₂.μ ∈ contractMConvex (deleteMConvex M₁.carrier M₂.ν) M₂.μ :=
      ⟨β, ⟨hβM₁, hβν₂⟩, hμ₂β, rfl⟩
    rw [hdel_tr, hcomm, translateMConvex_add hC2 hτ',
      contractMConvex_translateMConvex hC2 hτ'_add,
      contractMConvex_add hJ2 hμ'_eff] at hβ_con
    obtain ⟨γ, ⟨α, hαJ2, hμα, rfl⟩, _⟩ := hβ_con
    exact ⟨α, hαJ2, hμα⟩
  have hT_eq : contractMConvex (deleteMConvex M₁.carrier M₂.ν) M₂.μ =
      translateMConvex (contractMConvex (deleteMConvex J (M₁.ν + ν')) (μ' + M₂.μ))
        (τ' + M₁.τ) := by
    rw [hdel_tr, hcomm, translateMConvex_add hC2 hτ',
      contractMConvex_translateMConvex hC2 hτ'_add,
      contractMConvex_add hJ2 hμ'_eff, hdel_eq]
  have hJ2' : IsMConvexSet (deleteMConvex J (M₁.ν + ν')) := hdel_eq ▸ hJ2
  have hEff_comb : IsEffIndep (deleteMConvex J (M₁.ν + ν')) (μ' + M₂.μ) := by
    simpa only [← hdel_eq] using hEff_J2
  have hCcomb := isMConvexSet_contractMConvex hJ2' hEff_comb
  have hτ'_add' : IsValidTrans (contractMConvex (deleteMConvex J (M₁.ν + ν')) (μ' + M₂.μ))
      (τ' + M₁.τ) := by
    have hmin1 : minVec (contractMConvex (deleteMConvex J (M₁.ν + ν')) (μ' + M₂.μ)) =
        minVec (deleteMConvex J (M₁.ν + ν')) := minVec_contractMConvex hJ2' hEff_comb
    have hmin2 : minVec (contractMConvex (deleteMConvex (deleteMConvex J M₁.ν) ν') μ') =
        minVec (deleteMConvex (deleteMConvex J M₁.ν) ν') := minVec_contractMConvex hJ2 hμ'_eff
    intro k
    have hk := hτ'_add k
    rwa [hmin1, ← hdel_eq, ← hmin2]
  have hM₂_eq : M₂.carrier =
      translateMConvex
        (contractMConvex (deleteMConvex J (M₁.ν + ν')) (μ' + M₂.μ))
        ((τ' + M₁.τ) + M₂.τ) := by
    rw [M₂.carrier_eq, hT_eq, translateMConvex_add hCcomb hτ'_add']
  have hτ_comb : IsValidTrans (contractMConvex (deleteMConvex J (M₁.ν + ν')) (μ' + M₂.μ))
      ((τ' + M₁.τ) + M₂.τ) := by
    have hmin_T := minVec_translateMConvex hCcomb hτ'_add'
    have h2 := M₂.hτ
    rw [hT_eq] at h2
    intro k
    have hm := hmin_T k
    have h2k := h2 k
    have hm_eq : (minVec (contractMConvex (deleteMConvex J (M₁.ν + ν')) (μ' + M₂.μ)) k : ℤ) +
        (τ' + M₁.τ) k =
        (minVec (translateMConvex (contractMConvex (deleteMConvex J (M₁.ν + ν')) (μ' + M₂.μ))
          (τ' + M₁.τ)) k : ℤ) := hm.symm
    have hτsum : ((τ' + M₁.τ) + M₂.τ) k = (τ' + M₁.τ) k + M₂.τ k := rfl
    rw [hτsum]
    omega
  obtain ⟨α, ⟨hαJ, hαν⟩, hμα⟩ := hEff_comb
  exact ⟨⟨{
    carrier := M₂.carrier
    μ := μ' + M₂.μ
    ν := M₁.ν + ν'
    τ := (τ' + M₁.τ) + M₂.τ
    exists_witness := ⟨α, hαJ, hμα, hαν⟩
    hτ := hτ_comb
    carrier_eq := hM₂_eq }, rfl⟩⟩

end EmbeddedMinors

end

end Papers.arxiv_2608_17130
