/-
Formalization of "P-stable degree sequence regions for bipartite and directed graphs"
by Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup.
Source: https://arxiv.org/abs/2610.35777
Copyright (c) 2026 Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Modifications: adapted and formalized in Lean 4 (AI-generated formalization).
This formalization is provided without warranties of any kind, and no endorsement
by the original authors or copyright holders is implied.
-/

module

public import Papers.arxiv_2610_35777.PairedBipartite

/-!
# Degree Sequence Regions, Full Graphicality, and P-Stability

Basic, simple, and very simple bipartite and `F`-free bidegree sequence regions, full graphicality
predicates, unit degree perturbations, perturbation ratios, and concrete and asymptotic
`P`-stability definitions.

### Formalization conventions

- In `\label{eq:DSR-fixed}` and `\label{eq:DSR-S}`, the upper bounds `m - 1 ≥ γ₁` and `n - 1 ≥ δ₁`
  are written using `γ₁ + 1 ≤ m` and `δ₁ + 1 ≤ n` to avoid `ℕ` truncated subtraction at `0`; we
  also expose `basicRegion` and `basicBipartiteRegion` without strict `< m` / `< n` caps so empty
  partial matchings (`F = ∅`) cover full-degree bipartite regions uniformly.

## Main declarations

In `namespace Papers.«arxiv-2610.35777»`:

- `basicRegion`, `basicBipartiteRegion`, `basicBipartiteRegion_nonempty_imp_bounds`,
  `verySimpleBipartiteRegion`, `IsFullyBipartiteGraphic`
- `basicFFreeRegion`, `simpleFFreeRegion`, `simpleFFreeRegion_eq_biUnion`,
  `verySimpleFFreeRegion`, `IsFullyFFreeGraphicOn`, `IsFullyFFreeGraphic`
- `perturbSeq`, `perturbationRatio`, `bipartitePerturbationRatio`,
  `IsPolyStableOn`, `IsPolyStableWith`, `IsPStable`

## Source correspondence

- `paper2-arXiv.tex`, `\label{sec:def}`:
  - `\label{eq:region}`, `\label{eq:BSR}`, `\label{eq:nemkell}`, `\label{eq:BVSR}`:
    `basicRegion`, `basicBipartiteRegion`, `basicBipartiteRegion_nonempty_imp_bounds`,
    `verySimpleBipartiteRegion`, `IsFullyBipartiteGraphic`.
  - `\label{eq:diregion3}`, `\label{eq:DSR-fixed}`, `\label{eq:DSR-S}`: `basicFFreeRegion`,
    `simpleFFreeRegion`, `verySimpleFFreeRegion`, `simpleFFreeRegion_eq_biUnion`,
    `IsFullyFFreeGraphicOn`, `IsFullyFFreeGraphic`.
  - `\label{sec:stable}`, `\label{eq:localP-F}`, `\label{eq:pstab}`: `perturbSeq`,
    `perturbationRatio`, `bipartitePerturbationRatio`, `IsPolyStableOn`, `IsPolyStableWith`,
    `IsPStable`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2610_35777

open SimpleGraph
/-! ### 6. Degree Sequence Regions, Full Graphicality, and `P`-Stability -/

section RegionsAndPStability

/-- Polymorphic basic bidegree region on `(U, W)` with degree bounds `γ₂ ≤ C u ≤ γ₁`,
`δ₂ ≤ D w ≤ δ₁`, and common degree sum `s`. -/
def basicRegion (s : ℕ) {U W : Type*} [Fintype U] [Fintype W] (γ₁ γ₂ δ₁ δ₂ : ℕ) :
    Set ((U → ℕ) × (W → ℕ)) :=
  {p | (∀ u, γ₂ ≤ p.1 u ∧ p.1 u ≤ γ₁) ∧ (∀ w, δ₂ ≤ p.2 w ∧ p.2 w ≤ δ₁) ∧
    (∑ u, p.1 u = s) ∧ ∑ w, p.2 w = s}
@[simp, grind =] theorem mem_basicRegion_iff {s : ℕ} {U W : Type*} [Fintype U] [Fintype W]
    {γ₁ γ₂ δ₁ δ₂ : ℕ} {p : (U → ℕ) × (W → ℕ)} :
    p ∈ basicRegion s γ₁ γ₂ δ₁ δ₂ ↔
      (∀ u, γ₂ ≤ p.1 u ∧ p.1 u ≤ γ₁) ∧ (∀ w, δ₂ ≤ p.2 w ∧ p.2 w ≤ δ₁) ∧
        (∑ u, p.1 u = s) ∧ ∑ w, p.2 w = s := Iff.rfl
/-- Basic bipartite bidegree region `𝔅(s; n, Γ; m, Δ)` on `Fin n` and `Fin m`. -/
def basicBipartiteRegion (s n γ₁ γ₂ m δ₁ δ₂ : ℕ) : Set ((Fin n → ℕ) × (Fin m → ℕ)) :=
  basicRegion s γ₁ γ₂ δ₁ δ₂
theorem basicBipartiteRegion_eq_basicRegion (s n γ₁ γ₂ m δ₁ δ₂ : ℕ) :
    basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂ = basicRegion s γ₁ γ₂ δ₁ δ₂ := rfl
@[simp, grind =] theorem mem_basicBipartiteRegion_iff {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    {p : (Fin n → ℕ) × (Fin m → ℕ)} :
    p ∈ basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂ ↔
      (∀ i, γ₂ ≤ p.1 i ∧ p.1 i ≤ γ₁) ∧ (∀ j, δ₂ ≤ p.2 j ∧ p.2 j ≤ δ₁) ∧
        (∑ i, p.1 i = s) ∧ ∑ j, p.2 j = s := Iff.rfl
/-- Necessary sum bounds `max (n * γ₂) (m * δ₂) ≤ s ≤ min (n * γ₁) (m * δ₁)` whenever the basic
bipartite region `basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂` is nonempty. -/
theorem basicBipartiteRegion_nonempty_imp_bounds {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hne : (basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂).Nonempty) :
    max (n * γ₂) (m * δ₂) ≤ s ∧ s ≤ min (n * γ₁) (m * δ₁) := by
  rcases hne with ⟨⟨C, D⟩, hC, hD, hsumC, hsumD⟩
  have hC_lo : n * γ₂ ≤ ∑ i : Fin n, C i := by
    simpa [Finset.sum_const, Finset.card_fin] using
      Finset.sum_le_sum (s := (univ : Finset (Fin n))) fun i _ ↦ (hC i).1
  have hC_hi : ∑ i : Fin n, C i ≤ n * γ₁ := by
    simpa [Finset.sum_const, Finset.card_fin] using
      Finset.sum_le_sum (s := (univ : Finset (Fin n))) fun i _ ↦ (hC i).2
  have hD_lo : m * δ₂ ≤ ∑ j : Fin m, D j := by
    simpa [Finset.sum_const, Finset.card_fin] using
      Finset.sum_le_sum (s := (univ : Finset (Fin m))) fun j _ ↦ (hD j).1
  have hD_hi : ∑ j : Fin m, D j ≤ m * δ₁ := by
    simpa [Finset.sum_const, Finset.card_fin] using
      Finset.sum_le_sum (s := (univ : Finset (Fin m))) fun j _ ↦ (hD j).2
  exact ⟨max_le (hC_lo.trans_eq hsumC) (hD_lo.trans_eq hsumD),
    le_min (hsumC.symm.trans_le hC_hi) (hsumD.symm.trans_le hD_hi)⟩
/-- Very simple bipartite region `𝔅(n, Γ; m, Δ)`, uniting basic regions strictly inside the
feasible sum interval. -/
def verySimpleBipartiteRegion (n γ₁ γ₂ m δ₁ δ₂ : ℕ) : Set ((Fin n → ℕ) × (Fin m → ℕ)) :=
  ⋃ (s : ℕ) (_ : max (n * γ₂) (m * δ₂) < s ∧ s < min (n * γ₁) (m * δ₁)),
    basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂
@[simp, grind =] theorem mem_verySimpleBipartiteRegion_iff {n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    {p : (Fin n → ℕ) × (Fin m → ℕ)} :
    p ∈ verySimpleBipartiteRegion n γ₁ γ₂ m δ₁ δ₂ ↔
      ∃ s : ℕ, (max (n * γ₂) (m * δ₂) < s ∧ s < min (n * γ₁) (m * δ₁)) ∧
        p ∈ basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂ := by
  simp only [verySimpleBipartiteRegion, Set.mem_iUnion, exists_prop]
/-- A bipartite region `R` is *fully bipartite graphic* if every `(C, D) ∈ R` is bipartite
graphic. -/
def IsFullyBipartiteGraphic {U W : Type*} (R : Set ((U → ℕ) × (W → ℕ))) : Prop :=
  ∀ p ∈ R, IsBipartiteGraphic p.1 p.2
lemma isFullyBipartiteGraphic_def {U W : Type*} (R : Set ((U → ℕ) × (W → ℕ))) :
    IsFullyBipartiteGraphic R ↔ ∀ p ∈ R, IsBipartiteGraphic p.1 p.2 := Iff.rfl
@[simp] theorem isFullyBipartiteGraphic_empty {U W : Type*} :
    IsFullyBipartiteGraphic (∅ : Set ((U → ℕ) × (W → ℕ))) := fun _ h ↦ False.elim h
/-- Basic `F`-free bidegree region `𝔇(s; n, Γ; m, Δ; F)` for a fixed forbidden set `F`. -/
def basicFFreeRegion (s n γ₁ γ₂ m δ₁ δ₂ : ℕ) (_F : Set (Fin n × Fin m)) :
    Set ((Fin n → ℕ) × (Fin m → ℕ)) :=
  {p | γ₁ + 1 ≤ m ∧ δ₁ + 1 ≤ n ∧ p ∈ basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂}
@[simp, grind =] theorem mem_basicFFreeRegion_iff {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    {F : Set (Fin n × Fin m)} {p : (Fin n → ℕ) × (Fin m → ℕ)} :
    p ∈ basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ F ↔
      γ₁ + 1 ≤ m ∧ δ₁ + 1 ≤ n ∧
        (∀ i, γ₂ ≤ p.1 i ∧ p.1 i ≤ γ₁) ∧ (∀ j, δ₂ ≤ p.2 j ∧ p.2 j ≤ δ₁) ∧
          (∑ i, p.1 i = s) ∧ ∑ j, p.2 j = s := by simp [basicFFreeRegion]
theorem basicFFreeRegion_subset_basicBipartiteRegion (s n γ₁ γ₂ m δ₁ δ₂ : ℕ)
    (F : Set (Fin n × Fin m)) :
    basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ F ⊆ basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂ :=
  fun _ h ↦ h.2.2
theorem basicFFreeRegion_eq_basicBipartiteRegion {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hγ : γ₁ + 1 ≤ m) (hδ : δ₁ + 1 ≤ n) (F : Set (Fin n × Fin m)) :
    basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ F = basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂ := by
  ext p; simp [basicFFreeRegion, hγ, hδ]
/-- Simple `F`-free bidegree region `𝔇(s, n, Γ, m, Δ; f)` ranging over all partial matchings `F`
of cardinality `f`. -/
def simpleFFreeRegion (s n γ₁ γ₂ m δ₁ δ₂ f : ℕ) :
    Set ((Fin n → ℕ) × (Fin m → ℕ) × Set (Fin n × Fin m)) :=
  {t | IsPartialMatching t.2.2 ∧ t.2.2.ncard = f ∧
    (t.1, t.2.1) ∈ basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ t.2.2}
@[simp, grind =] theorem mem_simpleFFreeRegion_iff {s n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    {t : (Fin n → ℕ) × (Fin m → ℕ) × Set (Fin n × Fin m)} :
    t ∈ simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f ↔
      IsPartialMatching t.2.2 ∧ t.2.2.ncard = f ∧
        (t.1, t.2.1) ∈ basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ t.2.2 := Iff.rfl
/-- Equivalence expressing `simpleFFreeRegion` as the indexed union over all partial matchings `F`
of size `f` of the fibers `basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ F`. -/
theorem simpleFFreeRegion_eq_biUnion (s n γ₁ γ₂ m δ₁ δ₂ f : ℕ) :
    simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f =
      ⋃ (F : Set (Fin n × Fin m)) (_ : IsPartialMatching F ∧ F.ncard = f),
        {t | t.2.2 = F ∧ (t.1, t.2.1) ∈ basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ F} := by
  ext ⟨C, D, F⟩
  simp only [mem_simpleFFreeRegion_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨hPM, hcard, hmem⟩ ↦ ⟨F, ⟨hPM, hcard⟩, rfl, hmem⟩,
    fun ⟨_, ⟨hPM, hcard⟩, rfl, hmem⟩ ↦ ⟨hPM, hcard, hmem⟩⟩
/-- Very simple `F`-free bidegree region `𝔇(n, Γ, m, Δ; f)`, uniting `simpleFFreeRegion` strictly
inside the feasible sum interval. -/
def verySimpleFFreeRegion (n γ₁ γ₂ m δ₁ δ₂ f : ℕ) :
    Set ((Fin n → ℕ) × (Fin m → ℕ) × Set (Fin n × Fin m)) :=
  ⋃ (s : ℕ) (_ : max (n * γ₂) (m * δ₂) < s ∧ s < min (n * γ₁) (m * δ₁)),
    simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f
@[simp, grind =] theorem mem_verySimpleFFreeRegion_iff {n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    {t : (Fin n → ℕ) × (Fin m → ℕ) × Set (Fin n × Fin m)} :
    t ∈ verySimpleFFreeRegion n γ₁ γ₂ m δ₁ δ₂ f ↔
      ∃ s : ℕ, (max (n * γ₂) (m * δ₂) < s ∧ s < min (n * γ₁) (m * δ₁)) ∧
        t ∈ simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f := by
  simp only [verySimpleFFreeRegion, Set.mem_iUnion, exists_prop]
/-- A bidegree set `R` is *fully `F`-free graphic* for a fixed `F` if every `(C, D) ∈ R` has an
`F`-free bipartite realization. -/
def IsFullyFFreeGraphicOn {U W : Type*} (R : Set ((U → ℕ) × (W → ℕ))) (F : Set (U × W)) : Prop :=
  ∀ p ∈ R, IsFFreeGraphic p.1 p.2 F
lemma isFullyFFreeGraphicOn_def {U W : Type*} (R : Set ((U → ℕ) × (W → ℕ))) (F : Set (U × W)) :
    IsFullyFFreeGraphicOn R F ↔ ∀ p ∈ R, IsFFreeGraphic p.1 p.2 F := Iff.rfl
@[simp] theorem isFullyFFreeGraphicOn_empty_right {U W : Type*} (R : Set ((U → ℕ) × (W → ℕ))) :
    IsFullyFFreeGraphicOn R ∅ ↔ IsFullyBipartiteGraphic R := by
  simp [isFullyFFreeGraphicOn_def, isFullyBipartiteGraphic_def]
@[simp] theorem isFullyFFreeGraphicOn_empty_left {U W : Type*} (F : Set (U × W)) :
    IsFullyFFreeGraphicOn (∅ : Set ((U → ℕ) × (W → ℕ))) F := fun _ h ↦ False.elim h
/-- A region `R` of triples `(C, D, F)` is *fully `F`-free graphic* if every `(C, D, F) ∈ R` is
`F`-free graphic. -/
def IsFullyFFreeGraphic {U W : Type*} (R : Set ((U → ℕ) × (W → ℕ) × Set (U × W))) : Prop :=
  ∀ t ∈ R, IsFFreeGraphic t.1 t.2.1 t.2.2
lemma isFullyFFreeGraphic_def {U W : Type*} (R : Set ((U → ℕ) × (W → ℕ) × Set (U × W))) :
    IsFullyFFreeGraphic R ↔ ∀ t ∈ R, IsFFreeGraphic t.1 t.2.1 t.2.2 := Iff.rfl
@[simp] theorem isFullyFFreeGraphic_empty {U W : Type*} :
    IsFullyFFreeGraphic (∅ : Set ((U → ℕ) × (W → ℕ) × Set (U × W))) := fun _ h ↦ False.elim h
theorem isFullyFFreeGraphic_simpleFFreeRegion_iff (s n γ₁ γ₂ m δ₁ δ₂ f : ℕ) :
    IsFullyFFreeGraphic (simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f) ↔
      ∀ F : Set (Fin n × Fin m), IsPartialMatching F → F.ncard = f →
        IsFullyFFreeGraphicOn (basicFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ F) F :=
  ⟨fun h F hPM hcard p hp ↦ h (p.1, p.2, F) ⟨hPM, hcard, hp⟩,
   fun h ⟨C, D, F⟩ ⟨hPM, hcard, hp⟩ ↦ h F hPM hcard (C, D) hp⟩
/-- Unit perturbation `C + e_a` incrementing coordinate `a` of `C` by `1`. -/
def perturbSeq {α : Type*} [DecidableEq α] (C : α → ℕ) (a : α) : α → ℕ := C + Pi.single a 1
lemma perturbSeq_def {α : Type*} [DecidableEq α] (C : α → ℕ) (a : α) :
    perturbSeq C a = C + Pi.single a 1 := rfl
@[simp, grind =] theorem perturbSeq_self {α : Type*} [DecidableEq α] (C : α → ℕ) (a : α) :
    perturbSeq C a a = C a + 1 := by simp [perturbSeq]
@[simp, grind =] theorem perturbSeq_of_ne {α : Type*} [DecidableEq α] (C : α → ℕ) {a x : α}
    (h : x ≠ a) : perturbSeq C a x = C x := by simp [perturbSeq, Pi.single_eq_of_ne h]
theorem perturbSeq_apply {α : Type*} [DecidableEq α] (C : α → ℕ) (a x : α) :
    perturbSeq C a x = C x + if x = a then 1 else 0 := by
  by_cases h : x = a <;> [subst h; skip] <;> simp [*]
@[simp, grind =] theorem sum_perturbSeq {α : Type*} [Fintype α] [DecidableEq α] (C : α → ℕ)
    (a : α) : ∑ x, perturbSeq C a x = (∑ x, C x) + 1 := by simp [perturbSeq, Finset.sum_add_distrib]
/-- Perturbing both `C` and `D` by unit vectors preserves equality of total degree sums. -/
theorem sum_perturbSeq_eq {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {C : U → ℕ} {D : W → ℕ} (hsum : ∑ u, C u = ∑ w, D w) (u₀ : U) (w₀ : W) :
    ∑ u, perturbSeq C u₀ u = ∑ w, perturbSeq D w₀ w := by rw [sum_perturbSeq, sum_perturbSeq, hsum]
/-- The `F`-free *perturbation ratio* `∂^{++}(C, D, F)` measuring the ratio of perturbed `F`-free
realizations `∑_{u, w} |𝒢(C + e_u, D + e_w, F)|` to `|𝒢(C, D, F)|`. -/
noncomputable def perturbationRatio {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U]
    [DecidableEq W] (C : U → ℕ) (D : W → ℕ) (F : Set (U × W)) : ℝ :=
  (∑ u : U, ∑ w : W, ((fFreeRealizations (perturbSeq C u) (perturbSeq D w) F).ncard : ℝ)) /
    ((fFreeRealizations C D F).ncard : ℝ)
lemma perturbationRatio_def {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U]
    [DecidableEq W] (C : U → ℕ) (D : W → ℕ) (F : Set (U × W)) :
    perturbationRatio C D F =
      (∑ u : U, ∑ w : W, ((fFreeRealizations (perturbSeq C u) (perturbSeq D w) F).ncard : ℝ)) /
        ((fFreeRealizations C D F).ncard : ℝ) := rfl
theorem perturbationRatio_nonneg {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U]
    [DecidableEq W] (C : U → ℕ) (D : W → ℕ) (F : Set (U × W)) : 0 ≤ perturbationRatio C D F :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (Nat.cast_nonneg _)
/-- For an `F`-free graphic triple `(C, D, F)`, the denominator `|𝒢(C, D, F)|` is strictly positive,
so `∂^{++}(C, D, F) ≤ B` is equivalent to the cleared-denominator cardinality bound. -/
theorem perturbationRatio_le_iff {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U]
    [DecidableEq W] {C : U → ℕ} {D : W → ℕ} {F : Set (U × W)} (h : IsFFreeGraphic C D F)
    (B : ℝ) :
    perturbationRatio C D F ≤ B ↔
      (∑ u : U, ∑ w : W, ((fFreeRealizations (perturbSeq C u) (perturbSeq D w) F).ncard : ℝ)) ≤
        B * ((fFreeRealizations C D F).ncard : ℝ) := by
  have hpos : (0 : ℝ) < ((fFreeRealizations C D F).ncard : ℝ) :=
    Nat.cast_pos.mpr ((ncard_fFreeRealizations_pos_iff C D F).mpr h)
  rw [perturbationRatio_def, div_le_iff₀ hpos]
/-- Bipartite perturbation ratio `∂^{++}(C, D) = ∂^{++}(C, D, ∅)`. -/
noncomputable def bipartitePerturbationRatio {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U]
    [DecidableEq W] (C : U → ℕ) (D : W → ℕ) : ℝ := perturbationRatio C D ∅
@[simp] theorem perturbationRatio_empty {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U]
    [DecidableEq W] (C : U → ℕ) (D : W → ℕ) :
    perturbationRatio C D ∅ = bipartitePerturbationRatio C D := rfl
theorem bipartitePerturbationRatio_eq {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U]
    [DecidableEq W] (C : U → ℕ) (D : W → ℕ) :
    bipartitePerturbationRatio C D =
      (∑ u : U, ∑ w : W, ((bipartiteRealizations (perturbSeq C u) (perturbSeq D w)).ncard : ℝ)) /
        ((bipartiteRealizations C D).ncard : ℝ) := by
  simp [bipartitePerturbationRatio, perturbationRatio_def]
/-- Concrete polynomial stability (`p`-stability) of a bidegree region `R` for a fixed forbidden
set `F` with respect to `p : Polynomial ℝ`. -/
def IsPolyStableOn {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (R : Set ((U → ℕ) × (W → ℕ))) (F : Set (U × W)) (p : Polynomial ℝ) : Prop :=
  ∀ q ∈ R, IsFFreeGraphic q.1 q.2 F →
    perturbationRatio q.1 q.2 F ≤ p.eval ((Fintype.card U + Fintype.card W : ℕ) : ℝ)
/-- Concrete polynomial stability (`p`-stability) of a region `R` of triples `(C, D, F)` on fixed
finite vertex classes `(U, W)` with respect to `p : Polynomial ℝ`. -/
def IsPolyStableWith {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (R : Set ((U → ℕ) × (W → ℕ) × Set (U × W))) (p : Polynomial ℝ) : Prop :=
  ∀ t ∈ R, IsFFreeGraphic t.1 t.2.1 t.2.2 →
    perturbationRatio t.1 t.2.1 t.2.2 ≤ p.eval ((Fintype.card U + Fintype.card W : ℕ) : ℝ)
/-- `P`-stability of an arbitrary (possibly infinite) family `ℱ` of `(n, m)`-bidegree triples
`(C, D, F)`: there exists a polynomial `p ∈ ℝ[X]` bounding `∂^{++}(C, D, F)` by `p(n + m)` on every
`F`-free graphic member of `ℱ`. -/
def IsPStable
    (ℱ : Set (Σ n m : ℕ, (Fin n → ℕ) × (Fin m → ℕ) × Set (Fin n × Fin m))) : Prop :=
  ∃ p : Polynomial ℝ, ∀ x ∈ ℱ,
    IsFFreeGraphic x.2.2.1 x.2.2.2.1 x.2.2.2.2 →
      perturbationRatio x.2.2.1 x.2.2.2.1 x.2.2.2.2 ≤ p.eval ((x.1 + x.2.1 : ℕ) : ℝ)
lemma isPStable_def (ℱ : Set (Σ n m : ℕ, (Fin n → ℕ) × (Fin m → ℕ) × Set (Fin n × Fin m))) :
    IsPStable ℱ ↔
      ∃ p : Polynomial ℝ, ∀ x ∈ ℱ,
        IsFFreeGraphic x.2.2.1 x.2.2.2.1 x.2.2.2.2 →
          perturbationRatio x.2.2.1 x.2.2.2.1 x.2.2.2.2 ≤ p.eval ((x.1 + x.2.1 : ℕ) : ℝ) :=
  Iff.rfl

end RegionsAndPStability


end Papers.arxiv_2610_35777
