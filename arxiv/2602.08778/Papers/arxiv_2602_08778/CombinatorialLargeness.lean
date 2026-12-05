module

public import PaperLib.SetTheory.Ordinal.KetonenSolovayLargeness
public import Papers.arxiv_2602_08778.CombinatorialDefs

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Le Houérou, Ludovic Patey,
   "Partition theorems for Ketonen-Solovay largeness: Hardy-like version", arXiv:2602.08778,
   https://arxiv.org/abs/2602.08778. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Ketonen–Solovay Largeness for Combinatorial Statements (`arxiv-2602.08778`)

Formalization under standard Lean axioms of the largeness predicates for Ramsey-theoretic
combinatorial principles ($\RT^n_k$, $\RT^1_k$, $\RT^1$, $\RT^2_k$, $\RT^2$, $\RT^2_k$ for
$\omega$-$g$-largeness, $\fEM_k$, $\fEM$, $\trRT^2_k$, and $\ADS$) together with their equivalences,
subset-monotonicity, color-monotonicity, and implication APIs from
Quentin Le Houérou and Ludovic Patey, *Partition theorems for Ketonen–Solovay largeness:
Hardy-like version* (`arXiv:2602.08778`).
-/

@[expose] public section

namespace Papers.arxiv_2602_08778

universe u

/-! ### 1. Ramsey Theorem Largeness ($\RT^n_k$-$\alpha$-Largeness) -/

section RTLargeness

/-- A finite set `X : Finset ℕ` is $\RT^n_k$-$\alpha$-large if every `k`-coloring of `n`-element
subsets of `ℕ` admits an $\alpha$-large homogeneous subset `H ⊆ X`. -/
def IsRTLarge (n k : ℕ) (α : Ordinal.{u}) (X : Finset ℕ) : Prop :=
  ∀ f : {e : Finset ℕ // e.card = n} → Fin k,
    ∃ H ⊆ X, Finset.IsKSLarge α H ∧ IsHomogeneous n k f H

/-- Definitional unfolding of `IsRTLarge`. -/
theorem isRTLarge_def (n k : ℕ) (α : Ordinal.{u}) (X : Finset ℕ) :
    IsRTLarge n k α X =
      ∀ f : {e : Finset ℕ // e.card = n} → Fin k,
        ∃ H ⊆ X, Finset.IsKSLarge α H ∧ IsHomogeneous n k f H := rfl

/-- Simplification characterization of `IsRTLarge`. -/
@[simp, grind =]
theorem isRTLarge_iff {n k : ℕ} {α : Ordinal.{u}} {X : Finset ℕ} :
    IsRTLarge n k α X ↔
      ∀ f : {e : Finset ℕ // e.card = n} → Fin k,
        ∃ H ⊆ X, Finset.IsKSLarge α H ∧ IsHomogeneous n k f H := Iff.rfl

/-- Upward superset closure of `IsRTLarge`. -/
theorem IsRTLarge.mono_subset {n k : ℕ} {α : Ordinal.{u}} {X Y : Finset ℕ}
    (hXY : X ⊆ Y) (hX : IsRTLarge n k α X) : IsRTLarge n k α Y := by
  intro f
  obtain ⟨H, hHX, hH, hhom⟩ := hX f
  exact ⟨H, hHX.trans hXY, hH, hhom⟩

/-- Reducing the number of colors preserves `IsRTLarge`. -/
theorem IsRTLarge.mono_colors {n k₁ k₂ : ℕ} {α : Ordinal.{u}} {X : Finset ℕ}
    (hk : k₁ ≤ k₂) (h : IsRTLarge n k₂ α X) : IsRTLarge n k₁ α X := by
  intro f
  obtain ⟨H, hHX, hH, c₂, hc₂⟩ := h (fun e ↦ Fin.castLE hk (f e))
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
  · exact Fin.elim0 (f ⟨Finset.range n, Finset.card_range n⟩)
  · refine ⟨H, hHX, hH, ?_⟩
    by_cases hne : ∃ e : {e : Finset ℕ // e.card = n}, e.1 ⊆ H
    · obtain ⟨e₀, he₀⟩ := hne
      refine ⟨f e₀, fun e he ↦ Fin.castLE_injective hk ?_⟩
      exact (hc₂ e he).trans (hc₂ e₀ he₀).symm
    · push Not at hne
      exact ⟨⟨0, hk₁⟩, fun e he ↦ absurd he (hne e)⟩

/-- Every $\RT^n_k$-$\alpha$-large set (`1 ≤ k`, $\alpha < \varepsilon_0$) is $\alpha$-large. -/
theorem IsRTLarge.isKSLarge {n k : ℕ} {α : Ordinal.{u}} {X : Finset ℕ}
    (hk : 1 ≤ k) (hα : α < Ordinal.epsilon.{u} 0) (h : IsRTLarge n k α X) :
    Finset.IsKSLarge α X := by
  obtain ⟨H, hHX, hH, _⟩ := h (fun _ ↦ ⟨0, hk⟩)
  exact hH.mono_subset hα hHX

/-- Every $\alpha$-large set is $\RT^n_1$-$\alpha$-large. -/
theorem isRTLarge_one_color {n : ℕ} {α : Ordinal.{u}} {X : Finset ℕ}
    (hX : Finset.IsKSLarge α X) : IsRTLarge n 1 α X :=
  fun _ ↦ ⟨X, Finset.Subset.rfl, hX, 0, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Every finite set is $\RT^n_k$-$0$-large. -/
theorem isRTLarge_zero (n k : ℕ) (X : Finset ℕ) : IsRTLarge n k (0 : Ordinal.{u}) X := by
  intro f
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Fin.elim0 (f ⟨Finset.range n, Finset.card_range n⟩)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨∅, Finset.empty_subset X, Finset.isKSLarge_zero ∅, f ⟨∅, rfl⟩, fun e he ↦ ?_⟩
      have hemp : e = ⟨∅, rfl⟩ := Subtype.ext (Finset.subset_empty.mp he)
      rw [hemp]
    · refine ⟨∅, Finset.empty_subset X, Finset.isKSLarge_zero ∅, ⟨0, hk⟩, fun e he ↦ ?_⟩
      have hemp : e.1 = ∅ := Finset.subset_empty.mp he
      have hcard := e.2
      rw [hemp, Finset.card_empty] at hcard
      omega

end RTLargeness

/-! ### 2. Pigeonhole Largeness ($\RT^1_k$-$\alpha$-Largeness and $\RT^1$-$\alpha$-Largeness) -/

section RT1Largeness

/-- A finite set `X : Finset ℕ` is $\RT^1_k$-$\alpha$-large if every `k`-coloring `f : ℕ → Fin k`
admits an $\alpha$-large monochromatic subset `H ⊆ X`. -/
def IsRT1Large (k : ℕ) (α : Ordinal.{u}) (X : Finset ℕ) : Prop :=
  ∀ f : ℕ → Fin k, ∃ H ⊆ X, ∃ c : Fin k, Finset.IsKSLarge α H ∧ ∀ x ∈ H, f x = c

/-- Definitional unfolding of `IsRT1Large`. -/
theorem isRT1Large_def (k : ℕ) (α : Ordinal.{u}) (X : Finset ℕ) :
    IsRT1Large k α X =
      ∀ f : ℕ → Fin k, ∃ H ⊆ X, ∃ c : Fin k, Finset.IsKSLarge α H ∧ ∀ x ∈ H, f x = c := rfl

/-- Simplification characterization of `IsRT1Large`. -/
@[simp, grind =]
theorem isRT1Large_iff {k : ℕ} {α : Ordinal.{u}} {X : Finset ℕ} :
    IsRT1Large k α X ↔
      ∀ f : ℕ → Fin k, ∃ H ⊆ X, ∃ c : Fin k, Finset.IsKSLarge α H ∧ ∀ x ∈ H, f x = c := Iff.rfl

/-- Diagonal pigeonhole largeness ($\RT^1$-$\alpha$-largeness): `X` is
$\RT^1_{\min X}$-$\alpha$-large whenever `X` is nonempty. -/
def IsRT1DiagLarge (α : Ordinal.{u}) (X : Finset ℕ) : Prop :=
  ∀ hX : X.Nonempty, IsRT1Large (X.min' hX) α X

/-- Simplification characterization of `IsRT1DiagLarge`. -/
@[simp, grind =]
theorem isRT1DiagLarge_iff {α : Ordinal.{u}} {X : Finset ℕ} :
    IsRT1DiagLarge α X ↔
      ∀ hX : X.Nonempty, ∀ f : ℕ → Fin (X.min' hX),
        ∃ H ⊆ X, ∃ c : Fin (X.min' hX), Finset.IsKSLarge α H ∧ ∀ x ∈ H, f x = c := Iff.rfl

/-- For nonempty `X`, `IsRT1DiagLarge α X` is equivalent to `IsRT1Large (X.min' hX) α X`. -/
theorem isRT1DiagLarge_iff_isRT1Large {α : Ordinal.{u}} {X : Finset ℕ} (hX : X.Nonempty) :
    IsRT1DiagLarge α X ↔ IsRT1Large (X.min' hX) α X :=
  ⟨fun h ↦ h hX, fun h _ ↦ h⟩

/-- Equivalence between `IsRT1Large k α X` and `IsRTLarge 1 k α X`. -/
theorem isRT1Large_iff_isRTLarge_one {k : ℕ} {α : Ordinal.{u}} {X : Finset ℕ} :
    IsRT1Large k α X ↔ IsRTLarge 1 k α X := by
  constructor
  · intro h1 f
    obtain ⟨H, hHX, c, hH, hc⟩ := h1 (fun x ↦ f ⟨{x}, Finset.card_singleton x⟩)
    refine ⟨H, hHX, hH, c, fun e he ↦ ?_⟩
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp e.2
    have hxH : x ∈ H := he (hx ▸ Finset.mem_singleton_self x)
    have heq : e = ⟨{x}, Finset.card_singleton x⟩ := Subtype.ext hx
    rw [heq]
    exact hc x hxH
  · intro h g
    obtain ⟨H, hHX, hH, c, hc⟩ := h (fun e ↦ g (e.1.min' (Finset.card_pos.mp (by omega))))
    refine ⟨H, hHX, c, hH, fun x hx ↦ ?_⟩
    have hfx := hc ⟨{x}, Finset.card_singleton x⟩ (Finset.singleton_subset_iff.mpr hx)
    simpa using hfx

/-- Upward superset closure of `IsRT1Large`. -/
theorem IsRT1Large.mono_subset {k : ℕ} {α : Ordinal.{u}} {X Y : Finset ℕ}
    (hXY : X ⊆ Y) (hX : IsRT1Large k α X) : IsRT1Large k α Y :=
  isRT1Large_iff_isRTLarge_one.mpr ((isRT1Large_iff_isRTLarge_one.mp hX).mono_subset hXY)

/-- Reducing the number of colors preserves `IsRT1Large`. -/
theorem IsRT1Large.mono_colors {k₁ k₂ : ℕ} {α : Ordinal.{u}} {X : Finset ℕ}
    (hk : k₁ ≤ k₂) (h : IsRT1Large k₂ α X) : IsRT1Large k₁ α X :=
  isRT1Large_iff_isRTLarge_one.mpr ((isRT1Large_iff_isRTLarge_one.mp h).mono_colors hk)

/-- Upward superset closure of `IsRT1DiagLarge` for nonempty subsets `X ⊆ Y`. -/
theorem IsRT1DiagLarge.mono_subset_of_nonempty {α : Ordinal.{u}} {X Y : Finset ℕ}
    (hX_ne : X.Nonempty) (hXY : X ⊆ Y) (hX : IsRT1DiagLarge α X) : IsRT1DiagLarge α Y := by
  intro hY_ne
  have hmin : Y.min' hY_ne ≤ X.min' hX_ne := Finset.min'_le Y _ (hXY (X.min'_mem hX_ne))
  exact ((hX hX_ne).mono_colors hmin).mono_subset hXY

/-- Every $\RT^1_k$-$\alpha$-large set (`1 ≤ k`, $\alpha < \varepsilon_0$) is $\alpha$-large. -/
theorem IsRT1Large.isKSLarge {k : ℕ} {α : Ordinal.{u}} {X : Finset ℕ}
    (hk : 1 ≤ k) (hα : α < Ordinal.epsilon.{u} 0) (h : IsRT1Large k α X) :
    Finset.IsKSLarge α X :=
  (isRT1Large_iff_isRTLarge_one.mp h).isKSLarge hk hα

/-- Every $\alpha$-large set is $\RT^1_1$-$\alpha$-large. -/
theorem isRT1Large_one_color {α : Ordinal.{u}} {X : Finset ℕ}
    (hX : Finset.IsKSLarge α X) : IsRT1Large 1 α X :=
  isRT1Large_iff_isRTLarge_one.mpr (isRTLarge_one_color hX)

/-- Every finite set is $\RT^1_k$-$0$-large. -/
theorem isRT1Large_zero (k : ℕ) (X : Finset ℕ) : IsRT1Large k (0 : Ordinal.{u}) X :=
  isRT1Large_iff_isRTLarge_one.mpr (isRTLarge_zero 1 k X)

end RT1Largeness

/-! ### 3. Ramsey's Theorem for Pairs Largeness ($\RT^2_k$, $\RT^2$, and $\RT^2_k$-$\omega$-$g$) -/

section RT2Largeness

/-- A finite set `X : Finset ℕ` is $\RT^2_k$-$\alpha$-large if every `k`-coloring
`f : ℕ → ℕ → Fin k` admits an $\alpha$-large pair-homogeneous subset `H ⊆ X`. -/
def IsRT2Large (k : ℕ) (α : Ordinal.{u}) (X : Finset ℕ) : Prop :=
  ∀ f : ℕ → ℕ → Fin k, ∃ H ⊆ X, Finset.IsKSLarge α H ∧ IsPairHomogeneous f H

/-- Definitional unfolding of `IsRT2Large`. -/
theorem isRT2Large_def (k : ℕ) (α : Ordinal.{u}) (X : Finset ℕ) :
    IsRT2Large k α X =
      ∀ f : ℕ → ℕ → Fin k, ∃ H ⊆ X, Finset.IsKSLarge α H ∧ IsPairHomogeneous f H := rfl

/-- Simplification characterization of `IsRT2Large`. -/
@[simp, grind =]
theorem isRT2Large_iff {k : ℕ} {α : Ordinal.{u}} {X : Finset ℕ} :
    IsRT2Large k α X ↔
      ∀ f : ℕ → ℕ → Fin k, ∃ H ⊆ X, Finset.IsKSLarge α H ∧ IsPairHomogeneous f H := Iff.rfl

/-- Diagonal Ramsey for pairs largeness ($\RT^2$-$\alpha$-largeness): `X` is
$\RT^2_{\min X}$-$\alpha$-large whenever `X` is nonempty. -/
def IsRT2DiagLarge (α : Ordinal.{u}) (X : Finset ℕ) : Prop :=
  ∀ hX : X.Nonempty, IsRT2Large (X.min' hX) α X

/-- Simplification characterization of `IsRT2DiagLarge`. -/
@[simp, grind =]
theorem isRT2DiagLarge_iff {α : Ordinal.{u}} {X : Finset ℕ} :
    IsRT2DiagLarge α X ↔
      ∀ hX : X.Nonempty, ∀ f : ℕ → ℕ → Fin (X.min' hX),
        ∃ H ⊆ X, Finset.IsKSLarge α H ∧ IsPairHomogeneous f H := Iff.rfl

/-- For nonempty `X`, `IsRT2DiagLarge α X` is equivalent to `IsRT2Large (X.min' hX) α X`. -/
theorem isRT2DiagLarge_iff_isRT2Large {α : Ordinal.{u}} {X : Finset ℕ} (hX : X.Nonempty) :
    IsRT2DiagLarge α X ↔ IsRT2Large (X.min' hX) α X :=
  ⟨fun h ↦ h hX, fun h _ ↦ h⟩

/-- Equivalence between `IsRT2Large k α X` and `IsRTLarge 2 k α X`. -/
theorem isRT2Large_iff_isRTLarge_two {k : ℕ} {α : Ordinal.{u}} {X : Finset ℕ} :
    IsRT2Large k α X ↔ IsRTLarge 2 k α X := by
  constructor
  · intro h2 f
    let g : ℕ → ℕ → Fin k := fun x y ↦
      if hxy : x < y then f ⟨{x, y}, Finset.card_pair hxy.ne⟩
      else f ⟨{0, 1}, Finset.card_pair (by omega)⟩
    obtain ⟨H, hHX, hH, c, hc⟩ := h2 g
    refine ⟨H, hHX, hH, c, fun e he ↦ ?_⟩
    obtain ⟨x, y, hne, hpair⟩ := Finset.card_eq_two.mp e.2
    have hxH : x ∈ H := he (hpair ▸ Finset.mem_insert_self x {y})
    have hyH : y ∈ H := he (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgx := hc x hxH y hyH hlt
      dsimp only [g] at hgx
      split_ifs at hgx with hlt'
      · have heq : e = ⟨{x, y}, Finset.card_pair hlt.ne⟩ := Subtype.ext hpair
        rwa [heq]
      · exact absurd hlt hlt'
    · have hgy := hc y hyH x hxH hgt
      dsimp only [g] at hgy
      split_ifs at hgy with hgt'
      · have heq : e = ⟨{y, x}, Finset.card_pair hgt.ne⟩ :=
          Subtype.ext (hpair.trans (Finset.pair_comm x y))
        rwa [heq]
      · exact absurd hgt hgt'
  · intro h g
    let f : {e : Finset ℕ // e.card = 2} → Fin k := fun e ↦
      have hne : e.1.Nonempty := Finset.card_pos.mp (by omega)
      g (e.1.min' hne) (e.1.max' hne)
    obtain ⟨H, hHX, hH, c, hc⟩ := h f
    refine ⟨H, hHX, hH, c, fun x hx y hy hxy ↦ ?_⟩
    have hsub : ({x, y} : Finset ℕ) ⊆ H :=
      Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
    have hfe := hc ⟨{x, y}, Finset.card_pair hxy.ne⟩ hsub
    have hne : ({x, y} : Finset ℕ).Nonempty := Finset.insert_nonempty x {y}
    have hmin : ({x, y} : Finset ℕ).min' hne = x :=
      le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self x {y}))
        (Finset.le_min' _ _ _ fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact le_rfl
          · rw [Finset.mem_singleton] at hz'; subst hz'; exact hxy.le)
    have hmax : ({x, y} : Finset ℕ).max' hne = y :=
      le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hxy.le
          · rw [Finset.mem_singleton] at hz'; subst hz'; exact le_rfl)
        (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    dsimp only [f] at hfe
    rwa [hmin, hmax] at hfe

/-- Upward superset closure of `IsRT2Large`. -/
theorem IsRT2Large.mono_subset {k : ℕ} {α : Ordinal.{u}} {X Y : Finset ℕ}
    (hXY : X ⊆ Y) (hX : IsRT2Large k α X) : IsRT2Large k α Y :=
  isRT2Large_iff_isRTLarge_two.mpr ((isRT2Large_iff_isRTLarge_two.mp hX).mono_subset hXY)

/-- Reducing the number of colors preserves `IsRT2Large`. -/
theorem IsRT2Large.mono_colors {k₁ k₂ : ℕ} {α : Ordinal.{u}} {X : Finset ℕ}
    (hk : k₁ ≤ k₂) (h : IsRT2Large k₂ α X) : IsRT2Large k₁ α X :=
  isRT2Large_iff_isRTLarge_two.mpr ((isRT2Large_iff_isRTLarge_two.mp h).mono_colors hk)

/-- Upward superset closure of `IsRT2DiagLarge` for nonempty subsets `X ⊆ Y`. -/
theorem IsRT2DiagLarge.mono_subset_of_nonempty {α : Ordinal.{u}} {X Y : Finset ℕ}
    (hX_ne : X.Nonempty) (hXY : X ⊆ Y) (hX : IsRT2DiagLarge α X) : IsRT2DiagLarge α Y := by
  intro hY_ne
  have hmin : Y.min' hY_ne ≤ X.min' hX_ne := Finset.min'_le Y _ (hXY (X.min'_mem hX_ne))
  exact ((hX hX_ne).mono_colors hmin).mono_subset hXY

/-- Every $\RT^2_k$-$\alpha$-large set (`1 ≤ k`, $\alpha < \varepsilon_0$) is $\alpha$-large. -/
theorem IsRT2Large.isKSLarge {k : ℕ} {α : Ordinal.{u}} {X : Finset ℕ}
    (hk : 1 ≤ k) (hα : α < Ordinal.epsilon.{u} 0) (h : IsRT2Large k α X) :
    Finset.IsKSLarge α X :=
  (isRT2Large_iff_isRTLarge_two.mp h).isKSLarge hk hα

/-- Every $\alpha$-large set is $\RT^2_1$-$\alpha$-large. -/
theorem isRT2Large_one_color {α : Ordinal.{u}} {X : Finset ℕ}
    (hX : Finset.IsKSLarge α X) : IsRT2Large 1 α X :=
  isRT2Large_iff_isRTLarge_two.mpr (isRTLarge_one_color hX)

/-- Every finite set is $\RT^2_k$-$0$-large. -/
theorem isRT2Large_zero (k : ℕ) (X : Finset ℕ) : IsRT2Large k (0 : Ordinal.{u}) X :=
  isRT2Large_iff_isRTLarge_two.mpr (isRTLarge_zero 2 k X)

/-- Any finite set of cardinality at least $R_k(d)$ is $\RT^2_k$-$d$-large. -/
theorem isRT2Large_natCast_of_ramseyNumber_le {k d : ℕ} {X : Finset ℕ}
    (hX : ramseyNumber k d ≤ X.card) : IsRT2Large k (Nat.cast d : Ordinal.{u}) X := by
  intro f
  obtain ⟨H, hHX, hHcard, hhom⟩ := exists_homogeneous_of_ramseyNumber_le hX f
  exact ⟨H, hHX, Finset.isKSLarge_natCast_iff.mpr (by omega), hhom⟩

/-- A finite set `X : Finset ℕ` is $\RT^2_k$-$\omega$-$g$-large if every `k`-coloring
`f : ℕ → ℕ → Fin k` admits an $\omega$-$g$-large pair-homogeneous subset `H ⊆ X`. -/
def IsRT2OmegaGLarge (k : ℕ) (g : ℕ → ℕ) (X : Finset ℕ) : Prop :=
  ∀ f : ℕ → ℕ → Fin k, ∃ H ⊆ X, IsOmegaGLarge g H ∧ IsPairHomogeneous f H

/-- Definitional unfolding of `IsRT2OmegaGLarge`. -/
theorem isRT2OmegaGLarge_def (k : ℕ) (g : ℕ → ℕ) (X : Finset ℕ) :
    IsRT2OmegaGLarge k g X =
      ∀ f : ℕ → ℕ → Fin k, ∃ H ⊆ X, IsOmegaGLarge g H ∧ IsPairHomogeneous f H := rfl

/-- Simplification characterization of `IsRT2OmegaGLarge`. -/
@[simp, grind =]
theorem isRT2OmegaGLarge_iff {k : ℕ} {g : ℕ → ℕ} {X : Finset ℕ} :
    IsRT2OmegaGLarge k g X ↔
      ∀ f : ℕ → ℕ → Fin k, ∃ H ⊆ X, IsOmegaGLarge g H ∧ IsPairHomogeneous f H := Iff.rfl

/-- Upward superset closure of `IsRT2OmegaGLarge`. -/
theorem IsRT2OmegaGLarge.mono_subset {k : ℕ} {g : ℕ → ℕ} {X Y : Finset ℕ}
    (hXY : X ⊆ Y) (hX : IsRT2OmegaGLarge k g X) : IsRT2OmegaGLarge k g Y := by
  intro f
  obtain ⟨H, hHX, hH, hhom⟩ := hX f
  exact ⟨H, hHX.trans hXY, hH, hhom⟩

/-- Pointwise smaller bounding functions preserve `IsRT2OmegaGLarge`. -/
theorem IsRT2OmegaGLarge.mono_fn {k : ℕ} {g₁ g₂ : ℕ → ℕ} {X : Finset ℕ}
    (h₂ : IsRT2OmegaGLarge k g₂ X) (hg : ∀ x ∈ X, g₁ x ≤ g₂ x) : IsRT2OmegaGLarge k g₁ X := by
  intro f
  obtain ⟨H, hHX, hH, hhom⟩ := h₂ f
  exact ⟨H, hHX, hH.mono (fun x hx ↦ hg x (hHX hx)), hhom⟩

/-- $\omega$-$\mathrm{id}$-largeness coincides with Ketonen–Solovay $\omega$-largeness. -/
theorem isOmegaGLarge_id_iff_isKSLarge_omega0 {X : Finset ℕ} :
    IsOmegaGLarge id X ↔ Finset.IsKSLarge (Ordinal.omega0.{u}) X :=
  Finset.isKSLarge_omega0_iff.symm

/-- $\RT^2_k$-$\omega$-$\mathrm{id}$-largeness coincides with $\RT^2_k$-$\omega$-largeness. -/
theorem isRT2OmegaGLarge_id_iff_isRT2Large_omega0 {k : ℕ} {X : Finset ℕ} :
    IsRT2OmegaGLarge k id X ↔ IsRT2Large k (Ordinal.omega0.{u}) X := by
  simp only [isRT2OmegaGLarge_iff, isRT2Large_iff, isOmegaGLarge_id_iff_isKSLarge_omega0.{u}]

end RT2Largeness

/-! ### 4. Fallow Erdős–Moser, Transitive Ramsey, and $\ADS$ Largeness -/

section FEMAndTransitiveLargeness

/-- A finite set `X : Finset ℕ` is $\fEM_k$-$\alpha$-large if every `k`-coloring
`f : ℕ → ℕ → Fin k` admits an $\alpha$-large $f$-fallow subset `H ⊆ X`. -/
def IsFEMLarge (k : ℕ) (α : Ordinal.{u}) (X : Finset ℕ) : Prop :=
  ∀ f : ℕ → ℕ → Fin k, ∃ H ⊆ X, Finset.IsKSLarge α H ∧ IsFinsetFallowOn f H

/-- Definitional unfolding of `IsFEMLarge`. -/
theorem isFEMLarge_def (k : ℕ) (α : Ordinal.{u}) (X : Finset ℕ) :
    IsFEMLarge k α X =
      ∀ f : ℕ → ℕ → Fin k, ∃ H ⊆ X, Finset.IsKSLarge α H ∧ IsFinsetFallowOn f H := rfl

/-- Simplification characterization of `IsFEMLarge`. -/
@[simp, grind =]
theorem isFEMLarge_iff {k : ℕ} {α : Ordinal.{u}} {X : Finset ℕ} :
    IsFEMLarge k α X ↔
      ∀ f : ℕ → ℕ → Fin k, ∃ H ⊆ X, Finset.IsKSLarge α H ∧ IsFinsetFallowOn f H := Iff.rfl

/-- Diagonal Fallow Erdős–Moser largeness ($\fEM$-$\alpha$-largeness): `X` is
$\fEM_{\min X}$-$\alpha$-large whenever `X` is nonempty. -/
def IsFEMDiagLarge (α : Ordinal.{u}) (X : Finset ℕ) : Prop :=
  ∀ hX : X.Nonempty, IsFEMLarge (X.min' hX) α X

/-- Simplification characterization of `IsFEMDiagLarge`. -/
@[simp, grind =]
theorem isFEMDiagLarge_iff {α : Ordinal.{u}} {X : Finset ℕ} :
    IsFEMDiagLarge α X ↔
      ∀ hX : X.Nonempty, ∀ f : ℕ → ℕ → Fin (X.min' hX),
        ∃ H ⊆ X, Finset.IsKSLarge α H ∧ IsFinsetFallowOn f H := Iff.rfl

/-- For nonempty `X`, `IsFEMDiagLarge α X` is equivalent to `IsFEMLarge (X.min' hX) α X`. -/
theorem isFEMDiagLarge_iff_isFEMLarge {α : Ordinal.{u}} {X : Finset ℕ} (hX : X.Nonempty) :
    IsFEMDiagLarge α X ↔ IsFEMLarge (X.min' hX) α X :=
  ⟨fun h ↦ h hX, fun h _ ↦ h⟩

/-- Upward superset closure of `IsFEMLarge`. -/
theorem IsFEMLarge.mono_subset {k : ℕ} {α : Ordinal.{u}} {X Y : Finset ℕ}
    (hXY : X ⊆ Y) (hX : IsFEMLarge k α X) : IsFEMLarge k α Y := by
  intro f
  obtain ⟨H, hHX, hH, hfal⟩ := hX f
  exact ⟨H, hHX.trans hXY, hH, hfal⟩

/-- Reducing the number of colors preserves `IsFEMLarge`. -/
theorem IsFEMLarge.mono_colors {k₁ k₂ : ℕ} {α : Ordinal.{u}} {X : Finset ℕ}
    (hk : k₁ ≤ k₂) (h : IsFEMLarge k₂ α X) : IsFEMLarge k₁ α X := by
  intro f
  obtain ⟨H, hHX, hH, hfal⟩ := h (fun x y ↦ Fin.castLE hk (f x y))
  refine ⟨H, hHX, hH, fun x hx y hy z hz hxy hyz ↦ ?_⟩
  rcases hfal x hx y hy z hz hxy hyz with h1 | h2
  · exact Or.inl (Fin.castLE_injective hk h1)
  · exact Or.inr (Fin.castLE_injective hk h2)

/-- Upward superset closure of `IsFEMDiagLarge` for nonempty subsets `X ⊆ Y`. -/
theorem IsFEMDiagLarge.mono_subset_of_nonempty {α : Ordinal.{u}} {X Y : Finset ℕ}
    (hX_ne : X.Nonempty) (hXY : X ⊆ Y) (hX : IsFEMDiagLarge α X) : IsFEMDiagLarge α Y := by
  intro hY_ne
  have hmin : Y.min' hY_ne ≤ X.min' hX_ne := Finset.min'_le Y _ (hXY (X.min'_mem hX_ne))
  exact ((hX hX_ne).mono_colors hmin).mono_subset hXY

/-- Every $\RT^2_k$-$\alpha$-large set is $\fEM_k$-$\alpha$-large. -/
theorem IsRT2Large.isFEMLarge {k : ℕ} {α : Ordinal.{u}} {X : Finset ℕ}
    (h : IsRT2Large k α X) : IsFEMLarge k α X := by
  intro f
  obtain ⟨H, hHX, hH, hhom⟩ := h f
  exact ⟨H, hHX, hH, hhom.isFinsetFallowOn⟩

/-- Every $\RT^2$-$\alpha$-large set is $\fEM$-$\alpha$-large. -/
theorem IsRT2DiagLarge.isFEMDiagLarge {α : Ordinal.{u}} {X : Finset ℕ}
    (h : IsRT2DiagLarge α X) : IsFEMDiagLarge α X :=
  fun hX ↦ (h hX).isFEMLarge

/-- Every $\fEM_k$-$\alpha$-large set (`1 ≤ k`, $\alpha < \varepsilon_0$) is $\alpha$-large. -/
theorem IsFEMLarge.isKSLarge {k : ℕ} {α : Ordinal.{u}} {X : Finset ℕ}
    (hk : 1 ≤ k) (hα : α < Ordinal.epsilon.{u} 0) (h : IsFEMLarge k α X) :
    Finset.IsKSLarge α X := by
  obtain ⟨H, hHX, hH, _⟩ := h (fun _ _ ↦ ⟨0, hk⟩)
  exact hH.mono_subset hα hHX

/-- Every finite set is $\fEM_k$-$0$-large. -/
theorem isFEMLarge_zero (k : ℕ) (X : Finset ℕ) : IsFEMLarge k (0 : Ordinal.{u}) X :=
  (isRT2Large_zero k X).isFEMLarge

/-- A finite set `X : Finset ℕ` is $\trRT^2_k$-$\alpha$-large if every `X`-transitive
`k`-coloring `f : ℕ → ℕ → Fin k` admits an $\alpha$-large pair-homogeneous subset `H ⊆ X`. -/
def IsTrRT2Large (k : ℕ) (α : Ordinal.{u}) (X : Finset ℕ) : Prop :=
  ∀ f : ℕ → ℕ → Fin k, IsFinsetTransitiveOn f X →
    ∃ H ⊆ X, Finset.IsKSLarge α H ∧ IsPairHomogeneous f H

/-- Definitional unfolding of `IsTrRT2Large`. -/
theorem isTrRT2Large_def (k : ℕ) (α : Ordinal.{u}) (X : Finset ℕ) :
    IsTrRT2Large k α X =
      ∀ f : ℕ → ℕ → Fin k, IsFinsetTransitiveOn f X →
        ∃ H ⊆ X, Finset.IsKSLarge α H ∧ IsPairHomogeneous f H := rfl

/-- Simplification characterization of `IsTrRT2Large`. -/
@[simp, grind =]
theorem isTrRT2Large_iff {k : ℕ} {α : Ordinal.{u}} {X : Finset ℕ} :
    IsTrRT2Large k α X ↔
      ∀ f : ℕ → ℕ → Fin k, IsFinsetTransitiveOn f X →
        ∃ H ⊆ X, Finset.IsKSLarge α H ∧ IsPairHomogeneous f H := Iff.rfl

/-- Upward superset closure of `IsTrRT2Large`. -/
theorem IsTrRT2Large.mono_subset {k : ℕ} {α : Ordinal.{u}} {X Y : Finset ℕ}
    (hXY : X ⊆ Y) (hX : IsTrRT2Large k α X) : IsTrRT2Large k α Y := by
  intro f hfY
  obtain ⟨H, hHX, hH, hhom⟩ := hX f (hfY.subset hXY)
  exact ⟨H, hHX.trans hXY, hH, hhom⟩

/-- Reducing the number of colors preserves `IsTrRT2Large`. -/
theorem IsTrRT2Large.mono_colors {k₁ k₂ : ℕ} {α : Ordinal.{u}} {X : Finset ℕ}
    (hk : k₁ ≤ k₂) (h : IsTrRT2Large k₂ α X) : IsTrRT2Large k₁ α X := by
  intro f hf
  have hf' : IsFinsetTransitiveOn (fun x y ↦ Fin.castLE hk (f x y)) X :=
    fun x hx y hy z hz hxy hyz heq ↦
      congrArg (Fin.castLE hk) (hf x hx y hy z hz hxy hyz (Fin.castLE_injective hk heq))
  obtain ⟨H, hHX, hH, c₂, hc₂⟩ := h (fun x y ↦ Fin.castLE hk (f x y)) hf'
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
  · exact Fin.elim0 (f 0 0)
  · refine ⟨H, hHX, hH, ?_⟩
    by_cases hne : ∃ x ∈ H, ∃ y ∈ H, x < y
    · obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hne
      refine ⟨f x₀ y₀, fun x hx y hy hxy ↦ Fin.castLE_injective hk ?_⟩
      exact (hc₂ x hx y hy hxy).trans (hc₂ x₀ hx₀ y₀ hy₀ hxy₀).symm
    · push Not at hne
      exact ⟨⟨0, hk₁⟩, fun x hx y hy hxy ↦ absurd hxy (not_lt.mpr (hne x hx y hy))⟩

/-- Every $\RT^2_k$-$\alpha$-large set is $\trRT^2_k$-$\alpha$-large. -/
theorem IsRT2Large.isTrRT2Large {k : ℕ} {α : Ordinal.{u}} {X : Finset ℕ}
    (h : IsRT2Large k α X) : IsTrRT2Large k α X :=
  fun f _ ↦ h f

/-- Every $\trRT^2_k$-$\alpha$-large set (`1 ≤ k`, $\alpha < \varepsilon_0$) is $\alpha$-large. -/
theorem IsTrRT2Large.isKSLarge {k : ℕ} {α : Ordinal.{u}} {X : Finset ℕ}
    (hk : 1 ≤ k) (hα : α < Ordinal.epsilon.{u} 0) (h : IsTrRT2Large k α X) :
    Finset.IsKSLarge α X := by
  have htr : IsFinsetTransitiveOn (fun _ _ : ℕ ↦ (⟨0, hk⟩ : Fin k)) X :=
    fun _ _ _ _ _ _ _ _ _ ↦ rfl
  obtain ⟨H, hHX, hH, _⟩ := h _ htr
  exact hH.mono_subset hα hHX

/-- Every finite set is $\trRT^2_k$-$0$-large. -/
theorem isTrRT2Large_zero (k : ℕ) (X : Finset ℕ) : IsTrRT2Large k (0 : Ordinal.{u}) X :=
  (isRT2Large_zero k X).isTrRT2Large

/-- A finite set `X : Finset ℕ` is $\ADS$-$\alpha$-large if it is $\trRT^2_2$-$\alpha$-large. -/
def IsADSLarge (α : Ordinal.{u}) (X : Finset ℕ) : Prop :=
  IsTrRT2Large 2 α X

/-- Definitional unfolding of `IsADSLarge`. -/
theorem isADSLarge_def (α : Ordinal.{u}) (X : Finset ℕ) :
    IsADSLarge α X = IsTrRT2Large 2 α X := rfl

/-- Upward superset closure of `IsADSLarge`. -/
theorem IsADSLarge.mono_subset {α : Ordinal.{u}} {X Y : Finset ℕ}
    (hXY : X ⊆ Y) (hX : IsADSLarge α X) : IsADSLarge α Y :=
  IsTrRT2Large.mono_subset hXY hX

/-- Every $\RT^2_2$-$\alpha$-large set is $\ADS$-$\alpha$-large. -/
theorem IsRT2Large.isADSLarge {α : Ordinal.{u}} {X : Finset ℕ}
    (h : IsRT2Large 2 α X) : IsADSLarge α X :=
  h.isTrRT2Large

/-- Every $\ADS$-$\alpha$-large set ($\alpha < \varepsilon_0$) is $\alpha$-large. -/
theorem IsADSLarge.isKSLarge {α : Ordinal.{u}} {X : Finset ℕ}
    (hα : α < Ordinal.epsilon.{u} 0) (h : IsADSLarge α X) :
    Finset.IsKSLarge α X :=
  IsTrRT2Large.isKSLarge (by decide) hα h

/-- Every finite set is $\ADS$-$0$-large. -/
@[simp]
theorem isADSLarge_zero (X : Finset ℕ) : IsADSLarge (0 : Ordinal.{u}) X :=
  isTrRT2Large_zero 2 X

end FEMAndTransitiveLargeness

end Papers.arxiv_2602_08778
