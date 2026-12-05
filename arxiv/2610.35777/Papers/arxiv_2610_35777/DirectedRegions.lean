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

public import Papers.arxiv_2610_35777.LegCharacterization
public import Papers.arxiv_2610_35777.PStability

/-!
# Fully Graphic Directed Regions

Section 5.2 (`\label{sec:fully-direct}`) of Erdős, Lippner, Nevo, and Soukup (`arXiv:2610.35777`):

1. **Formula `\eqref{eq:PD1}` (`φ₃`) vs `\eqref{eq:alakit}` (`φ₃'`)**: integer predicates
   `satisfiesPD1`, `satisfiesAlakitPrinted`, and `satisfiesAlakitRepaired`, genuine `F₀`-free
   graphic counterexample `alakitPrinted_not_imp_pd1_counterexample` for `n ≠ m`, and sharp repairs
   `satisfiesAlakitRepaired_imp_pd1` and `satisfiesAlakitPrinted_imp_pd1_of_eq`.
2. **Non-fully-graphic region example (`L2058–2070`)**: `exampleC1` (non-digraphic) and `exampleC2`
   (digraphic for `1 ≤ k`, `4 * k + 2 ≤ n`) in the same simple and very simple directed region
   satisfying `\eqref{eq:alakit}` and `\eqref{eq:PD1}`, plus `exampleC2 n 0 = exampleC1 n 0`.
3. **Extremal sufficient conditions (`\label{lem:DILEG}`)**: all six integer conditions implying
   `IsFullyFFreeGraphic (simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f)`.
4. **Very simple fully graphic directed regions (`\label{th:ELP}`, `\label{eq:PD3'}`) and remark**:
   full `F`-free graphicality under `\eqref{eq:PD3'}`, pure directed corollary (`m = n = f`), both
   directions of the `φ₃''` vs `φ₃'` remark, nonempty intended-domain witnesses, and end-to-end
   `(n * m)^5` perturbation corollaries.

### Formalization conventions

- Subtraction-bearing parameter inequalities in `\eqref{eq:PD1}`, `\eqref{eq:alakit}`,
  `\label{lem:DILEG}`, and `\label{th:ELP}` are stated over `ℤ` via `(· : ℤ)` casts.
- In the Example (`L2058–2070`), `1 ≤ k` is explicit since at `k = 0` the length-`2 * k` blocks
  vanish and `exampleC2 n 0 = exampleC1 n 0` is non-digraphic (`not_isDigraphic_exampleC2_zero`).

## Main declarations

In `namespace Papers.«arxiv-2610.35777»`:
- `isFFreeGraphic_canonicalMatching_self_iff`, `isFullyFFreeGraphic_simpleFFreeRegion_comm`,
  `isFullyFFreeGraphic_verySimpleFFreeRegion_comm`
- `satisfiesPD1`, `satisfiesAlakitPrinted`, `satisfiesAlakitRepaired`,
  `alakitPrinted_not_imp_pd1_counterexample`, `satisfiesAlakitRepaired_imp_pd1`,
  `satisfiesAlakitPrinted_imp_pd1_of_eq`
- `exampleC1`, `exampleC2`, `exampleC2_zero_eq_exampleC1`, `not_isDigraphic_exampleC1`,
  `isDigraphic_exampleC2`, `example_alakit_region_not_fullyFFreeGraphic`
- `isFullyFFreeGraphic_of_dileg_{left,right,eq_delta₁,eq_gamma₁,eq_delta₂,eq_gamma₂}`,
  `isFullyFFreeGraphic_simpleFFreeRegion_of_dileg`
- `satisfiesPD3Prime`, `isFullyFFreeGraphic_verySimpleFFreeRegion_of_elp`, `isDigraphic_of_elp`,
  `satisfiesAlakitPrinted_imp_pd3Prime`, `satisfiesAlakitRepaired_imp_pd3Prime`,
  `elp_strictly_extends_alakit_family`, `alakit_not_imp_elp_small_min_witness`,
  `alakit_not_imp_elp_large_max_witness`, `elp_asymmetric_nonempty_witness`,
  `perturbationRatio_le_of_elp`, `isPolyStableWith_verySimpleFFreeRegion_of_elp`

## Source correspondence

- `paper2-arXiv.tex`, Section 5.2 (`\label{sec:fully-direct}`):
  - `\label{eq:PD1}`, `\label{eq:alakit}` (`L2037–2057`): `satisfiesPD1`, `satisfiesAlakitPrinted`,
    `satisfiesAlakitRepaired`, `alakitPrinted_not_imp_pd1_counterexample`,
    `satisfiesAlakitRepaired_imp_pd1`, `satisfiesAlakitPrinted_imp_pd1_of_eq`.
  - Example (`L2058–2070`): `exampleC1`, `exampleC2`, `not_isDigraphic_exampleC1`,
    `isDigraphic_exampleC2`, `example_alakit_region_not_fullyFFreeGraphic`.
  - `\label{lem:DILEG}`, `\label{eq:Dstrong2}`, `\label{eq:Dstrong2b}`, `\label{eq:Dweakeralpha}`,
    `\label{eq:Dweakeralpha2}` (`L2086–2144`): `isFullyFFreeGraphic_simpleFFreeRegion_of_dileg`.
  - `\label{th:ELP}`, `\label{eq:PD3'}` (`L2073–2078`, `L2147–2191`) and Remark (`L2079–2082`):
    `satisfiesPD3Prime`, `isFullyFFreeGraphic_verySimpleFFreeRegion_of_elp`, `isDigraphic_of_elp`,
    `satisfiesAlakitPrinted_imp_pd3Prime`, `satisfiesAlakitRepaired_imp_pd3Prime`,
    `elp_strictly_extends_alakit_family`, `alakit_not_imp_elp_small_min_witness`,
    `alakit_not_imp_elp_large_max_witness`, `elp_asymmetric_nonempty_witness`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2610_35777

open SimpleGraph

/-! ### 1. Pure Digraph Bridge and Formula `φ₃` vs `φ₃'` -/

section AlakitAndDigraphBridge

private def canonicalSelfEquiv (n : ℕ) :
    Fin n ≃ Fin n ⊕ UnpairedRight (Fin n) (canonicalMatching n n n) where
  toFun i := .inl i
  invFun | .inl i => i | .inr w => (w.not_mem w.val ⟨rfl, w.val.2⟩).elim
  left_inv _ := rfl
  right_inv | .inl _ => rfl | .inr w => (w.not_mem w.val ⟨rfl, w.val.2⟩).elim

/-- On `Fin n × Fin n` with diagonal forbidden matching `canonicalMatching n n n`, `F`-free
bipartite graphicality coincides with loopless directed graphicality `Digraph.IsDigraphic`. -/
@[simp, grind =] theorem isFFreeGraphic_canonicalMatching_self_iff (n : ℕ) (C D : Fin n → ℕ) :
    IsFFreeGraphic C D (canonicalMatching n n n) ↔ Digraph.IsDigraphic C D := by
  have hPM := isPartialMatching_canonicalMatching n n n
  rw [isFFreeGraphic_iff_isDigraphic C D hPM,
    ← Digraph.isDigraphic_comp_equiv (canonicalSelfEquiv n)]
  have hout : ppbgOutDeg C (canonicalMatching n n n) ∘ canonicalSelfEquiv n = C := rfl
  have hin : ppbgInDeg D (canonicalMatching n n n) ∘ canonicalSelfEquiv n = D := by
    ext i; exact ppbgInDeg_inl_of_mem hPM D (u := i) (w := i) ⟨rfl, i.2⟩
  rw [hout, hin]

private lemma swap_image_involutive {U W : Type*} (F : Set (U × W)) :
    Prod.swap '' (Prod.swap '' F) = F := by ext ⟨_, _⟩; simp

/-- Exchanging vertex classes preserves full `F`-free graphicality of `simpleFFreeRegion`. -/
theorem isFullyFFreeGraphic_simpleFFreeRegion_comm (s n γ₁ γ₂ m δ₁ δ₂ f : ℕ) :
    IsFullyFFreeGraphic (simpleFFreeRegion s m δ₁ δ₂ n γ₁ γ₂ f) ↔
      IsFullyFFreeGraphic (simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f) := by
  have hdir : ∀ {a γa₁ γa₂ b δb₁ δb₂ : ℕ},
      IsFullyFFreeGraphic (simpleFFreeRegion s a γa₁ γa₂ b δb₁ δb₂ f) →
        IsFullyFFreeGraphic (simpleFFreeRegion s b δb₁ δb₂ a γa₁ γa₂ f) := by
    intro a γa₁ γa₂ b δb₁ δb₂ h ⟨D, C, F⟩ ht
    rw [mem_simpleFFreeRegion_iff, mem_basicFFreeRegion_iff] at ht
    rcases ht with ⟨hPM, hcard, hδb₁, hγa₁, hDb, hCb, hDs, hCs⟩
    refine swap_image_involutive F ▸ (h (C, D, Prod.swap '' F) ?_).symm
    exact mem_simpleFFreeRegion_iff.mpr ⟨(isPartialMatching_swap_iff F).mpr hPM,
      (ncard_swap F).trans hcard, mem_basicFFreeRegion_iff.mpr ⟨hγa₁, hδb₁, hCb, hDb, hCs, hDs⟩⟩
  exact ⟨hdir, hdir⟩

/-- Exchanging vertex classes preserves full `F`-free graphicality of `verySimpleFFreeRegion`. -/
theorem isFullyFFreeGraphic_verySimpleFFreeRegion_comm (n γ₁ γ₂ m δ₁ δ₂ f : ℕ) :
    IsFullyFFreeGraphic (verySimpleFFreeRegion m δ₁ δ₂ n γ₁ γ₂ f) ↔
      IsFullyFFreeGraphic (verySimpleFFreeRegion n γ₁ γ₂ m δ₁ δ₂ f) := by
  have hdir : ∀ {a γa₁ γa₂ b δb₁ δb₂ : ℕ},
      IsFullyFFreeGraphic (verySimpleFFreeRegion a γa₁ γa₂ b δb₁ δb₂ f) →
        IsFullyFFreeGraphic (verySimpleFFreeRegion b δb₁ δb₂ a γa₁ γa₂ f) := by
    intro a γa₁ γa₂ b δb₁ δb₂ h t ht
    rcases mem_verySimpleFFreeRegion_iff.mp ht with ⟨s, ⟨hlo, hhi⟩, hts⟩
    refine (isFullyFFreeGraphic_simpleFFreeRegion_comm s b δb₁ δb₂ a γa₁ γa₂ f).mp (fun q hq ↦ ?_)
      t hts
    exact h q (mem_verySimpleFFreeRegion_iff.mpr
      ⟨s, ⟨by simpa [max_comm] using hlo, by simpa [min_comm] using hhi⟩, hq⟩)
  exact ⟨hdir, hdir⟩

/-- Condition `φ₃` stated over `ℤ` with `cardX = |X| = n + m - |F|`. -/
def satisfiesPD1 (cardX γ₁ γ₂ δ₁ δ₂ : ℕ) : Prop :=
  ((γ₁ : ℤ) - γ₂) * ((δ₁ : ℤ) - δ₂) ≤ (2 - (cardX : ℤ)) +
    max ((γ₂ : ℤ) * ((cardX : ℤ) - δ₁ - 1) + δ₂ + γ₁)
      ((δ₂ : ℤ) * ((cardX : ℤ) - γ₁ - 1) + γ₂ + δ₁)

@[grind =] lemma satisfiesPD1_def (cardX γ₁ γ₂ δ₁ δ₂ : ℕ) :
    satisfiesPD1 cardX γ₁ γ₂ δ₁ δ₂ ↔ ((γ₁ : ℤ) - γ₂) * ((δ₁ : ℤ) - δ₂) ≤ (2 - (cardX : ℤ)) +
      max ((γ₂ : ℤ) * ((cardX : ℤ) - δ₁ - 1) + δ₂ + γ₁)
        ((δ₂ : ℤ) * ((cardX : ℤ) - γ₁ - 1) + γ₂ + δ₁) := Iff.rfl

/-- Printed condition `φ₃'` subtracting `m` in branch 1 and `n` in branch 2. -/
def satisfiesAlakitPrinted (n m γ₁ γ₂ δ₁ δ₂ : ℕ) : Prop :=
  ((γ₁ : ℤ) - γ₂) * ((δ₁ : ℤ) - δ₂) ≤ 2 +
    max ((γ₂ : ℤ) * ((n : ℤ) - δ₁ - 1) + δ₂ + γ₁ - m)
      ((δ₂ : ℤ) * ((m : ℤ) - γ₁ - 1) + γ₂ + δ₁ - n)

@[grind =] lemma satisfiesAlakitPrinted_def (n m γ₁ γ₂ δ₁ δ₂ : ℕ) :
    satisfiesAlakitPrinted n m γ₁ γ₂ δ₁ δ₂ ↔ ((γ₁ : ℤ) - γ₂) * ((δ₁ : ℤ) - δ₂) ≤ 2 +
      max ((γ₂ : ℤ) * ((n : ℤ) - δ₁ - 1) + δ₂ + γ₁ - m)
        ((δ₂ : ℤ) * ((m : ℤ) - γ₁ - 1) + γ₂ + δ₁ - n) := Iff.rfl

/-- Repaired condition `φ₃'` replacing `- m` by `- n` in branch 1 and `- n` by `- m` in branch 2. -/
def satisfiesAlakitRepaired (n m γ₁ γ₂ δ₁ δ₂ : ℕ) : Prop :=
  ((γ₁ : ℤ) - γ₂) * ((δ₁ : ℤ) - δ₂) ≤ 2 +
    max ((γ₂ : ℤ) * ((n : ℤ) - δ₁ - 1) + δ₂ + γ₁ - n)
      ((δ₂ : ℤ) * ((m : ℤ) - γ₁ - 1) + γ₂ + δ₁ - m)

@[grind =] lemma satisfiesAlakitRepaired_def (n m γ₁ γ₂ δ₁ δ₂ : ℕ) :
    satisfiesAlakitRepaired n m γ₁ γ₂ δ₁ δ₂ ↔ ((γ₁ : ℤ) - γ₂) * ((δ₁ : ℤ) - δ₂) ≤ 2 +
      max ((γ₂ : ℤ) * ((n : ℤ) - δ₁ - 1) + δ₂ + γ₁ - n)
        ((δ₂ : ℤ) * ((m : ℤ) - γ₁ - 1) + γ₂ + δ₁ - m) := Iff.rfl

/-- When `n = m`, `satisfiesAlakitPrinted` and `satisfiesAlakitRepaired` coincide. -/
theorem satisfiesAlakitPrinted_iff_repaired_of_eq {n m γ₁ γ₂ δ₁ δ₂ : ℕ} (hnm : n = m) :
    satisfiesAlakitPrinted n m γ₁ γ₂ δ₁ δ₂ ↔ satisfiesAlakitRepaired n m γ₁ γ₂ δ₁ δ₂ := by
  subst hnm; rfl

/-- Genuine-carrier counterexample to `satisfiesAlakitPrinted ⇒ satisfiesPD1` for `n ≠ m`: on
`(n = 6, m = 4, f = 4, |X| = 6, γ₁ = 3, γ₂ = 1, δ₁ = 3, δ₂ = 1, s = 8)`, all standing region
assumptions hold and `(![2, 2, 1, 1, 1, 1], ![2, 2, 2, 2], canonicalMatching 6 4 4)` is an
`F₀`-free graphic triple in `verySimpleFFreeRegion 6 3 1 4 3 1 4`, yet `satisfiesAlakitPrinted`
holds while `satisfiesPD1` fails. -/
theorem alakitPrinted_not_imp_pd1_counterexample :
    let C : Fin 6 → ℕ := ![2, 2, 1, 1, 1, 1]; let D : Fin 4 → ℕ := ![2, 2, 2, 2]
    let F₀ : Set (Fin 6 × Fin 4) := canonicalMatching 6 4 4
    4 ≤ 6 ∧ (0 < 1 ∧ 1 < 3 ∧ 3 + 1 ≤ 4) ∧ (0 < 1 ∧ 1 < 3 ∧ 3 + 1 ≤ 6) ∧
      4 ≤ min 6 4 ∧ (max (6 * 1) (4 * 1) < 8 ∧ 8 < min (6 * 3) (4 * 3)) ∧
      IsBidegreeSeq C D ∧ (C, D, F₀) ∈ simpleFFreeRegion 8 6 3 1 4 3 1 4 ∧
      (C, D, F₀) ∈ verySimpleFFreeRegion 6 3 1 4 3 1 4 ∧ IsFFreeGraphic C D F₀ ∧
      satisfiesAlakitPrinted 6 4 3 1 3 1 ∧ ¬ satisfiesPD1 (6 + 4 - 4) 3 1 3 1 := by
  intro C D F₀
  have hC_anti : Antitone C := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [C]
  have hCD : IsBidegreeSeq C D :=
    ⟨fun i ↦ by fin_cases i <;> decide, fun j ↦ by fin_cases j <;> decide, by decide⟩
  have hsimp : (C, D, F₀) ∈ simpleFFreeRegion 8 6 3 1 4 3 1 4 :=
    mem_simpleFFreeRegion_iff.mpr ⟨isPartialMatching_canonicalMatching 6 4 4,
      ncard_canonicalMatching (n := 6) (m := 4) (f := 4) (by decide),
      mem_basicFFreeRegion_iff.mpr ⟨by decide, by decide, fun i ↦ by fin_cases i <;> decide,
        fun j ↦ by fin_cases j <;> decide, by decide, by decide⟩⟩
  have hvsimp : (C, D, F₀) ∈ verySimpleFFreeRegion 6 3 1 4 3 1 4 :=
    mem_verySimpleFFreeRegion_iff.mpr ⟨8, ⟨by decide, by decide⟩, hsimp⟩
  have hgraph : IsFFreeGraphic C D F₀ := by
    rw [isFFreeGraphic_canonicalMatching_iff_berger hC_anti D (by decide)]
    refine ⟨by decide, fun k hk ↦ ?_⟩
    have := hk.1; have := hk.2.1; interval_cases k <;> decide
  exact ⟨by decide, ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    by decide, ⟨by decide, by decide⟩, hCD, hsimp, hvsimp, hgraph,
    by rw [satisfiesAlakitPrinted_def]; decide, by rw [satisfiesPD1_def]; decide⟩

/-- **Sharp repair of `satisfiesAlakitPrinted ⇒ satisfiesPD1`**: when `1 ≤ γ₂`, `1 ≤ δ₂`, and
`f ≤ min n m`, `satisfiesAlakitRepaired n m γ₁ γ₂ δ₁ δ₂` implies
`satisfiesPD1 (n + m - f) γ₁ γ₂ δ₁ δ₂`. -/
theorem satisfiesAlakitRepaired_imp_pd1 {n m f γ₁ γ₂ δ₁ δ₂ : ℕ}
    (hγ₂ : 1 ≤ γ₂) (hδ₂ : 1 ≤ δ₂) (hf : f ≤ min n m)
    (h : satisfiesAlakitRepaired n m γ₁ γ₂ δ₁ δ₂) : satisfiesPD1 (n + m - f) γ₁ γ₂ δ₁ δ₂ := by
  have hfn : f ≤ n := hf.trans (min_le_left n m)
  have hfm : f ≤ m := hf.trans (min_le_right n m)
  have hX : ((n + m - f : ℕ) : ℤ) = (n : ℤ) + m - f := by omega
  rw [satisfiesAlakitRepaired_def] at h; rw [satisfiesPD1_def, hX]
  rcases le_max_iff.mp (by linarith :
      ((γ₁ : ℤ) - γ₂) * ((δ₁ : ℤ) - δ₂) - 2 ≤ _) with h1 | h2
  · have hmono : 0 ≤ ((γ₂ : ℤ) - 1) * ((m : ℤ) - f) := mul_nonneg (by omega) (by omega)
    have hm1 := le_max_left ((γ₂ : ℤ) * ((n : ℤ) + m - f - δ₁ - 1) + δ₂ + γ₁)
      ((δ₂ : ℤ) * ((n : ℤ) + m - f - γ₁ - 1) + γ₂ + δ₁)
    linarith
  · have hmono : 0 ≤ ((δ₂ : ℤ) - 1) * ((n : ℤ) - f) := mul_nonneg (by omega) (by omega)
    have hm2 := le_max_right ((γ₂ : ℤ) * ((n : ℤ) + m - f - δ₁ - 1) + δ₂ + γ₁)
      ((δ₂ : ℤ) * ((n : ℤ) + m - f - γ₁ - 1) + γ₂ + δ₁)
    linarith

/-- **Sharp domain restriction of printed `satisfiesAlakitPrinted ⇒ satisfiesPD1`**: when `n = m`,
`1 ≤ γ₂`, `1 ≤ δ₂`, and `f ≤ min n m`, `satisfiesAlakitPrinted n m γ₁ γ₂ δ₁ δ₂` implies
`satisfiesPD1 (n + m - f) γ₁ γ₂ δ₁ δ₂`. -/
theorem satisfiesAlakitPrinted_imp_pd1_of_eq {n m f γ₁ γ₂ δ₁ δ₂ : ℕ}
    (hnm : n = m) (hγ₂ : 1 ≤ γ₂) (hδ₂ : 1 ≤ δ₂) (hf : f ≤ min n m)
    (h : satisfiesAlakitPrinted n m γ₁ γ₂ δ₁ δ₂) : satisfiesPD1 (n + m - f) γ₁ γ₂ δ₁ δ₂ :=
  satisfiesAlakitRepaired_imp_pd1 hγ₂ hδ₂ hf ((satisfiesAlakitPrinted_iff_repaired_of_eq hnm).mp h)

end AlakitAndDigraphBridge

/-! ### 2. Example: Non-Fully-Graphic Region Satisfying `\eqref{eq:alakit}` -/

section NonFullyGraphicExample

private lemma card_filter_lt {n a : ℕ} (ha : a ≤ n) :
    #(univ.filter fun i : Fin n ↦ i.1 < a) = a := by
  have hbij : (univ.filter fun i : Fin n ↦ i.1 < a) = univ.map (Fin.castLEEmb ha) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma card_filter_Ico {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    #(univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < b) = b - a := by
  have hsub : (univ.filter fun i : Fin n ↦ i.1 < a) ⊆ univ.filter fun i : Fin n ↦ i.1 < b :=
    fun i hi ↦ by simp only [mem_filter, mem_univ, true_and] at hi ⊢; omega
  have hsdiff : (univ.filter fun i : Fin n ↦ i.1 < b) \ (univ.filter fun i : Fin n ↦ i.1 < a) =
      univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < b := by
    ext i; simp only [mem_sdiff, mem_filter, mem_univ, true_and]; omega
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [hsdiff, card_filter_lt (hab.trans hb), card_filter_lt hb] at hcard; omega

private lemma sum_Ico_add {n a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (g : Fin n → ℕ) :
    (∑ i : Fin n with a ≤ i.1 ∧ i.1 < c, g i) =
      (∑ i : Fin n with a ≤ i.1 ∧ i.1 < b, g i) + ∑ i : Fin n with b ≤ i.1 ∧ i.1 < c, g i := by
  rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega)]
  exact Finset.sum_congr (by ext i; simp only [mem_union, mem_filter, mem_univ, true_and]; omega)
    fun _ _ ↦ rfl

private lemma sum_Ico_const {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) {g : Fin n → ℕ} (v : ℕ)
    (hg : ∀ i : Fin n, a ≤ i.1 → i.1 < b → g i = v) :
    (∑ i : Fin n with a ≤ i.1 ∧ i.1 < b, g i) = (b - a) * v := by
  rw [Finset.sum_congr rfl fun i hi ↦ hg i (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2,
    Finset.sum_const, smul_eq_mul, card_filter_Ico hab hb]

private lemma sum_lt_const {n b : ℕ} (hb : b ≤ n) {g : Fin n → ℕ} (v : ℕ)
    (hg : ∀ i : Fin n, i.1 < b → g i = v) : (∑ i : Fin n with i.1 < b, g i) = b * v := by
  rw [Finset.sum_congr rfl fun i hi ↦ hg i (mem_filter.mp hi).2,
    Finset.sum_const, smul_eq_mul, card_filter_lt hb]

private lemma sum_ge_const {n a : ℕ} (ha : a ≤ n) {g : Fin n → ℕ} (v : ℕ)
    (hg : ∀ i : Fin n, a ≤ i.1 → g i = v) : (∑ i : Fin n with a ≤ i.1, g i) = (n - a) * v := by
  rw [show (univ.filter fun i : Fin n ↦ a ≤ i.1) = univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < n
      by ext i; simp, sum_Ico_const ha le_rfl v (fun i h1 _ ↦ hg i h1)]

private lemma sum_lt_eq_Ico {n b : ℕ} (g : Fin n → ℕ) :
    (∑ i : Fin n with i.1 < b, g i) = ∑ i : Fin n with 0 ≤ i.1 ∧ i.1 < b, g i :=
  Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl

private lemma sum_ge_eq_Ico {n a : ℕ} (g : Fin n → ℕ) :
    (∑ i : Fin n with a ≤ i.1, g i) = ∑ i : Fin n with a ≤ i.1 ∧ i.1 < n, g i :=
  Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl

private lemma sum_univ_eq_Ico {n : ℕ} (g : Fin n → ℕ) :
    (∑ i : Fin n, g i) = ∑ i : Fin n with 0 ≤ i.1 ∧ i.1 < n, g i :=
  Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl

/-- First sequence `C₁ = D₁` in the balanced non-fully-graphic example: `n - 1` on `[0, n - 2k - 1)`
and `n - 2k - 2` on `[n - 2k - 1, n)`. -/
def exampleC1 (n k : ℕ) : Fin n → ℕ :=
  fun i ↦ if i.1 < n - 2 * k - 1 then n - 1 else n - 2 * k - 2

lemma exampleC1_def (n k : ℕ) :
    exampleC1 n k = fun i ↦ if i.1 < n - 2 * k - 1 then n - 1 else n - 2 * k - 2 := by
  unfold exampleC1; rfl

@[simp, grind =] theorem exampleC1_apply (n k : ℕ) (i : Fin n) :
    exampleC1 n k i = if i.1 < n - 2 * k - 1 then n - 1 else n - 2 * k - 2 := by
  unfold exampleC1; rfl

/-- Second sequence `C₂ = D₂` in the balanced non-fully-graphic example: `n - 1` on `[0, n - 4k -
1)`, `n - 2` on `[n - 4k - 1, n - 2k - 1)`, `n - 2k - 1` on `[n - 2k - 1, n - 1)`, and `n - 2k -
2` at `n - 1`. -/
def exampleC2 (n k : ℕ) : Fin n → ℕ :=
  fun i ↦ if i.1 < n - 4 * k - 1 then n - 1 else if i.1 < n - 2 * k - 1 then n - 2
    else if i.1 < n - 1 then n - 2 * k - 1 else n - 2 * k - 2

lemma exampleC2_def (n k : ℕ) :
    exampleC2 n k = fun i ↦ if i.1 < n - 4 * k - 1 then n - 1
      else if i.1 < n - 2 * k - 1 then n - 2 else if i.1 < n - 1 then n - 2 * k - 1
      else n - 2 * k - 2 := by unfold exampleC2; rfl

@[simp, grind =] theorem exampleC2_apply (n k : ℕ) (i : Fin n) :
    exampleC2 n k i = if i.1 < n - 4 * k - 1 then n - 1
      else if i.1 < n - 2 * k - 1 then n - 2 else if i.1 < n - 1 then n - 2 * k - 1
      else n - 2 * k - 2 := by unfold exampleC2; rfl

/-- At `k = 0`, `exampleC2 n 0` collapses to `exampleC1 n 0`. -/
@[simp] theorem exampleC2_zero_eq_exampleC1 (n : ℕ) : exampleC2 n 0 = exampleC1 n 0 := by
  ext i; simp; split_ifs <;> rfl

/-- `exampleC1 n k` is antitone for all `n` and `k`. -/
theorem exampleC1_antitone (n k : ℕ) : Antitone (exampleC1 n k) := by
  intro i j hij; simp only [exampleC1_apply]; split_ifs <;> omega

/-- Exact degree sum of `exampleC1 n k` when `2 * k + 2 ≤ n`. -/
theorem sum_exampleC1 {n k : ℕ} (hn : 2 * k + 2 ≤ n) :
    ∑ i : Fin n, exampleC1 n k i = (n - 2 * k - 1) * (n - 1) + (2 * k + 1) * (n - 2 * k - 2) := by
  rw [sum_univ_eq_Ico, sum_Ico_add (Nat.zero_le (n - 2 * k - 1)) (by omega),
    sum_Ico_const (Nat.zero_le _) (by omega) (n - 1) (fun i _ hi ↦ by simp [hi]),
    sum_Ico_const (by omega) le_rfl (n - 2 * k - 2) (fun i hi _ ↦ by simp [Nat.not_lt.mpr hi]),
    Nat.sub_zero, show n - (n - 2 * k - 1) = 2 * k + 1 by omega]

/-- Whenever `2 * k + 2 ≤ n`, `(exampleC1 n k, exampleC1 n k)` is not digraphic: Berger's
inequality fails at the drop index `r = n - 2 * k - 1`. -/
theorem not_isDigraphic_exampleC1 {n k : ℕ} (hn : 2 * k + 2 ≤ n) :
    ¬ Digraph.IsDigraphic (exampleC1 n k) (exampleC1 n k) := by
  rw [isDigraphic_iff_berger_drop (exampleC1_antitone n k) (exampleC1 n k)]
  rintro ⟨-, hberg⟩; set r := n - 2 * k - 1
  have hr1 : 1 ≤ r := by omega
  have hrn : r < n := by omega
  have hle := hberg r (by
    rw [Matrix.isDropIndex_iff_of_lt hr1 hrn, exampleC1_apply, exampleC1_apply]
    dsimp only; split_ifs <;> omega)
  rw [sum_lt_const hrn.le (n - 1) (fun i hi ↦ by simp [r, hi]),
    sum_lt_const hrn.le (r - 1) (fun i hi ↦ by rw [exampleC1_apply]; split_ifs <;> omega),
    sum_ge_const hrn.le (r - 1) (fun i hi ↦ by rw [exampleC1_apply]; split_ifs <;> omega),
    ← add_mul, Nat.add_sub_of_le hrn.le] at hle
  exact (not_le_of_gt (by zify [hr1, show 1 ≤ n by omega]; nlinarith)) hle

/-- Whenever `2 * k + 2 ≤ n`, `(exampleC1 n k, exampleC1 n k, canonicalMatching n n n)` is not
`F₀`-free graphic. -/
theorem not_isFFreeGraphic_exampleC1 {n k : ℕ} (hn : 2 * k + 2 ≤ n) :
    ¬ IsFFreeGraphic (exampleC1 n k) (exampleC1 n k) (canonicalMatching n n n) := by
  rw [isFFreeGraphic_canonicalMatching_self_iff]; exact not_isDigraphic_exampleC1 hn

/-- At `k = 0` (`2 ≤ n`), `(exampleC2 n 0, exampleC2 n 0)` is not digraphic. -/
theorem not_isDigraphic_exampleC2_zero {n : ℕ} (hn : 2 ≤ n) :
    ¬ Digraph.IsDigraphic (exampleC2 n 0) (exampleC2 n 0) := by
  rw [exampleC2_zero_eq_exampleC1]; exact not_isDigraphic_exampleC1 hn

/-- `exampleC2 n k` is antitone when `1 ≤ k` and `4 * k + 2 ≤ n`. -/
theorem exampleC2_antitone {n k : ℕ} (hk : 1 ≤ k) (hn : 4 * k + 2 ≤ n) :
    Antitone (exampleC2 n k) := by
  intro i j hij; simp only [exampleC2_apply]; split_ifs <;> omega

/-- Exact degree sum identity `∑ i, exampleC2 n k i = ∑ i, exampleC1 n k i` for `1 ≤ k` and
`4 * k + 2 ≤ n`. -/
theorem sum_exampleC2_eq_sum_exampleC1 {n k : ℕ} (hk : 1 ≤ k) (hn : 4 * k + 2 ≤ n) :
    ∑ i : Fin n, exampleC2 n k i = ∑ i : Fin n, exampleC1 n k i := by
  set r₁ := n - 4 * k - 1; set r₂ := n - 2 * k - 1; set r₃ := n - 1
  rw [sum_univ_eq_Ico, sum_Ico_add (Nat.zero_le r₁) (by omega : r₁ ≤ n),
    sum_Ico_add (by omega : r₁ ≤ r₂) (by omega : r₂ ≤ n),
    sum_Ico_add (by omega : r₂ ≤ r₃) (by omega : r₃ ≤ n),
    sum_Ico_const (Nat.zero_le r₁) (by omega) (n - 1) (fun i _ _ ↦ by
      rw [exampleC2_apply]; split_ifs <;> omega),
    sum_Ico_const (by omega) (by omega) (n - 2) (fun i _ _ ↦ by
      rw [exampleC2_apply]; split_ifs <;> omega),
    sum_Ico_const (by omega) (by omega) r₂ (fun i _ _ ↦ by
      rw [exampleC2_apply]; split_ifs <;> omega),
    sum_Ico_const (by omega) le_rfl (r₂ - 1) (fun i _ _ ↦ by
      rw [exampleC2_apply]; split_ifs <;> omega),
    sum_exampleC1 (by omega), Nat.sub_zero, show r₂ - r₁ = 2 * k by omega,
    show r₃ - r₂ = 2 * k by omega, show n - r₃ = 1 by omega]
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ r₂ by omega,
    show 2 * k ≤ n by omega, show 1 ≤ n - 2 * k by omega, show 2 ≤ n - 2 * k by omega]
  have hr1 : (r₁ : ℤ) = (n : ℤ) - 4 * k - 1 := by omega
  have hr2 : (r₂ : ℤ) = (n : ℤ) - 2 * k - 1 := by omega
  rw [hr1, hr2]; ring

private lemma exampleC2_dropIndex_cases {n k r : ℕ} (hk : 1 ≤ k) (hn : 4 * k + 2 ≤ n)
    (hr : Matrix.IsDropIndex (exampleC2 n k) r) :
    r = n - 4 * k - 1 ∨ r = n - 2 * k - 1 ∨ r = n - 1 ∨ r = n := by
  rw [Matrix.isDropIndex_iff] at hr
  rcases hr.2.2 with rfl | ⟨hr_lt, hdrop⟩
  · exact Or.inr (Or.inr (Or.inr rfl))
  · by_contra hno; push Not at hno
    change exampleC2 n k ⟨r, hr_lt⟩ < exampleC2 n k ⟨r - 1, by omega⟩ at hdrop
    rw [exampleC2_apply, exampleC2_apply] at hdrop
    dsimp only at hdrop; have := hr.1; split_ifs at hdrop <;> omega

/-- When `1 ≤ k` and `4 * k + 2 ≤ n`, `(exampleC2 n k, exampleC2 n k)` is digraphic by Berger's
theorem at the four drop indices `n - 4 * k - 1`, `n - 2 * k - 1`, `n - 1`, and `n`. -/
theorem isDigraphic_exampleC2 {n k : ℕ} (hk : 1 ≤ k) (hn : 4 * k + 2 ≤ n) :
    Digraph.IsDigraphic (exampleC2 n k) (exampleC2 n k) := by
  rw [isDigraphic_iff_berger_drop (exampleC2_antitone hk hn) (exampleC2 n k)]
  refine ⟨rfl, fun r hr ↦ ?_⟩
  set r₁ := n - 4 * k - 1; set r₂ := n - 2 * k - 1; set r₃ := n - 1
  have hr1z : (r₁ : ℤ) = (n : ℤ) - 4 * k - 1 := by omega
  have hr2z : (r₂ : ℤ) = (n : ℤ) - 2 * k - 1 := by omega
  rcases exampleC2_dropIndex_cases hk hn hr with hr_eq | hr_eq | hr_eq | hr_eq <;> rw [hr_eq]
  · rw [sum_lt_const (by omega) (n - 1) (fun i _ ↦ by rw [exampleC2_apply]; split_ifs; omega),
      sum_lt_const (by omega) (r₁ - 1) (fun i _ ↦ by rw [exampleC2_apply]; split_ifs; omega),
      sum_ge_const (by omega) r₁ (fun i _ ↦ by rw [exampleC2_apply]; split_ifs <;> omega),
      show n - r₁ = 4 * k + 1 by omega]
    zify [show 1 ≤ r₁ by omega, show 1 ≤ n by omega]; nlinarith
  · rw [sum_lt_eq_Ico, sum_Ico_add (Nat.zero_le r₁) (by omega : r₁ ≤ r₂),
      sum_Ico_const (Nat.zero_le r₁) (by omega) (n - 1) (fun i _ _ ↦ by
        rw [exampleC2_apply]; split_ifs <;> omega),
      sum_Ico_const (by omega) (by omega) (n - 2) (fun i _ _ ↦ by
        rw [exampleC2_apply]; split_ifs <;> omega),
      sum_lt_const (by omega) (r₂ - 1) (fun i _ ↦ by rw [exampleC2_apply]; split_ifs <;> omega),
      sum_ge_eq_Ico, sum_Ico_add (by omega : r₂ ≤ r₃) (by omega : r₃ ≤ n),
      sum_Ico_const (by omega) (by omega) r₂ (fun i _ _ ↦ by
        rw [exampleC2_apply]; split_ifs <;> omega),
      sum_Ico_const (by omega) le_rfl (r₂ - 1) (fun i _ _ ↦ by
        rw [exampleC2_apply]; split_ifs <;> omega),
      Nat.sub_zero, show r₂ - r₁ = 2 * k by omega, show r₃ - r₂ = 2 * k by omega,
      show n - r₃ = 1 by omega]
    zify [show 1 ≤ r₂ by omega, show 1 ≤ n by omega, show 2 ≤ n by omega]; nlinarith
  · rw [sum_lt_eq_Ico, sum_Ico_add (Nat.zero_le r₁) (by omega : r₁ ≤ r₃),
      sum_Ico_add (by omega : r₁ ≤ r₂) (by omega : r₂ ≤ r₃),
      sum_Ico_const (Nat.zero_le r₁) (by omega) (n - 1) (fun i _ _ ↦ by
        rw [exampleC2_apply]; split_ifs <;> omega),
      sum_Ico_const (by omega) (by omega) (n - 2) (fun i _ _ ↦ by
        rw [exampleC2_apply]; split_ifs <;> omega),
      sum_Ico_const (by omega) (by omega) r₂ (fun i _ _ ↦ by
        rw [exampleC2_apply]; split_ifs <;> omega),
      sum_lt_eq_Ico, sum_Ico_add (Nat.zero_le r₂) (by omega : r₂ ≤ r₃),
      sum_Ico_const (Nat.zero_le r₂) (by omega) (n - 2) (fun i _ _ ↦ by
        rw [exampleC2_apply]; split_ifs <;> omega),
      sum_Ico_const (by omega) (by omega) r₂ (fun i _ _ ↦ by
        rw [exampleC2_apply]; split_ifs <;> omega),
      sum_ge_const (by omega) (r₂ - 1) (fun i _ ↦ by rw [exampleC2_apply]; split_ifs <;> omega),
      Nat.sub_zero, Nat.sub_zero, show r₂ - r₁ = 2 * k by omega, show r₃ - r₂ = 2 * k by omega,
      show n - r₃ = 1 by omega]
    zify [show 1 ≤ r₂ by omega, show 1 ≤ n by omega, show 2 ≤ n by omega]; nlinarith
  · rw [show (univ.filter fun i : Fin n ↦ i.1 < n) = univ by ext i; simp,
      Finset.sum_congr rfl fun i _ ↦ min_eq_left (by rw [exampleC2_apply]; split_ifs <;> omega),
      Finset.sum_eq_zero fun i hi ↦ (not_lt_of_ge (mem_filter.mp hi).2 i.2).elim, add_zero]

/-- When `1 ≤ k` and `4 * k + 2 ≤ n`, `(exampleC2 n k, exampleC2 n k, canonicalMatching n n n)` is
`F₀`-free graphic. -/
theorem isFFreeGraphic_exampleC2 {n k : ℕ} (hk : 1 ≤ k) (hn : 4 * k + 2 ≤ n) :
    IsFFreeGraphic (exampleC2 n k) (exampleC2 n k) (canonicalMatching n n n) :=
  (isFFreeGraphic_canonicalMatching_self_iff n _ _).mpr (isDigraphic_exampleC2 hk hn)

/-- Under `(2 * k + 1) ^ 2 + 2 * k + 1 ≤ n`, the Example parameters satisfy
`satisfiesAlakitPrinted`, `satisfiesAlakitRepaired`, and `satisfiesPD1`. -/
theorem satisfiesAlakit_and_pd1_example {n k : ℕ} (hn : (2 * k + 1) ^ 2 + 2 * k + 1 ≤ n) :
    satisfiesAlakitPrinted n n (n - 1) (n - 2 * k - 2) (n - 1) (n - 2 * k - 2) ∧
      satisfiesAlakitRepaired n n (n - 1) (n - 2 * k - 2) (n - 1) (n - 2 * k - 2) ∧
      satisfiesPD1 n (n - 1) (n - 2 * k - 2) (n - 1) (n - 2 * k - 2) := by
  have hsq : 1 ≤ (2 * k + 1) ^ 2 := by nlinarith
  have hz1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hz2 : ((n - 2 * k - 2 : ℕ) : ℤ) = (n : ℤ) - 2 * k - 2 := by omega
  have hnz : (2 * (k : ℤ) + 1) ^ 2 + 2 * k + 1 ≤ n := by exact_mod_cast hn
  have hprt : satisfiesAlakitPrinted n n (n - 1) (n - 2 * k - 2) (n - 1) (n - 2 * k - 2) := by
    rw [satisfiesAlakitPrinted_def, max_self, hz1, hz2]; nlinarith
  exact ⟨hprt, (satisfiesAlakitPrinted_iff_repaired_of_eq rfl).mp hprt,
    by rw [satisfiesPD1_def, max_self, hz1, hz2]; nlinarith⟩

/-- **Balanced non-fully-graphic directed region example**: for every `1 ≤ k` and `(2 * k + 1) ^ 2
+ 2 * k + 1 ≤ n`, with `γ₁ = δ₁ = n - 1` and `γ₂ = δ₂ = n - 2 * k - 2`, `(exampleC1 n k, exampleC1
n k)` and `(exampleC2 n k, exampleC2 n k)` are directed degree sequences in the same
`simpleFFreeRegion` and `verySimpleFFreeRegion`, `exampleC1` is non-digraphic while `exampleC2` is
digraphic, both `satisfiesAlakitPrinted` and `satisfiesPD1` hold, and the region is not fully
`F`-free graphic. -/
theorem example_alakit_region_not_fullyFFreeGraphic {n k : ℕ} (hk : 1 ≤ k)
    (hn : (2 * k + 1) ^ 2 + 2 * k + 1 ≤ n) :
    let γ₁ := n - 1; let γ₂ := n - 2 * k - 2
    let F₀ := canonicalMatching n n n; let s := ∑ i : Fin n, exampleC1 n k i
    0 < γ₂ ∧ γ₂ < γ₁ ∧ IsDirectedDegreeSeq (exampleC1 n k) (exampleC1 n k) ∧
      IsDirectedDegreeSeq (exampleC2 n k) (exampleC2 n k) ∧
      (exampleC1 n k, exampleC1 n k, F₀) ∈ simpleFFreeRegion s n γ₁ γ₂ n γ₁ γ₂ n ∧
      (exampleC2 n k, exampleC2 n k, F₀) ∈ simpleFFreeRegion s n γ₁ γ₂ n γ₁ γ₂ n ∧
      (exampleC1 n k, exampleC1 n k, F₀) ∈ verySimpleFFreeRegion n γ₁ γ₂ n γ₁ γ₂ n ∧
      (exampleC2 n k, exampleC2 n k, F₀) ∈ verySimpleFFreeRegion n γ₁ γ₂ n γ₁ γ₂ n ∧
      ¬ Digraph.IsDigraphic (exampleC1 n k) (exampleC1 n k) ∧
      ¬ IsFFreeGraphic (exampleC1 n k) (exampleC1 n k) F₀ ∧
      Digraph.IsDigraphic (exampleC2 n k) (exampleC2 n k) ∧
      IsFFreeGraphic (exampleC2 n k) (exampleC2 n k) F₀ ∧
      satisfiesAlakitPrinted n n γ₁ γ₂ γ₁ γ₂ ∧ satisfiesPD1 n γ₁ γ₂ γ₁ γ₂ ∧
      ¬ IsFullyFFreeGraphic (verySimpleFFreeRegion n γ₁ γ₂ n γ₁ γ₂ n) := by
  intro γ₁ γ₂ F₀ s
  have hn4 : 4 * k + 2 ≤ n := by nlinarith
  have hn2 : 2 * k + 2 ≤ n := by omega
  have hC1_bds : ∀ i : Fin n, γ₂ ≤ exampleC1 n k i ∧ exampleC1 n k i ≤ γ₁ := fun i ↦ by
    change n - 2 * k - 2 ≤ exampleC1 n k i ∧ exampleC1 n k i ≤ n - 1
    rw [exampleC1_apply]; split_ifs <;> omega
  have hC2_bds : ∀ i : Fin n, γ₂ ≤ exampleC2 n k i ∧ exampleC2 n k i ≤ γ₁ := fun i ↦ by
    change n - 2 * k - 2 ≤ exampleC2 n k i ∧ exampleC2 n k i ≤ n - 1
    rw [exampleC2_apply]; split_ifs <;> omega
  have hdir1 : IsDirectedDegreeSeq (exampleC1 n k) (exampleC1 n k) :=
    ⟨fun i ↦ by have ⟨_, _⟩ := hC1_bds i; exact ⟨by omega, by omega, by omega⟩, rfl⟩
  have hdir2 : IsDirectedDegreeSeq (exampleC2 n k) (exampleC2 n k) :=
    ⟨fun i ↦ by have ⟨_, _⟩ := hC2_bds i; exact ⟨by omega, by omega, by omega⟩, rfl⟩
  have hs2 : ∑ i : Fin n, exampleC2 n k i = s := sum_exampleC2_eq_sum_exampleC1 hk hn4
  have hs_lo : max (n * γ₂) (n * γ₂) < s := by
    rw [max_self]; change n * (n - 2 * k - 2) < ∑ i : Fin n, exampleC1 n k i; rw [sum_exampleC1 hn2]
    zify [show 2 * k ≤ n by omega, show 1 ≤ n - 2 * k by omega,
      show 2 ≤ n - 2 * k by omega, show 1 ≤ n by omega]; nlinarith
  have hs_hi : s < min (n * γ₁) (n * γ₁) := by
    rw [min_self]; change ∑ i : Fin n, exampleC1 n k i < n * (n - 1); rw [sum_exampleC1 hn2]
    zify [show 2 * k ≤ n by omega, show 1 ≤ n - 2 * k by omega,
      show 2 ≤ n - 2 * k by omega, show 1 ≤ n by omega]; nlinarith
  have hPM := isPartialMatching_canonicalMatching n n n
  have hncard := ncard_canonicalMatching (n := n) (m := n) (f := n) (by simp)
  have hγ₁_le : γ₁ + 1 ≤ n := by change n - 1 + 1 ≤ n; omega
  have hsimp1 : (exampleC1 n k, exampleC1 n k, F₀) ∈ simpleFFreeRegion s n γ₁ γ₂ n γ₁ γ₂ n :=
    mem_simpleFFreeRegion_iff.mpr ⟨hPM, hncard,
      mem_basicFFreeRegion_iff.mpr ⟨hγ₁_le, hγ₁_le, hC1_bds, hC1_bds, rfl, rfl⟩⟩
  have hsimp2 : (exampleC2 n k, exampleC2 n k, F₀) ∈ simpleFFreeRegion s n γ₁ γ₂ n γ₁ γ₂ n :=
    mem_simpleFFreeRegion_iff.mpr ⟨hPM, hncard,
      mem_basicFFreeRegion_iff.mpr ⟨hγ₁_le, hγ₁_le, hC2_bds, hC2_bds, hs2, hs2⟩⟩
  have hvsimp1 := mem_verySimpleFFreeRegion_iff.mpr ⟨s, ⟨hs_lo, hs_hi⟩, hsimp1⟩
  have hvsimp2 := mem_verySimpleFFreeRegion_iff.mpr ⟨s, ⟨hs_lo, hs_hi⟩, hsimp2⟩
  have hnotF1 := not_isFFreeGraphic_exampleC1 hn2
  obtain ⟨hprt, -, hpd1⟩ := satisfiesAlakit_and_pd1_example hn
  exact ⟨by change 0 < n - 2 * k - 2; omega, by change n - 2 * k - 2 < n - 1; omega, hdir1, hdir2,
    hsimp1, hsimp2, hvsimp1, hvsimp2, not_isDigraphic_exampleC1 hn2, hnotF1,
    isDigraphic_exampleC2 hk hn4, isFFreeGraphic_exampleC2 hk hn4, hprt, hpd1,
    fun hfull ↦ hnotF1 (hfull _ hvsimp1)⟩

end NonFullyGraphicExample

/-! ### 3. Extremal Sufficient Conditions: Directed `LEG` sufficient condition -/

section LemmaDILEG

private lemma legSeq_dropIndex_cases {n γ₁ γ₂ s k : ℕ} (hγ : γ₂ < γ₁)
    (hs_lo : n * γ₂ ≤ s) (hs_hi : s < n * γ₁) (hk : Matrix.IsDropIndex (legSeq n γ₁ γ₂ s) k) :
    k = n ∨ (k = legAlpha n γ₁ γ₂ s ∧ 1 ≤ k) ∨ (k = legAlpha n γ₁ γ₂ s + 1 ∧ k < n) := by
  rw [Matrix.isDropIndex_iff] at hk
  rcases hk.2.2 with rfl | ⟨hkn, hlt⟩
  · exact Or.inl rfl
  · have hα_lt : legAlpha n γ₁ γ₂ s < n := legAlpha_lt hγ hs_lo hs_hi
    by_contra hno; push Not at hno
    change legSeq n γ₁ γ₂ s ⟨k, hkn⟩ < legSeq n γ₁ γ₂ s ⟨k - 1, by omega⟩ at hlt
    rw [legSeq_apply, legSeq_apply] at hlt
    dsimp only at hlt; have := hk.1; split_ifs at hlt <;> omega

private lemma prefixSum_legSeq_alpha {n γ₁ γ₂ s : ℕ} (hα : legAlpha n γ₁ γ₂ s ≤ n) :
    (∑ i : Fin n with i.1 < legAlpha n γ₁ γ₂ s, legSeq n γ₁ γ₂ s i) =
      legAlpha n γ₁ γ₂ s * γ₁ :=
  sum_lt_const hα γ₁ fun i hi ↦ by simp [legSeq_apply, hi]

private lemma prefixSum_legSeq_alpha_succ {n γ₁ γ₂ s : ℕ} (hα : legAlpha n γ₁ γ₂ s < n) :
    (∑ i : Fin n with i.1 < legAlpha n γ₁ γ₂ s + 1, legSeq n γ₁ γ₂ s i) =
      legAlpha n γ₁ γ₂ s * γ₁ + legGamma n γ₁ γ₂ s := by
  set α := legAlpha n γ₁ γ₂ s
  rw [sum_lt_eq_Ico, sum_Ico_add (Nat.zero_le α) (Nat.le_succ α),
    sum_Ico_const (Nat.zero_le α) hα.le γ₁ (fun i _ hi ↦ by simp [legSeq_apply, α, hi]),
    sum_Ico_const (Nat.le_succ α) hα (legGamma n γ₁ γ₂ s)
      (fun i _ _ ↦ by rw [legSeq_apply]; split_ifs <;> omega),
    Nat.sub_zero, show α + 1 - α = 1 by omega, one_mul]

private lemma sum_min_legSeq {m δ₁ δ₂ s : ℕ} (hδ : δ₂ < δ₁) (hs_lo : m * δ₂ ≤ s)
    (hs_hi : s < m * δ₁) (k : ℕ) :
    ∑ j : Fin m, min (legSeq m δ₁ δ₂ s j) k =
      legAlpha m δ₁ δ₂ s * min δ₁ k + min (legGamma m δ₁ δ₂ s) k +
        (m - 1 - legAlpha m δ₁ δ₂ s) * min δ₂ k := by
  set β := legAlpha m δ₁ δ₂ s
  have hβ : β < m := legAlpha_lt hδ hs_lo hs_hi
  rw [sum_univ_eq_Ico, sum_Ico_add (Nat.zero_le β) hβ.le, sum_Ico_add (Nat.le_succ β) hβ,
    sum_Ico_const (Nat.zero_le β) hβ.le (min δ₁ k) (fun j _ hj ↦ by simp [legSeq_apply, β, hj]),
    sum_Ico_const (Nat.le_succ β) hβ (min (legGamma m δ₁ δ₂ s) k)
      (fun j hj1 hj2 ↦ by rw [legSeq_apply]; split_ifs <;> [omega; rfl; omega]),
    sum_Ico_const hβ le_rfl (min δ₂ k)
      (fun j hj1 _ ↦ by rw [legSeq_apply]; split_ifs <;> [omega; omega; rfl]),
    Nat.sub_zero, show β + 1 - β = 1 by omega, show m - (β + 1) = m - 1 - β by omega,
    one_mul, add_assoc]

private lemma berger_legSeq_of_delta₁_lt {s n γ₁ γ₂ m δ₁ δ₂ f k : ℕ}
    (hγ : γ₂ < γ₁) (hδ : δ₂ < δ₁) (hs_lo : max (n * γ₂) (m * δ₂) ≤ s)
    (hs_hi : s ≤ min (n * γ₁) (m * δ₁)) (hk_gt : δ₁ < k) :
    (∑ i : Fin n with i.1 < k, legSeq n γ₁ γ₂ s i) ≤
      (∑ j : Fin m, min (legSeq m δ₁ δ₂ s j) k) -
        #(univ.filter fun j : Fin m ↦ j.1 < min f k ∧ k ≤ legSeq m δ₁ δ₂ s j) := by
  have hsC_lo : n * γ₂ ≤ s := (le_max_left _ _).trans hs_lo
  have hsC_hi : s ≤ n * γ₁ := hs_hi.trans (min_le_left _ _)
  have hsD_lo : m * δ₂ ≤ s := (le_max_right _ _).trans hs_lo
  have hsD_hi : s ≤ m * δ₁ := hs_hi.trans (min_le_right _ _)
  have hDk : ∀ j : Fin m, legSeq m δ₁ δ₂ s j < k := fun j ↦
    lt_of_le_of_lt (legSeq_bounds hδ hsD_lo hsD_hi j).2 hk_gt
  have hmin_eq : ∑ j : Fin m, min (legSeq m δ₁ δ₂ s j) k = ∑ j : Fin m, legSeq m δ₁ δ₂ s j :=
    Finset.sum_congr rfl fun j _ ↦ min_eq_left (hDk j).le
  have hfilt : (univ.filter fun j : Fin m ↦ j.1 < min f k ∧ k ≤ legSeq m δ₁ δ₂ s j) = ∅ := by
    ext j; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and,
      not_le]; exact fun _ ↦ hDk j
  rw [hmin_eq, hfilt, Finset.card_empty, Nat.sub_zero, legSeq_sum_eq hδ hsD_lo hsD_hi]
  exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_eq
    (legSeq_sum_eq hγ hsC_lo hsC_hi)

private lemma card_berger_filter_le {m f k : ℕ} (D : Fin m → ℕ) :
    #(univ.filter fun j : Fin m ↦ j.1 < min f k ∧ k ≤ D j) ≤ k := by
  have hsub : (univ.filter fun j : Fin m ↦ j.1 < min f k ∧ k ≤ D j) ⊆
      univ.filter fun j : Fin m ↦ j.1 < min k m := fun j hj ↦
    mem_filter.mpr ⟨mem_univ _, lt_min ((mem_filter.mp hj).2.1.trans_le (min_le_right f k)) j.2⟩
  exact ((Finset.card_le_card hsub).trans_eq (card_filter_lt (min_le_right k m))).trans
    (min_le_left k m)

private lemma berger_legSeq_ge_of_Icc {m δ₁ δ₂ s f k : ℕ} (hδ : δ₂ < δ₁)
    (hs_lo : m * δ₂ ≤ s) (hs_hi : s < m * δ₁) (hβ_pos : 1 ≤ legAlpha m δ₁ δ₂ s)
    (hk_lo : δ₂ ≤ k) (hk_hi : k ≤ δ₁) :
    (legAlpha m δ₁ δ₂ s - 1) * k + (m - legAlpha m δ₁ δ₂ s) * δ₂ ≤
      (∑ j : Fin m, min (legSeq m δ₁ δ₂ s j) k) -
        #(univ.filter fun j : Fin m ↦ j.1 < min f k ∧ k ≤ legSeq m δ₁ δ₂ s j) := by
  set β := legAlpha m δ₁ δ₂ s
  have hβ_lt : β < m := legAlpha_lt hδ hs_lo hs_hi
  have hδ_lo : δ₂ ≤ legGamma m δ₁ δ₂ s := (legGamma_bounds_of_lt hδ hs_lo hs_hi).1
  have hsum_ge : β * k + (m - β) * δ₂ ≤ ∑ j : Fin m, min (legSeq m δ₁ δ₂ s j) k := by
    rw [sum_min_legSeq hδ hs_lo hs_hi k, min_eq_right hk_hi, min_eq_left hk_lo]
    have hmid : δ₂ ≤ min (legGamma m δ₁ δ₂ s) k := le_min hδ_lo hk_lo
    have hrem : δ₂ + (m - 1 - β) * δ₂ = (m - β) * δ₂ := by
      rw [show (m - β) * δ₂ = (1 + (m - 1 - β)) * δ₂ by rw [show 1 + (m - 1 - β) = m - β by omega]]
      ring
    change β * k + (m - β) * δ₂ ≤ β * k + min (legGamma m δ₁ δ₂ s) k + (m - 1 - β) * δ₂; omega
  have hcard := card_berger_filter_le (f := f) (k := k) (legSeq m δ₁ δ₂ s)
  have hsub1 : (β - 1) * k + k = β * k := by rw [← add_one_mul, Nat.sub_add_cancel hβ_pos]
  omega

private lemma berger_legSeq_at_delta₂_succ {m δ₁ δ₂ s f : ℕ} (hδ : δ₂ < δ₁)
    (hs_lo : m * δ₂ ≤ s) (hs_hi : s < m * δ₁) :
    (m : ℤ) * δ₂ + max ((legAlpha m δ₁ δ₂ s : ℤ) - δ₂ - 1) 0 ≤
      (((∑ j : Fin m, min (legSeq m δ₁ δ₂ s j) (δ₂ + 1)) -
        #(univ.filter fun j : Fin m ↦
          j.1 < min f (δ₂ + 1) ∧ δ₂ + 1 ≤ legSeq m δ₁ δ₂ s j) : ℕ) : ℤ) := by
  set β := legAlpha m δ₁ δ₂ s; set δ := legGamma m δ₁ δ₂ s
  have hβ_lt : β < m := legAlpha_lt hδ hs_lo hs_hi
  have hδ_lo : δ₂ ≤ δ := (legGamma_bounds_of_lt hδ hs_lo hs_hi).1
  set t := if δ = δ₂ then β else β + 1
  have ht_le : t ≤ m := by dsimp [t]; split_ifs <;> omega
  have hsum_eq : ∑ j : Fin m, min (legSeq m δ₁ δ₂ s j) (δ₂ + 1) = m * δ₂ + t := by
    rw [sum_min_legSeq hδ hs_lo hs_hi (δ₂ + 1), min_eq_right (Nat.succ_le_of_lt hδ),
      min_eq_left (Nat.le_succ δ₂)]
    dsimp [t]; split_ifs with hδ_eq
    · rw [show min δ (δ₂ + 1) = δ₂ by omega]
      zify [show legAlpha m δ₁ δ₂ s ≤ m - 1 by omega, show 1 ≤ m by omega]; ring
    · rw [min_eq_right (by omega : δ₂ + 1 ≤ δ)]
      zify [show legAlpha m δ₁ δ₂ s ≤ m - 1 by omega, show 1 ≤ m by omega]; ring
  have hfilt_le : #(univ.filter fun j : Fin m ↦
      j.1 < min f (δ₂ + 1) ∧ δ₂ + 1 ≤ legSeq m δ₁ δ₂ s j) ≤ min (δ₂ + 1) t := by
    refine (Finset.card_le_card fun j hj ↦ ?_).trans_eq
      (card_filter_lt ((min_le_right _ t).trans ht_le))
    obtain ⟨hj1, hj2⟩ := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨mem_univ _, lt_min (hj1.trans_le (min_le_right f _)) ?_⟩
    by_contra hge; rw [legSeq_apply] at hj2; dsimp [t] at hge; split_ifs at hj2 hge <;> omega
  have hle_sum : min (δ₂ + 1) t ≤ m * δ₂ + t :=
    (min_le_right _ _).trans (Nat.le_add_left t (m * δ₂))
  rw [hsum_eq]
  have hnat := Nat.sub_le_sub_left hfilt_le (m * δ₂ + t)
  have ht_ge : β ≤ t ∧ t ≤ β + 1 := by dsimp [t]; split_ifs <;> omega
  zify [hle_sum, hfilt_le.trans hle_sum] at hnat ⊢; omega

private lemma isFFreeGraphic_legTriple_of_berger_alpha {s n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    (hγ : γ₂ < γ₁) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ + 1 ≤ n) (hf : f ≤ min n m)
    (hs_lo : max (n * γ₂) (m * δ₂) < s) (hs_hi : s < min (n * γ₁) (m * δ₁))
    (hα : (∑ i : Fin n with i.1 < legAlpha n γ₁ γ₂ s, legSeq n γ₁ γ₂ s i) ≤
      (∑ j : Fin m, min (legSeq m δ₁ δ₂ s j) (legAlpha n γ₁ γ₂ s)) -
        #(univ.filter fun j : Fin m ↦
          j.1 < min f (legAlpha n γ₁ γ₂ s) ∧ legAlpha n γ₁ γ₂ s ≤ legSeq m δ₁ δ₂ s j))
    (hα1 : legAlpha n γ₁ γ₂ s < n - 1 →
      (∑ i : Fin n with i.1 < legAlpha n γ₁ γ₂ s + 1, legSeq n γ₁ γ₂ s i) ≤
        (∑ j : Fin m, min (legSeq m δ₁ δ₂ s j) (legAlpha n γ₁ γ₂ s + 1)) -
          #(univ.filter fun j : Fin m ↦ j.1 < min f (legAlpha n γ₁ γ₂ s + 1) ∧
            legAlpha n γ₁ γ₂ s + 1 ≤ legSeq m δ₁ δ₂ s j)) :
    IsFFreeGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s) (canonicalMatching n m f) := by
  have hsC_lo : n * γ₂ ≤ s := (le_max_left _ _).trans hs_lo.le
  have hsC_hi : s < n * γ₁ := lt_of_lt_of_le hs_hi (min_le_left _ _)
  have hsD_lo : m * δ₂ ≤ s := (le_max_right _ _).trans hs_lo.le
  have hsD_hi : s < m * δ₁ := lt_of_lt_of_le hs_hi (min_le_right _ _)
  rw [isFFreeGraphic_canonicalMatching_iff_berger (legSeq_antitone hγ hsC_lo hsC_hi.le) _ hf]
  refine ⟨(legSeq_sum_eq hγ hsC_lo hsC_hi.le).trans (legSeq_sum_eq hδ hsD_lo hsD_hi.le).symm,
    fun k hk ↦ ?_⟩
  rcases legSeq_dropIndex_cases hγ hsC_lo hsC_hi hk with rfl | ⟨rfl, _⟩ | ⟨rfl, hkn⟩
  · exact berger_legSeq_of_delta₁_lt hγ hδ hs_lo.le hs_hi.le hδ₁
  · exact hα
  · exact hα1 (by omega)

/-- **Directed `LEG` sufficient condition, clause 1**: if
`((α : ℤ) + 1) * ((γ₁ : ℤ) - β + 1) ≤ (δ₂ : ℤ) * ((m : ℤ) - β)`, then
`simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f` is fully `F`-free graphic. -/
theorem isFullyFFreeGraphic_of_dileg_left {s n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    (hγ₂ : 0 < γ₂) (hγ : γ₂ < γ₁) (hγ₁ : γ₁ + 1 ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ + 1 ≤ n)
    (hf : f ≤ min n m) (hs_lo : max (n * γ₂) (m * δ₂) < s) (hs_hi : s < min (n * γ₁) (m * δ₁))
    (hcond : ((legAlpha n γ₁ γ₂ s : ℤ) + 1) * ((γ₁ : ℤ) - legAlpha m δ₁ δ₂ s + 1) ≤
      (δ₂ : ℤ) * ((m : ℤ) - legAlpha m δ₁ δ₂ s)) :
    IsFullyFFreeGraphic (simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f) := by
  rw [isFullyFFreeGraphic_simpleFFreeRegion_iff_leg hγ hγ₁ hδ hδ₁ hf hs_lo.le hs_hi.le]
  by_cases hα_gt : δ₁ < legAlpha n γ₁ γ₂ s
  · exact isFFreeGraphic_legTriple_of_delta₁_lt_legAlpha hγ hδ hf hs_lo.le hs_hi.le hα_gt
  by_cases hα_lt : legAlpha n γ₁ γ₂ s < δ₂
  · exact isFFreeGraphic_legTriple_of_legAlpha_lt_delta₂ hγ hγ₁ hδ hδ₁ hf hs_lo.le hs_hi.le hα_lt
  by_cases hβ_gt : γ₁ < legAlpha m δ₁ δ₂ s
  · exact isFFreeGraphic_legTriple_of_gamma₁_lt_legBeta hγ hδ hf hs_lo.le hs_hi.le hβ_gt
  by_cases hβ_lt : legAlpha m δ₁ δ₂ s < γ₂
  · exact isFFreeGraphic_legTriple_of_legBeta_lt_gamma₂ hγ hγ₁ hδ hδ₁ hf hs_lo.le hs_hi.le hβ_lt
  have hα_lo : δ₂ ≤ legAlpha n γ₁ γ₂ s := Nat.le_of_not_lt hα_lt
  have hα_hi : legAlpha n γ₁ γ₂ s ≤ δ₁ := Nat.le_of_not_lt hα_gt
  have hβ_hi : legAlpha m δ₁ δ₂ s ≤ γ₁ := Nat.le_of_not_lt hβ_gt
  have hβ_pos : 1 ≤ legAlpha m δ₁ δ₂ s := hγ₂.trans_le (Nat.le_of_not_lt hβ_lt)
  have hbm : legAlpha m δ₁ δ₂ s ≤ m := by omega
  have hsC_lo : n * γ₂ ≤ s := (le_max_left _ _).trans hs_lo.le
  have hsC_hi : s < n * γ₁ := lt_of_lt_of_le hs_hi (min_le_left _ _)
  have hsD_lo : m * δ₂ ≤ s := (le_max_right _ _).trans hs_lo.le
  have hsD_hi : s < m * δ₁ := lt_of_lt_of_le hs_hi (min_le_right _ _)
  refine isFFreeGraphic_legTriple_of_berger_alpha hγ hδ hδ₁ hf hs_lo hs_hi ?_ fun _ ↦ ?_
  · rw [prefixSum_legSeq_alpha (by omega)]
    refine le_trans ?_ (berger_legSeq_ge_of_Icc hδ hsD_lo hsD_hi hβ_pos hα_lo hα_hi)
    zify [hβ_pos, hbm]
    have hweak : (legAlpha n γ₁ γ₂ s : ℤ) * ((γ₁ : ℤ) - legAlpha m δ₁ δ₂ s + 1) ≤
        ((legAlpha n γ₁ γ₂ s : ℤ) + 1) * ((γ₁ : ℤ) - legAlpha m δ₁ δ₂ s + 1) := by
      have : 0 ≤ (γ₁ : ℤ) - legAlpha m δ₁ δ₂ s + 1 := by omega
      linarith
    linarith only [hcond, hweak]
  · rcases eq_or_lt_of_le hα_hi with hα_eq | hα_lt_δ₁
    · exact berger_legSeq_of_delta₁_lt hγ hδ hs_lo.le hs_hi.le (by omega)
    · rw [prefixSum_legSeq_alpha_succ (by omega)]
      refine le_trans ?_ (berger_legSeq_ge_of_Icc hδ hsD_lo hsD_hi hβ_pos
        (by omega) (Nat.succ_le_of_lt hα_lt_δ₁))
      have hγ_lt_γ₁ : legGamma n γ₁ γ₂ s < γ₁ := (legGamma_bounds_of_lt hγ hsC_lo hsC_hi).2
      zify [hβ_pos, hbm] at hγ_lt_γ₁ ⊢; linarith only [hcond, hγ_lt_γ₁]

/-- **Directed `LEG` sufficient condition, clause 2**: symmetric condition
`((β : ℤ) + 1) * ((δ₁ : ℤ) - α + 1) ≤ (γ₂ : ℤ) * ((n : ℤ) - α)`. -/
theorem isFullyFFreeGraphic_of_dileg_right {s n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ + 1 ≤ m) (hδ₂ : 0 < δ₂) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ + 1 ≤ n)
    (hf : f ≤ min n m) (hs_lo : max (n * γ₂) (m * δ₂) < s) (hs_hi : s < min (n * γ₁) (m * δ₁))
    (hcond : ((legAlpha m δ₁ δ₂ s : ℤ) + 1) * ((δ₁ : ℤ) - legAlpha n γ₁ γ₂ s + 1) ≤
      (γ₂ : ℤ) * ((n : ℤ) - legAlpha n γ₁ γ₂ s)) :
    IsFullyFFreeGraphic (simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f) := by
  rw [← isFullyFFreeGraphic_simpleFFreeRegion_comm]
  exact isFullyFFreeGraphic_of_dileg_left hδ₂ hδ hδ₁ hγ hγ₁
    (by simpa [min_comm] using hf) (by simpa [max_comm] using hs_lo)
    (by simpa [min_comm] using hs_hi) hcond

/-- **Directed `LEG` sufficient condition, clause 3**: when `α = δ₁`, the weaker
inequality `(α : ℤ) * ((γ₁ : ℤ) - β + 1) ≤ (δ₂ : ℤ) * ((m : ℤ) - β)` suffices. -/
theorem isFullyFFreeGraphic_of_dileg_eq_delta₁ {s n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    (hγ₂ : 0 < γ₂) (hγ : γ₂ < γ₁) (hγ₁ : γ₁ + 1 ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ + 1 ≤ n)
    (hf : f ≤ min n m) (hs_lo : max (n * γ₂) (m * δ₂) < s) (hs_hi : s < min (n * γ₁) (m * δ₁))
    (hα_eq : legAlpha n γ₁ γ₂ s = δ₁)
    (hcond : (legAlpha n γ₁ γ₂ s : ℤ) * ((γ₁ : ℤ) - legAlpha m δ₁ δ₂ s + 1) ≤
      (δ₂ : ℤ) * ((m : ℤ) - legAlpha m δ₁ δ₂ s)) :
    IsFullyFFreeGraphic (simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f) := by
  rw [isFullyFFreeGraphic_simpleFFreeRegion_iff_leg hγ hγ₁ hδ hδ₁ hf hs_lo.le hs_hi.le]
  by_cases hβ_gt : γ₁ < legAlpha m δ₁ δ₂ s
  · exact isFFreeGraphic_legTriple_of_gamma₁_lt_legBeta hγ hδ hf hs_lo.le hs_hi.le hβ_gt
  by_cases hβ_lt : legAlpha m δ₁ δ₂ s < γ₂
  · exact isFFreeGraphic_legTriple_of_legBeta_lt_gamma₂ hγ hγ₁ hδ hδ₁ hf hs_lo.le hs_hi.le hβ_lt
  have hβ_pos : 1 ≤ legAlpha m δ₁ δ₂ s := hγ₂.trans_le (Nat.le_of_not_lt hβ_lt)
  have hbm : legAlpha m δ₁ δ₂ s ≤ m := by omega
  have hsD_lo : m * δ₂ ≤ s := (le_max_right _ _).trans hs_lo.le
  have hsD_hi : s < m * δ₁ := lt_of_lt_of_le hs_hi (min_le_right _ _)
  refine isFFreeGraphic_legTriple_of_berger_alpha hγ hδ hδ₁ hf hs_lo hs_hi ?_ fun _ ↦
    berger_legSeq_of_delta₁_lt hγ hδ hs_lo.le hs_hi.le (by omega)
  rw [prefixSum_legSeq_alpha (by omega)]
  refine le_trans ?_ (berger_legSeq_ge_of_Icc hδ hsD_lo hsD_hi hβ_pos (hα_eq ▸ hδ.le) hα_eq.le)
  zify [hβ_pos, hbm]; linarith only [hcond]

/-- **Directed `LEG` sufficient condition, clause 4**: symmetric `β = γ₁` condition
`(β : ℤ) * ((δ₁ : ℤ) - α + 1) ≤ (γ₂ : ℤ) * ((n : ℤ) - α)`. -/
theorem isFullyFFreeGraphic_of_dileg_eq_gamma₁ {s n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ + 1 ≤ m) (hδ₂ : 0 < δ₂) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ + 1 ≤ n)
    (hf : f ≤ min n m) (hs_lo : max (n * γ₂) (m * δ₂) < s) (hs_hi : s < min (n * γ₁) (m * δ₁))
    (hβ_eq : legAlpha m δ₁ δ₂ s = γ₁)
    (hcond : (legAlpha m δ₁ δ₂ s : ℤ) * ((δ₁ : ℤ) - legAlpha n γ₁ γ₂ s + 1) ≤
      (γ₂ : ℤ) * ((n : ℤ) - legAlpha n γ₁ γ₂ s)) :
    IsFullyFFreeGraphic (simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f) := by
  rw [← isFullyFFreeGraphic_simpleFFreeRegion_comm]
  exact isFullyFFreeGraphic_of_dileg_eq_delta₁ hδ₂ hδ hδ₁ hγ hγ₁
    (by simpa [min_comm] using hf) (by simpa [max_comm] using hs_lo)
    (by simpa [min_comm] using hs_hi) hβ_eq hcond

/-- **Directed `LEG` sufficient condition, clause 5**: when `α = δ₂`, the
inequality `(γ : ℤ) ≤ (δ₂ : ℤ) * ((m : ℤ) - γ₁) + max ((β : ℤ) - α - 1) 0` suffices. -/
theorem isFullyFFreeGraphic_of_dileg_eq_delta₂ {s n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ + 1 ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ + 1 ≤ n)
    (hf : f ≤ min n m) (hs_lo : max (n * γ₂) (m * δ₂) < s) (hs_hi : s < min (n * γ₁) (m * δ₁))
    (hα_eq : legAlpha n γ₁ γ₂ s = δ₂)
    (hcond : (legGamma n γ₁ γ₂ s : ℤ) ≤
      (δ₂ : ℤ) * ((m : ℤ) - γ₁) + max ((legAlpha m δ₁ δ₂ s : ℤ) - legAlpha n γ₁ γ₂ s - 1) 0) :
    IsFullyFFreeGraphic (simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f) := by
  rw [isFullyFFreeGraphic_simpleFFreeRegion_iff_leg hγ hγ₁ hδ hδ₁ hf hs_lo.le hs_hi.le]
  have hsD_lo : m * δ₂ ≤ s := (le_max_right _ _).trans hs_lo.le
  have hsD_hi : s < m * δ₁ := lt_of_lt_of_le hs_hi (min_le_right _ _)
  refine isFFreeGraphic_legTriple_of_berger_alpha hγ hδ hδ₁ hf hs_lo hs_hi ?_ fun _ ↦ ?_
  · rw [prefixSum_legSeq_alpha (by omega), hα_eq,
      Finset.sum_congr rfl fun j _ ↦ min_eq_right (legSeq_bounds hδ hsD_lo hsD_hi.le j).1,
      Finset.sum_const, smul_eq_mul, Finset.card_fin]
    exact (by zify [show δ₂ ≤ m * δ₂ from Nat.le_mul_of_pos_left _ (by omega)]; nlinarith :
      δ₂ * γ₁ ≤ m * δ₂ - δ₂).trans (Nat.sub_le_sub_left (card_berger_filter_le _) (m * δ₂))
  · rw [prefixSum_legSeq_alpha_succ (by omega), hα_eq]
    rw [hα_eq] at hcond
    exact Int.ofNat_le.mp ((by push_cast; linarith only [hcond] :
      ((δ₂ * γ₁ + legGamma n γ₁ γ₂ s : ℕ) : ℤ) ≤
        (m : ℤ) * δ₂ + max ((legAlpha m δ₁ δ₂ s : ℤ) - δ₂ - 1) 0).trans
      (berger_legSeq_at_delta₂_succ (f := f) hδ hsD_lo hsD_hi))

/-- **Directed `LEG` sufficient condition, clause 6**: symmetric `β = γ₂` condition
`(δ : ℤ) ≤ (γ₂ : ℤ) * ((n : ℤ) - δ₁) + max ((α : ℤ) - β - 1) 0`. -/
theorem isFullyFFreeGraphic_of_dileg_eq_gamma₂ {s n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ + 1 ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ + 1 ≤ n)
    (hf : f ≤ min n m) (hs_lo : max (n * γ₂) (m * δ₂) < s) (hs_hi : s < min (n * γ₁) (m * δ₁))
    (hβ_eq : legAlpha m δ₁ δ₂ s = γ₂)
    (hcond : (legGamma m δ₁ δ₂ s : ℤ) ≤
      (γ₂ : ℤ) * ((n : ℤ) - δ₁) + max ((legAlpha n γ₁ γ₂ s : ℤ) - legAlpha m δ₁ δ₂ s - 1) 0) :
    IsFullyFFreeGraphic (simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f) := by
  rw [← isFullyFFreeGraphic_simpleFFreeRegion_comm]
  exact isFullyFFreeGraphic_of_dileg_eq_delta₂ hδ hδ₁ hγ hγ₁
    (by simpa [min_comm] using hf) (by simpa [max_comm] using hs_lo)
    (by simpa [min_comm] using hs_hi) hβ_eq hcond

/-- **Directed `LEG` sufficient condition (unified statement)**: under the standing bounds of
`legSeq` and strict interior sum bounds, `simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f` is fully `F`-free
graphic under any of the six extremal sufficient conditions. -/
theorem isFullyFFreeGraphic_simpleFFreeRegion_of_dileg {s n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    (hγ₂ : 0 < γ₂) (hγ : γ₂ < γ₁) (hγ₁ : γ₁ + 1 ≤ m)
    (hδ₂ : 0 < δ₂) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ + 1 ≤ n)
    (hf : f ≤ min n m) (hs_lo : max (n * γ₂) (m * δ₂) < s) (hs_hi : s < min (n * γ₁) (m * δ₁))
    (h :
      (((legAlpha n γ₁ γ₂ s : ℤ) + 1) * ((γ₁ : ℤ) - legAlpha m δ₁ δ₂ s + 1) ≤
        (δ₂ : ℤ) * ((m : ℤ) - legAlpha m δ₁ δ₂ s)) ∨
      (((legAlpha m δ₁ δ₂ s : ℤ) + 1) * ((δ₁ : ℤ) - legAlpha n γ₁ γ₂ s + 1) ≤
        (γ₂ : ℤ) * ((n : ℤ) - legAlpha n γ₁ γ₂ s)) ∨
      (legAlpha n γ₁ γ₂ s = δ₁ ∧
        (legAlpha n γ₁ γ₂ s : ℤ) * ((γ₁ : ℤ) - legAlpha m δ₁ δ₂ s + 1) ≤
          (δ₂ : ℤ) * ((m : ℤ) - legAlpha m δ₁ δ₂ s)) ∨
      (legAlpha m δ₁ δ₂ s = γ₁ ∧
        (legAlpha m δ₁ δ₂ s : ℤ) * ((δ₁ : ℤ) - legAlpha n γ₁ γ₂ s + 1) ≤
          (γ₂ : ℤ) * ((n : ℤ) - legAlpha n γ₁ γ₂ s)) ∨
      (legAlpha n γ₁ γ₂ s = δ₂ ∧
        (legGamma n γ₁ γ₂ s : ℤ) ≤ (δ₂ : ℤ) * ((m : ℤ) - γ₁) +
          max ((legAlpha m δ₁ δ₂ s : ℤ) - legAlpha n γ₁ γ₂ s - 1) 0) ∨
      (legAlpha m δ₁ δ₂ s = γ₂ ∧
        (legGamma m δ₁ δ₂ s : ℤ) ≤ (γ₂ : ℤ) * ((n : ℤ) - δ₁) +
          max ((legAlpha n γ₁ γ₂ s : ℤ) - legAlpha m δ₁ δ₂ s - 1) 0)) :
    IsFullyFFreeGraphic (simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f) := by
  rcases h with h1 | h2 | ⟨hα, h3⟩ | ⟨hβ, h4⟩ | ⟨hα, h5⟩ | ⟨hβ, h6⟩
  · exact isFullyFFreeGraphic_of_dileg_left hγ₂ hγ hγ₁ hδ hδ₁ hf hs_lo hs_hi h1
  · exact isFullyFFreeGraphic_of_dileg_right hγ hγ₁ hδ₂ hδ hδ₁ hf hs_lo hs_hi h2
  · exact isFullyFFreeGraphic_of_dileg_eq_delta₁ hγ₂ hγ hγ₁ hδ hδ₁ hf hs_lo hs_hi hα h3
  · exact isFullyFFreeGraphic_of_dileg_eq_gamma₁ hγ hγ₁ hδ₂ hδ hδ₁ hf hs_lo hs_hi hβ h4
  · exact isFullyFFreeGraphic_of_dileg_eq_delta₂ hγ hγ₁ hδ hδ₁ hf hs_lo hs_hi hα h5
  · exact isFullyFFreeGraphic_of_dileg_eq_gamma₂ hγ hγ₁ hδ hδ₁ hf hs_lo hs_hi hβ h6

end LemmaDILEG

/-! ### 4. The Directed Area-Sum Theorem, Remark, and Witnesses -/

section TheoremELP

private lemma legSeq_int_sum_eq {n γ₁ γ₂ s : ℕ} (hγ : γ₂ < γ₁) (hs_lo : n * γ₂ ≤ s)
    (hs_hi : s < n * γ₁) :
    (s : ℤ) = (legAlpha n γ₁ γ₂ s : ℤ) * γ₁ + legGamma n γ₁ γ₂ s +
      ((n : ℤ) - 1 - legAlpha n γ₁ γ₂ s) * γ₂ := by
  have hα : legAlpha n γ₁ γ₂ s < n := legAlpha_lt hγ hs_lo hs_hi
  have hnat : s = legAlpha n γ₁ γ₂ s * γ₁ + legGamma n γ₁ γ₂ s +
      (n - 1 - legAlpha n γ₁ γ₂ s) * γ₂ :=
    (legSeq_sum_eq hγ hs_lo hs_hi.le).symm.trans <| (Finset.sum_congr rfl fun i _ ↦
      (min_eq_left (legSeq_bounds hγ hs_lo hs_hi.le i).2).symm).trans (by
      rw [sum_min_legSeq hγ hs_lo hs_hi γ₁, min_self,
        min_eq_left (legGamma_bounds_of_lt hγ hs_lo hs_hi).2.le, min_eq_left hγ.le])
  zify [show legAlpha n γ₁ γ₂ s ≤ n - 1 by omega, show 1 ≤ n by omega] at hnat; exact hnat

private lemma elp_contradiction_of_alpha_eq_delta₂ {s n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ + 1 ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ + 1 ≤ n)
    (hf : f ≤ min n m) (hs_lo : max (n * γ₂) (m * δ₂) < s) (hs_hi : s < min (n * γ₁) (m * δ₁))
    (hα_eq : legAlpha n γ₁ γ₂ s = δ₂)
    (help : ((γ₁ : ℤ) - γ₂) * ((δ₁ : ℤ) - δ₂) ≤
      (γ₂ : ℤ) * ((n : ℤ) - δ₁ - 1) + (δ₂ : ℤ) * ((m : ℤ) - γ₁ - 1) - 3)
    (hnot : ¬ IsFullyFFreeGraphic (simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f)) : False := by
  have hsC_lo : n * γ₂ ≤ s := (le_max_left _ _).trans hs_lo.le
  have hsC_hi : s < n * γ₁ := lt_of_lt_of_le hs_hi (min_le_left _ _)
  have hsD_lo : m * δ₂ ≤ s := (le_max_right _ _).trans hs_lo.le
  have hsD_hi : s < m * δ₁ := lt_of_lt_of_le hs_hi (min_le_right _ _)
  have hfail5 : ¬ ((legGamma n γ₁ γ₂ s : ℤ) ≤ (δ₂ : ℤ) * ((m : ℤ) - γ₁) +
      max ((legAlpha m δ₁ δ₂ s : ℤ) - legAlpha n γ₁ γ₂ s - 1) 0) :=
    fun h5 ↦ hnot (isFullyFFreeGraphic_of_dileg_eq_delta₂ hγ hγ₁ hδ hδ₁ hf hs_lo hs_hi hα_eq h5)
  push Not at hfail5; rw [hα_eq] at hfail5
  set β := legAlpha m δ₁ δ₂ s; set γ := legGamma n γ₁ γ₂ s; set δ := legGamma m δ₁ δ₂ s
  set b : ℤ := (δ₁ : ℤ) - δ₂; set c : ℤ := (β : ℤ) - γ₂; set d : ℤ := (γ₁ : ℤ) - β
  set A_area : ℤ := (δ₂ : ℤ) * ((m : ℤ) - γ₁); set D_area : ℤ := (γ₂ : ℤ) * ((n : ℤ) - δ₁)
  have hb_ge1 : 1 ≤ b := by omega
  have hγ_lt : γ < γ₁ := (legGamma_bounds_of_lt hγ hsC_lo hsC_hi).2
  have hδ_lt : δ < δ₁ := (legGamma_bounds_of_lt hδ hsD_lo hsD_hi).2
  have hmax0 : 0 ≤ max ((β : ℤ) - δ₂ - 1) 0 := le_max_right _ _
  have hmax1 : (β : ℤ) - δ₂ - 1 ≤ max ((β : ℤ) - δ₂ - 1) 0 := le_max_left _ _
  have hγ_minus_A : 1 ≤ (γ : ℤ) - A_area := by linarith only [hfail5, hmax0]
  have hA_bound : A_area - δ₂ ≤ d - 1 := by
    have hγ_hi : (γ : ℤ) ≤ (β : ℤ) + d - 1 := by dsimp [d]; omega
    linarith only [hfail5, hmax1, hγ_hi]
  have hd_ge1 : 1 ≤ d := by
    have hA_ge_δ₂ : (δ₂ : ℤ) ≤ A_area := by
      simpa [A_area] using mul_le_mul_of_nonneg_left (by omega : (1 : ℤ) ≤ (m : ℤ) - γ₁)
        (Int.natCast_nonneg δ₂)
    linarith only [hA_bound, hA_ge_δ₂]
  have hsumC := legSeq_int_sum_eq hγ hsC_lo hsC_hi; rw [hα_eq] at hsumC
  have hsum_eq := hsumC.symm.trans (legSeq_int_sum_eq hδ hsD_lo hsD_hi)
  have hring : ((γ : ℤ) - A_area) + (D_area - γ₂) - b * c - ((δ : ℤ) - δ₂) =
      ((δ₂ : ℤ) * γ₁ + γ + ((n : ℤ) - 1 - δ₂) * γ₂) -
        ((β : ℤ) * δ₁ + δ + ((m : ℤ) - 1 - β) * δ₂) := by dsimp [A_area, D_area, b, c]; ring
  have hD_bound : D_area - γ₂ ≤ b * c + b - 2 := by
    have hδ_hi : (δ : ℤ) - δ₂ ≤ b - 1 := by dsimp [b]; omega
    linarith only [hsum_eq, hring, hδ_hi, hγ_minus_A]
  have hhelp' : b * (c + d) ≤ A_area + D_area - γ₂ - δ₂ - 3 := by
    have hlhs : ((γ₁ : ℤ) - γ₂) * ((δ₁ : ℤ) - δ₂) = b * (c + d) := by dsimp [b, c, d]; ring
    have hrhs : (γ₂ : ℤ) * ((n : ℤ) - δ₁ - 1) + (δ₂ : ℤ) * ((m : ℤ) - γ₁ - 1) - 3 =
        A_area + D_area - γ₂ - δ₂ - 3 := by dsimp [A_area, D_area]; ring
    linarith only [help, hlhs, hrhs]
  have hprod : 0 ≤ (b - 1) * (d - 1) := mul_nonneg (by linarith) (by linarith)
  have hcomb : b * c + b * d ≤ b * c + b + d - 6 := by
    have h1 : b * c + b * d = b * (c + d) := by ring
    linarith only [h1, hhelp', hA_bound, hD_bound]
  have hid : (b - 1) * (d - 1) + 5 = (b * c + b * d) - (b * c + b + d - 6) := by ring
  linarith only [hprod, hcomb, hid]

/-- Condition `φ₃''` from the directed area-sum theorem, stated over `ℤ`. -/
def satisfiesPD3Prime (n m γ₁ γ₂ δ₁ δ₂ : ℕ) : Prop :=
  ((γ₁ : ℤ) - γ₂) * ((δ₁ : ℤ) - δ₂) ≤
    (γ₂ : ℤ) * ((n : ℤ) - δ₁ - 1) + (δ₂ : ℤ) * ((m : ℤ) - γ₁ - 1) - 3

@[grind =] lemma satisfiesPD3Prime_def (n m γ₁ γ₂ δ₁ δ₂ : ℕ) :
    satisfiesPD3Prime n m γ₁ γ₂ δ₁ δ₂ ↔ ((γ₁ : ℤ) - γ₂) * ((δ₁ : ℤ) - δ₂) ≤
      (γ₂ : ℤ) * ((n : ℤ) - δ₁ - 1) + (δ₂ : ℤ) * ((m : ℤ) - γ₁ - 1) - 3 := Iff.rfl

/-- **The directed area-sum theorem**: under `0 < γ₂ < γ₁`, `γ₁ + 1 ≤ m`,
`0 < δ₂ < δ₁`, `δ₁ + 1 ≤ n`, and `f ≤ min n m`, if
`((γ₁ : ℤ) - γ₂) * ((δ₁ : ℤ) - δ₂) ≤ (γ₂ : ℤ) * ((n : ℤ) - δ₁ - 1) +
  (δ₂ : ℤ) * ((m : ℤ) - γ₁ - 1) - 3`,
then `verySimpleFFreeRegion n γ₁ γ₂ m δ₁ δ₂ f` is fully `F`-free graphic. -/
theorem isFullyFFreeGraphic_verySimpleFFreeRegion_of_elp {n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    (hγ₂ : 0 < γ₂) (hγ : γ₂ < γ₁) (hγ₁ : γ₁ + 1 ≤ m)
    (hδ₂ : 0 < δ₂) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ + 1 ≤ n) (hf : f ≤ min n m)
    (help : ((γ₁ : ℤ) - γ₂) * ((δ₁ : ℤ) - δ₂) ≤
      (γ₂ : ℤ) * ((n : ℤ) - δ₁ - 1) + (δ₂ : ℤ) * ((m : ℤ) - γ₁ - 1) - 3) :
    IsFullyFFreeGraphic (verySimpleFFreeRegion n γ₁ γ₂ m δ₁ δ₂ f) := by
  intro t ht
  rcases mem_verySimpleFFreeRegion_iff.mp ht with ⟨s, ⟨hs_lo, hs_hi⟩, hts⟩
  suffices hfull : IsFullyFFreeGraphic (simpleFFreeRegion s n γ₁ γ₂ m δ₁ δ₂ f) from hfull t hts
  by_contra hnot
  set α := legAlpha n γ₁ γ₂ s; set β := legAlpha m δ₁ δ₂ s
  have hleg_not : ¬ IsFFreeGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s)
      (canonicalMatching n m f) := fun hleg ↦
    hnot ((isFullyFFreeGraphic_simpleFFreeRegion_iff_leg hγ hγ₁ hδ hδ₁ hf hs_lo.le hs_hi.le).mpr
      hleg)
  have hα_hi : α ≤ δ₁ := Nat.le_of_not_gt fun hgt ↦
    hleg_not (isFFreeGraphic_legTriple_of_delta₁_lt_legAlpha hγ hδ hf hs_lo.le hs_hi.le hgt)
  have hα_lo : δ₂ ≤ α := Nat.le_of_not_gt fun hlt ↦
    hleg_not (isFFreeGraphic_legTriple_of_legAlpha_lt_delta₂ hγ hγ₁ hδ hδ₁ hf hs_lo.le hs_hi.le hlt)
  have hβ_hi : β ≤ γ₁ := Nat.le_of_not_gt fun hgt ↦
    hleg_not (isFFreeGraphic_legTriple_of_gamma₁_lt_legBeta hγ hδ hf hs_lo.le hs_hi.le hgt)
  have hβ_lo : γ₂ ≤ β := Nat.le_of_not_gt fun hlt ↦
    hleg_not (isFFreeGraphic_legTriple_of_legBeta_lt_gamma₂ hγ hγ₁ hδ hδ₁ hf hs_lo.le hs_hi.le hlt)
  rcases eq_or_lt_of_le hα_lo with hα_eq_δ₂ | hα_gt_δ₂
  · exact elp_contradiction_of_alpha_eq_delta₂ hγ hγ₁ hδ hδ₁ hf hs_lo hs_hi hα_eq_δ₂.symm help hnot
  rcases eq_or_lt_of_le hβ_lo with hβ_eq_γ₂ | hβ_gt_γ₂
  · exact elp_contradiction_of_alpha_eq_delta₂ hδ hδ₁ hγ hγ₁
      (by simpa [min_comm] using hf) (by simpa [max_comm] using hs_lo)
      (by simpa [min_comm] using hs_hi) hβ_eq_γ₂.symm (by linarith)
      (fun hsymm ↦ hnot ((isFullyFFreeGraphic_simpleFFreeRegion_comm _ _ _ _ _ _ _ _).mp hsymm))
  set a : ℤ := (α : ℤ) - δ₂; set b : ℤ := (δ₁ : ℤ) - α
  set c : ℤ := (β : ℤ) - γ₂; set d : ℤ := (γ₁ : ℤ) - β
  set A_area : ℤ := (δ₂ : ℤ) * ((m : ℤ) - γ₁); set D_area : ℤ := (γ₂ : ℤ) * ((n : ℤ) - δ₁)
  have ha1 : 1 ≤ a := by dsimp [a]; omega
  have hc1 : 1 ≤ c := by dsimp [c]; omega
  have hac_nonneg : 0 ≤ (a - 1) * (c - 1) := mul_nonneg (by linarith) (by linarith)
  have hnot_dileg : ¬ ((((α : ℤ) + 1) * ((γ₁ : ℤ) - β + 1) ≤ (δ₂ : ℤ) * ((m : ℤ) - β)) ∨
      (((β : ℤ) + 1) * ((δ₁ : ℤ) - α + 1) ≤ (γ₂ : ℤ) * ((n : ℤ) - α)) ∨
      (α = δ₁ ∧ (α : ℤ) * ((γ₁ : ℤ) - β + 1) ≤ (δ₂ : ℤ) * ((m : ℤ) - β)) ∨
      (β = γ₁ ∧ (β : ℤ) * ((δ₁ : ℤ) - α + 1) ≤ (γ₂ : ℤ) * ((n : ℤ) - α))) :=
    fun hdil ↦ hnot (isFullyFFreeGraphic_simpleFFreeRegion_of_dileg hγ₂ hγ hγ₁ hδ₂ hδ hδ₁ hf
      hs_lo hs_hi (hdil.imp id (Or.imp id (Or.imp id Or.inl))))
  push Not at hnot_dileg; rcases hnot_dileg with ⟨hfail1, hfail2, hfail3, hfail4⟩
  have hineq1 : A_area - δ₂ + 1 ≤ (a + 1) * (d + 1) := by
    have hid : (a + 1) * (d + 1) - (A_area - δ₂) =
        ((α : ℤ) + 1) * ((γ₁ : ℤ) - β + 1) - (δ₂ : ℤ) * ((m : ℤ) - β) := by
      dsimp [a, d, A_area]; ring
    linarith only [hfail1, hid]
  have hineq2 : D_area - γ₂ + 1 ≤ (c + 1) * (b + 1) := by
    have hid : (c + 1) * (b + 1) - (D_area - γ₂) =
        ((β : ℤ) + 1) * ((δ₁ : ℤ) - α + 1) - (γ₂ : ℤ) * ((n : ℤ) - α) := by
      dsimp [b, c, D_area]; ring
    linarith only [hfail2, hid]
  have hhelp' : (a + b) * (c + d) ≤ A_area + D_area - γ₂ - δ₂ - 3 := by
    have hlhs : ((γ₁ : ℤ) - γ₂) * ((δ₁ : ℤ) - δ₂) = (a + b) * (c + d) := by dsimp [a, b, c, d]; ring
    have hrhs : (γ₂ : ℤ) * ((n : ℤ) - δ₁ - 1) + (δ₂ : ℤ) * ((m : ℤ) - γ₁ - 1) - 3 =
        A_area + D_area - γ₂ - δ₂ - 3 := by dsimp [A_area, D_area]; ring
    linarith only [help, hlhs, hrhs]
  have hineq4_of : β = γ₁ → D_area - γ₂ + 1 ≤ c * (b + 1) := fun hβ_eq ↦ by
    have hf4 := hfail4 hβ_eq
    have hid : c * (b + 1) - (D_area - γ₂) =
        (β : ℤ) * ((δ₁ : ℤ) - α + 1) - (γ₂ : ℤ) * ((n : ℤ) - α) := by dsimp [b, c, D_area]; ring
    linarith only [hf4, hid]
  rcases eq_or_lt_of_le hα_hi with hα_eq_δ₁ | hα_lt_δ₁
  · have hb_zero : b = 0 := by dsimp [b]; omega
    have hf3 := hfail3 hα_eq_δ₁
    have hineq3 : A_area - δ₂ + 1 ≤ a * (d + 1) := by
      have hid : a * (d + 1) - (A_area - δ₂) =
          (α : ℤ) * ((γ₁ : ℤ) - β + 1) - (δ₂ : ℤ) * ((m : ℤ) - β) := by dsimp [a, d, A_area]; ring
      linarith only [hf3, hid]
    rcases eq_or_lt_of_le hβ_hi with hβ_eq_γ₁ | _
    · have hd_zero : d = 0 := by dsimp [d]; omega
      have hineq4 := hineq4_of hβ_eq_γ₁
      have halg : (a - 1) * (c - 1) + 4 =
          ((a + b) * (c + d) + 5) - (a * (d + 1) + c * (b + 1)) := by rw [hb_zero, hd_zero]; ring
      linarith only [hac_nonneg, hineq3, hineq4, hhelp', halg]
    · have halg : (a - 1) * (c - 1) + 3 =
          ((a + b) * (c + d) + 5) - (a * (d + 1) + (c + 1) * (b + 1)) := by rw [hb_zero]; ring
      linarith only [hac_nonneg, hineq3, hineq2, hhelp', halg]
  · have hb1 : 1 ≤ b := by dsimp [b]; omega
    rcases eq_or_lt_of_le hβ_hi with hβ_eq_γ₁ | hβ_lt_γ₁
    · have hd_zero : d = 0 := by dsimp [d]; omega
      have hineq4 := hineq4_of hβ_eq_γ₁
      have halg : (a - 1) * (c - 1) + 3 =
          ((a + b) * (c + d) + 5) - ((a + 1) * (d + 1) + c * (b + 1)) := by rw [hd_zero]; ring
      linarith only [hac_nonneg, hineq1, hineq4, hhelp', halg]
    · have hd1 : 1 ≤ d := by dsimp [d]; omega
      have hbd_nonneg : 0 ≤ (b - 1) * (d - 1) := mul_nonneg (by linarith) (by linarith)
      have halg : (a - 1) * (c - 1) + (b - 1) * (d - 1) + 1 =
          ((a + b) * (c + d) + 5) - ((a + 1) * (d + 1) + (c + 1) * (b + 1)) := by ring
      linarith only [hac_nonneg, hbd_nonneg, hineq1, hineq2, hhelp', halg]

/-- **Pure directed graphicality corollary of the directed area-sum theorem**: on `Fin n` (`m = n
= f`), if `satisfiesPD3Prime` holds, then every degree pair `(C, D)` in the strict interior of
`[γ₂, γ₁]^n × [δ₂, δ₁]^n` is a digraphic directed degree sequence. -/
theorem isDigraphic_of_elp {n γ₁ γ₂ δ₁ δ₂ : ℕ} {C D : Fin n → ℕ}
    (hγ₂ : 0 < γ₂) (hγ : γ₂ < γ₁) (hγ₁ : γ₁ + 1 ≤ n)
    (hδ₂ : 0 < δ₂) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ + 1 ≤ n)
    (help : ((γ₁ : ℤ) - γ₂) * ((δ₁ : ℤ) - δ₂) ≤
      (γ₂ : ℤ) * ((n : ℤ) - δ₁ - 1) + (δ₂ : ℤ) * ((n : ℤ) - γ₁ - 1) - 3)
    (hC : ∀ i, γ₂ ≤ C i ∧ C i ≤ γ₁) (hD : ∀ i, δ₂ ≤ D i ∧ D i ≤ δ₁)
    (hsum : ∑ i, C i = ∑ i, D i)
    (hlo : max (n * γ₂) (n * δ₂) < ∑ i, C i) (hhi : ∑ i, C i < min (n * γ₁) (n * δ₁)) :
    IsDirectedDegreeSeq C D ∧ Digraph.IsDigraphic C D := by
  have hdir : IsDirectedDegreeSeq C D :=
    ⟨fun i ↦ ⟨(hC i).2.trans_lt hγ₁, (hD i).2.trans_lt hδ₁, by have := (hC i).1; omega⟩, hsum⟩
  have hfull := isFullyFFreeGraphic_verySimpleFFreeRegion_of_elp (f := n)
    hγ₂ hγ hγ₁ hδ₂ hδ hδ₁ (by simp) help
  have hmem : (C, D, canonicalMatching n n n) ∈ verySimpleFFreeRegion n γ₁ γ₂ n δ₁ δ₂ n :=
    mem_verySimpleFFreeRegion_iff.mpr ⟨∑ i, C i, ⟨hlo, hhi⟩,
      mem_simpleFFreeRegion_iff.mpr ⟨isPartialMatching_canonicalMatching n n n,
        ncard_canonicalMatching (n := n) (m := n) (f := n) (by simp),
        mem_basicFFreeRegion_iff.mpr ⟨hγ₁, hδ₁, hC, hD, rfl, hsum.symm⟩⟩⟩
  exact ⟨hdir, (isFFreeGraphic_canonicalMatching_self_iff n C D).mp (hfull _ hmem)⟩

/-- **Comparison of `φ₃''` and `φ₃'`, containment direction for `satisfiesAlakitPrinted`**: whenever
`5 ≤ δ₂ * (m - γ₁ - 2) + (m - γ₁)` and `5 ≤ γ₂ * (n - δ₁ - 2) + (n - δ₁)`, every parameter tuple
satisfying `satisfiesAlakitPrinted` also satisfies `satisfiesPD3Prime` (`φ₃''`). -/
theorem satisfiesAlakitPrinted_imp_pd3Prime {n m γ₁ γ₂ δ₁ δ₂ : ℕ}
    (hb1 : 5 ≤ (δ₂ : ℤ) * ((m : ℤ) - γ₁ - 2) + ((m : ℤ) - γ₁))
    (hb2 : 5 ≤ (γ₂ : ℤ) * ((n : ℤ) - δ₁ - 2) + ((n : ℤ) - δ₁))
    (h : satisfiesAlakitPrinted n m γ₁ γ₂ δ₁ δ₂) : satisfiesPD3Prime n m γ₁ γ₂ δ₁ δ₂ := by
  rw [satisfiesAlakitPrinted_def] at h; rw [satisfiesPD3Prime_def]
  have hmax : max ((γ₂ : ℤ) * ((n : ℤ) - δ₁ - 1) + δ₂ + γ₁ - m)
      ((δ₂ : ℤ) * ((m : ℤ) - γ₁ - 1) + γ₂ + δ₁ - n) ≤
      (γ₂ : ℤ) * ((n : ℤ) - δ₁ - 1) + (δ₂ : ℤ) * ((m : ℤ) - γ₁ - 1) - 5 :=
    max_le (by linarith) (by linarith)
  linarith

/-- **Comparison of `φ₃''` and `φ₃'`, containment direction for `satisfiesAlakitRepaired`**:
whenever `5 ≤ δ₂ * (m - γ₁ - 2) + (n - γ₁)` and `5 ≤ γ₂ * (n - δ₁ - 2) + (m - δ₁)`, every
parameter tuple satisfying `satisfiesAlakitRepaired` also satisfies `satisfiesPD3Prime` (`φ₃''`).
-/
theorem satisfiesAlakitRepaired_imp_pd3Prime {n m γ₁ γ₂ δ₁ δ₂ : ℕ}
    (hb1 : 5 ≤ (δ₂ : ℤ) * ((m : ℤ) - γ₁ - 2) + ((n : ℤ) - γ₁))
    (hb2 : 5 ≤ (γ₂ : ℤ) * ((n : ℤ) - δ₁ - 2) + ((m : ℤ) - δ₁))
    (h : satisfiesAlakitRepaired n m γ₁ γ₂ δ₁ δ₂) : satisfiesPD3Prime n m γ₁ γ₂ δ₁ δ₂ := by
  rw [satisfiesAlakitRepaired_def] at h; rw [satisfiesPD3Prime_def]
  have hmax : max ((γ₂ : ℤ) * ((n : ℤ) - δ₁ - 1) + δ₂ + γ₁ - n)
      ((δ₂ : ℤ) * ((m : ℤ) - γ₁ - 1) + γ₂ + δ₁ - m) ≤
      (γ₂ : ℤ) * ((n : ℤ) - δ₁ - 1) + (δ₂ : ℤ) * ((m : ℤ) - γ₁ - 1) - 5 :=
    max_le (by linarith) (by linarith)
  linarith

/-- **Comparison of `φ₃''` and `φ₃'`, strict extension family + non-vacuity witness**: for every
`1 ≤ k`, `(n = 5 * k + 7, γ₁ = δ₁ = 3 * k + 4, γ₂ = δ₂ = k + 2, f = n)` has nonempty
`verySimpleFFreeRegion`, satisfies `satisfiesPD3Prime` (hence is fully `F`-free graphic), and
fails `satisfiesAlakitPrinted`, `satisfiesAlakitRepaired`, and `satisfiesPD1`. -/
theorem elp_strictly_extends_alakit_family {k : ℕ} (hk : 1 ≤ k) :
    let n := 5 * k + 7; let γ₁ := 3 * k + 4; let γ₂ := k + 2
    0 < γ₂ ∧ γ₂ < γ₁ ∧ γ₁ + 1 ≤ n ∧ (verySimpleFFreeRegion n γ₁ γ₂ n γ₁ γ₂ n).Nonempty ∧
      satisfiesPD3Prime n n γ₁ γ₂ γ₁ γ₂ ∧
      IsFullyFFreeGraphic (verySimpleFFreeRegion n γ₁ γ₂ n γ₁ γ₂ n) ∧
      ¬ satisfiesAlakitPrinted n n γ₁ γ₂ γ₁ γ₂ ∧ ¬ satisfiesAlakitRepaired n n γ₁ γ₂ γ₁ γ₂ ∧
      ¬ satisfiesPD1 n γ₁ γ₂ γ₁ γ₂ := by
  intro n γ₁ γ₂
  have hγ₂ : 0 < γ₂ := by change 0 < k + 2; omega
  have hγ : γ₂ < γ₁ := by change k + 2 < 3 * k + 4; omega
  have hγ₁ : γ₁ + 1 ≤ n := by change 3 * k + 4 + 1 ≤ 5 * k + 7; omega
  have hne : (verySimpleFFreeRegion n γ₁ γ₂ n γ₁ γ₂ n).Nonempty := by
    set s := n * γ₂ + 1
    have hs_lo : max (n * γ₂) (n * γ₂) < s := by rw [max_self]; omega
    have hs_hi : s < min (n * γ₁) (n * γ₁) := by rw [min_self]; dsimp [s, n, γ₁, γ₂]; nlinarith
    exact ⟨legTriple s n γ₁ γ₂ n γ₁ γ₂ n, mem_verySimpleFFreeRegion_iff.mpr
      ⟨s, ⟨hs_lo, hs_hi⟩, legTriple_mem_simpleFFreeRegion hγ hγ₁ hγ hγ₁ (by simp) hs_lo.le
        hs_hi.le⟩⟩
  have hpd3 : satisfiesPD3Prime n n γ₁ γ₂ γ₁ γ₂ := by
    rw [satisfiesPD3Prime_def]; dsimp [n, γ₁, γ₂]; nlinarith
  have hnprt : ¬ satisfiesAlakitPrinted n n γ₁ γ₂ γ₁ γ₂ := by
    rw [satisfiesAlakitPrinted_def, max_self]; dsimp [n, γ₁, γ₂]; nlinarith
  exact ⟨hγ₂, hγ, hγ₁, hne, hpd3,
    isFullyFFreeGraphic_verySimpleFFreeRegion_of_elp hγ₂ hγ hγ₁ hγ₂ hγ hγ₁ (by simp) hpd3, hnprt,
    fun h ↦ hnprt ((satisfiesAlakitPrinted_iff_repaired_of_eq rfl).mpr h),
    by rw [satisfiesPD1_def, max_self]; dsimp [n, γ₁, γ₂]; nlinarith⟩

/-- **Comparison of `φ₃''` and `φ₃'`, small-`min(δ₂, γ₂)` failure witness**: on
`(n = 6, m = 6, f = 6, γ₁ = 4, γ₂ = 1, δ₁ = 2, δ₂ = 1)` (`min(δ₂, γ₂) = 1`, `max(δ₁, γ₁) < n - 1`),
`verySimpleFFreeRegion 6 4 1 6 2 1 6` is nonempty and satisfies `satisfiesAlakitPrinted`,
`satisfiesAlakitRepaired`, and `satisfiesPD1`, whereas `satisfiesPD3Prime` fails. -/
theorem alakit_not_imp_elp_small_min_witness :
    min 1 1 = 1 ∧ max 2 4 < 6 - 1 ∧ (verySimpleFFreeRegion 6 4 1 6 2 1 6).Nonempty ∧
      satisfiesAlakitPrinted 6 6 4 1 2 1 ∧ satisfiesAlakitRepaired 6 6 4 1 2 1 ∧
      satisfiesPD1 6 4 1 2 1 ∧ ¬ satisfiesPD3Prime 6 6 4 1 2 1 :=
  ⟨by decide, by decide, ⟨legTriple 9 6 4 1 6 2 1 6, mem_verySimpleFFreeRegion_iff.mpr
      ⟨9, ⟨by decide, by decide⟩, legTriple_mem_simpleFFreeRegion (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)⟩⟩,
    by rw [satisfiesAlakitPrinted_def]; decide, by rw [satisfiesAlakitRepaired_def]; decide,
    by rw [satisfiesPD1_def]; decide, by rw [satisfiesPD3Prime_def]; decide⟩

/-- **Comparison of `φ₃''` and `φ₃'`, large-`max(δ₁, γ₁)` failure witness**: on
`(n = 12, m = 12, f = 12, γ₁ = 11, γ₂ = 8, δ₁ = 11, δ₂ = 8)` (`max(δ₁, γ₁) = n - 1`),
`verySimpleFFreeRegion 12 11 8 12 11 8 12` is nonempty and satisfies `satisfiesAlakitPrinted`,
`satisfiesAlakitRepaired`, and `satisfiesPD1`, while `satisfiesPD3Prime` and `IsFullyFFreeGraphic`
both fail. -/
theorem alakit_not_imp_elp_large_max_witness :
    max 11 11 = 12 - 1 ∧ (verySimpleFFreeRegion 12 11 8 12 11 8 12).Nonempty ∧
      satisfiesAlakitPrinted 12 12 11 8 11 8 ∧ satisfiesAlakitRepaired 12 12 11 8 11 8 ∧
      satisfiesPD1 12 11 8 11 8 ∧ ¬ satisfiesPD3Prime 12 12 11 8 11 8 ∧
      ¬ IsFullyFFreeGraphic (verySimpleFFreeRegion 12 11 8 12 11 8 12) := by
  have hex := example_alakit_region_not_fullyFFreeGraphic (n := 12) (k := 1) (by decide) (by decide)
  dsimp only at hex; rcases hex with ⟨-, -, -, -, -, -, hv1, -, -, -, -, -, hprt, hpd1, hnfull⟩
  exact ⟨by decide, ⟨_, hv1⟩, hprt, (satisfiesAlakitPrinted_iff_repaired_of_eq rfl).mp hprt, hpd1,
    by rw [satisfiesPD3Prime_def]; decide, hnfull⟩

/-- **Asymmetric intended-domain witness for the directed area-sum theorem**: on
`(n = 12, m = 10, f = 7, γ₁ = 6, γ₂ = 3, δ₁ = 7, δ₂ = 4)` (`m < n`, `f < min n m`, `γ₁ ≠ δ₁`,
`γ₂ ≠ δ₂`), all standing assumptions and `satisfiesPD3Prime` hold jointly, and
`verySimpleFFreeRegion 12 6 3 10 7 4 7` is nonempty and fully `F`-free graphic. -/
theorem elp_asymmetric_nonempty_witness :
    10 < 12 ∧ 7 < min 12 10 ∧ (0 < 3 ∧ 3 < 6 ∧ 6 + 1 ≤ 10) ∧ (0 < 4 ∧ 4 < 7 ∧ 7 + 1 ≤ 12) ∧
      satisfiesPD3Prime 12 10 6 3 7 4 ∧ (verySimpleFFreeRegion 12 6 3 10 7 4 7).Nonempty ∧
      IsFullyFFreeGraphic (verySimpleFFreeRegion 12 6 3 10 7 4 7) := by
  have hpd3 : satisfiesPD3Prime 12 10 6 3 7 4 := by rw [satisfiesPD3Prime_def]; decide
  exact ⟨by decide, by decide, ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    hpd3, ⟨legTriple 50 12 6 3 10 7 4 7, mem_verySimpleFFreeRegion_iff.mpr
      ⟨50, ⟨by decide, by decide⟩, legTriple_mem_simpleFFreeRegion (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)⟩⟩,
    isFullyFFreeGraphic_verySimpleFFreeRegion_of_elp (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hpd3⟩

/-- End-to-end `(n * m)^5` perturbation bound for very simple `F`-free regions satisfying
`satisfiesPD3Prime`. -/
theorem perturbationRatio_le_of_elp {n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    {C : Fin n → ℕ} {D : Fin m → ℕ} {F : Set (Fin n × Fin m)}
    (hγ₂ : 0 < γ₂) (hγ : γ₂ < γ₁) (hγ₁ : γ₁ + 1 ≤ m)
    (hδ₂ : 0 < δ₂) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ + 1 ≤ n) (hf : f ≤ min n m)
    (help : ((γ₁ : ℤ) - γ₂) * ((δ₁ : ℤ) - δ₂) ≤
      (γ₂ : ℤ) * ((n : ℤ) - δ₁ - 1) + (δ₂ : ℤ) * ((m : ℤ) - γ₁ - 1) - 3)
    (hmem : (C, D, F) ∈ verySimpleFFreeRegion n γ₁ γ₂ m δ₁ δ₂ f) :
    perturbationRatio C D F ≤ ((n * m : ℕ) : ℝ) ^ 5 :=
  perturbationRatio_le_of_isFullyFFreeGraphic_verySimpleFFreeRegion
    (isFullyFFreeGraphic_verySimpleFFreeRegion_of_elp hγ₂ hγ hγ₁ hδ₂ hδ hδ₁ hf help) hmem

/-- Concrete `(X : Polynomial ℝ) ^ 10` polynomial stability for very simple `F`-free regions
satisfying `satisfiesPD3Prime`. -/
theorem isPolyStableWith_verySimpleFFreeRegion_of_elp {n γ₁ γ₂ m δ₁ δ₂ f : ℕ}
    (hγ₂ : 0 < γ₂) (hγ : γ₂ < γ₁) (hγ₁ : γ₁ + 1 ≤ m)
    (hδ₂ : 0 < δ₂) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ + 1 ≤ n) (hf : f ≤ min n m)
    (help : ((γ₁ : ℤ) - γ₂) * ((δ₁ : ℤ) - δ₂) ≤
      (γ₂ : ℤ) * ((n : ℤ) - δ₁ - 1) + (δ₂ : ℤ) * ((m : ℤ) - γ₁ - 1) - 3) :
    IsPolyStableWith (verySimpleFFreeRegion n γ₁ γ₂ m δ₁ δ₂ f)
      ((Polynomial.X : Polynomial ℝ) ^ 10) :=
  isPolyStableWith_verySimpleFFreeRegion
    (isFullyFFreeGraphic_verySimpleFFreeRegion_of_elp hγ₂ hγ hγ₁ hδ₂ hδ hδ₁ hf help)

end TheoremELP

end Papers.arxiv_2610_35777
