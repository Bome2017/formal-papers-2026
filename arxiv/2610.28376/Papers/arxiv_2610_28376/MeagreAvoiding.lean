module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Salo, Ingrid Vukusic, Charlie Wilson,
   "Avoiding abelian squares with three colours in the continuous setting", arXiv:2610.28376,
   https://arxiv.org/abs/2610.28376. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.KyFanEquilibrium
public import Papers.arxiv_2610_28376.ColouringSpace

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# KKM Stability and Meagreness of Three-Colourings Avoiding Abelian Squares

This module formalizes Section 3 of Salo–Vukusic–Wilson (`arXiv:2610.28376v1`), showing that
although continuous abelian squares can be avoided with three colours, the avoiding colourings
form a meagre subset of $\mathcal{M}$ while colourings containing an abelian square contain a
dense open subset and are therefore non-meagre, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.28376».kkm_triangle`: the two-dimensional KKM lemma for a closed cover of a
  triangle in $\mathbb{R}^2$.
- `Papers.«arxiv-2610.28376».kkm_rectangle`: the rectangular form of the two-dimensional KKM
  lemma.
- `Papers.«arxiv-2610.28376».spernerBaseColouring`,
  `Papers.«arxiv-2610.28376».exists_isAbelianSquare_of_distSet_le_half`: the five-piece base
  colouring $f$ such that every colouring $g$ with $d_{[-9, 9]}(g, f) \le 1/2$ contains an abelian
  square in $[-9, 9]$.
- `Papers.«arxiv-2610.28376».scaledSperner`,
  `Papers.«arxiv-2610.28376».exists_dense_isOpen_subset_hasAbelianSquare`: rescaling onto
  $[-\varepsilon, \varepsilon]$ shows that $\{g \in \mathcal{M} : g \text{ has an abelian square}\}$
  contains a dense open subset.
- `Papers.«arxiv-2610.28376».isMeagre_avoidsAbelianSquares`: the set of abelian-square-avoiding
  three-colourings is meagre in $\mathcal{M}$.
- `Papers.«arxiv-2610.28376».baire_category_ball_iUnion`,
  `Papers.«arxiv-2610.28376».not_ball_subset_iUnion_isNowhereDense`,
  `Papers.«arxiv-2610.28376».not_isMeagre_hasAbelianSquare`: the Baire category theorem in
  complete metric spaces and non-meagreness of $\{g \in \mathcal{M} : g \text{ has an abelian
  square}\}$.

## Source correspondence

- `abelianSquares3colours_2026_10_16.tex` (`arXiv:2610.28376v1`), Section 3 (`sec:kkm-appl`):
  `lem:kkm`, `rem:rect`, `lem:Sperner-f`, `fig:kkm-appl`, `thm:not-first-cat`,
  `cor:3-avoiding-meagre`, `thm:Baire`, `cor:not-meagre`.
-/

public section

namespace Papers.arxiv_2610_28376

open Function MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ### Two-dimensional KKM lemma on triangles and rectangles (`lem:kkm`, `rem:rect`) -/

/-- Two-dimensional KKM lemma on a triangle: if closed sets $C_R, C_G, C_B \subseteq \mathbb{R}^2$
satisfy the KKM vertex, edge, and triangle covering conditions for vertices $x_R, x_G, x_B$, then
$C_R \cap C_G \cap C_B \cap \mathrm{conv}\{x_R, x_G, x_B\} \ne \emptyset$. -/
theorem kkm_triangle {xR xG xB : ℝ × ℝ} {C_R C_G C_B : Set (ℝ × ℝ)}
    (hCR_closed : IsClosed C_R) (hCG_closed : IsClosed C_G) (hCB_closed : IsClosed C_B)
    (hxR : xR ∈ C_R) (hxG : xG ∈ C_G) (hxB : xB ∈ C_B)
    (hRG : segment ℝ xR xG ⊆ C_R ∪ C_G) (hRB : segment ℝ xR xB ⊆ C_R ∪ C_B)
    (hGB : segment ℝ xG xB ⊆ C_G ∪ C_B)
    (hcov : convexHull ℝ ({xR, xG, xB} : Set (ℝ × ℝ)) ⊆ C_R ∪ C_G ∪ C_B) :
    (C_R ∩ C_G ∩ C_B ∩ convexHull ℝ ({xR, xG, xB} : Set (ℝ × ℝ))).Nonempty := by
  let v : Fin 3 → ℝ × ℝ := ![xR, xG, xB]
  let b : (Fin 3 → ℝ) → ℝ × ℝ := fun w ↦ w 0 • xR + w 1 • xG + w 2 • xB
  have hb_cont : Continuous b :=
    (((continuous_apply 0).smul continuous_const).add
      ((continuous_apply 1).smul continuous_const)).add
      ((continuous_apply 2).smul continuous_const)
  have hb_hull : ∀ w ∈ kkmSimplex (Fin 3),
      b w ∈ convexHull ℝ ({xR, xG, xB} : Set (ℝ × ℝ)) := fun w hw ↦ by
    have hb_eq : b w = ∑ i : Fin 3, w i • v i := by rw [Fin.sum_univ_three]; rfl
    rw [hb_eq]
    refine (convex_convexHull ℝ ({xR, xG, xB} : Set (ℝ × ℝ))).sum_mem
      (fun i _ ↦ hw.1 i) hw.2 fun i _ ↦ subset_convexHull ℝ _ ?_
    fin_cases i <;> simp [v]
  let C : Fin 3 → Set (Fin 3 → ℝ) := ![
    kkmSimplex (Fin 3) ∩ b ⁻¹' C_R,
    kkmSimplex (Fin 3) ∩ b ⁻¹' C_G,
    kkmSimplex (Fin 3) ∩ b ⁻¹' C_B]
  have hC_closed : ∀ i, IsClosed (C i) := fun i ↦ by
    have hcl := (isCompact_kkmSimplex (Fin 3)).isClosed
    fin_cases i
    · exact hcl.inter (hCR_closed.preimage hb_cont)
    · exact hcl.inter (hCG_closed.preimage hb_cont)
    · exact hcl.inter (hCB_closed.preimage hb_cont)
  have hC_ne : ∀ i, (C i).Nonempty := fun i ↦ by
    fin_cases i
    · exact ⟨![1, 0, 0], ⟨fun j ↦ by fin_cases j <;> norm_num,
        by rw [Fin.sum_univ_three]; norm_num⟩, by simpa [b] using hxR⟩
    · exact ⟨![0, 1, 0], ⟨fun j ↦ by fin_cases j <;> norm_num,
        by rw [Fin.sum_univ_three]; norm_num⟩, by simpa [b] using hxG⟩
    · exact ⟨![0, 0, 1], ⟨fun j ↦ by fin_cases j <;> norm_num,
        by rw [Fin.sum_univ_three]; norm_num⟩, by simpa [b] using hxB⟩
  have hC_cov : ∀ w ∈ kkmSimplex (Fin 3), ∃ i : Fin 3, 0 < w i ∧ w ∈ C i := fun w hw ↦ by
    have hw_sum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw.2
    have h0nn := hw.1 0
    have h1nn := hw.1 1
    have h2nn := hw.1 2
    by_cases h0 : w 0 = 0
    · by_cases h1 : w 1 = 0
      · exact ⟨2, by linarith, hw, by simpa [b, h0, h1, show w 2 = 1 by linarith] using hxB⟩
      · have h1pos : 0 < w 1 := lt_of_le_of_ne h1nn (Ne.symm h1)
        by_cases h2 : w 2 = 0
        · exact ⟨1, h1pos, hw, by simpa [b, h0, h2, show w 1 = 1 by linarith] using hxG⟩
        · have h2pos : 0 < w 2 := lt_of_le_of_ne h2nn (Ne.symm h2)
          have hseg : b w ∈ segment ℝ xG xB := by
            rw [segment_eq_image₂]
            exact ⟨(w 1, w 2), ⟨h1nn, h2nn, by linarith⟩, by simp [b, h0]⟩
          rcases hGB hseg with h | h
          · exact ⟨1, h1pos, hw, h⟩
          · exact ⟨2, h2pos, hw, h⟩
    · have h0pos : 0 < w 0 := lt_of_le_of_ne h0nn (Ne.symm h0)
      by_cases h1 : w 1 = 0
      · by_cases h2 : w 2 = 0
        · exact ⟨0, h0pos, hw, by simpa [b, h1, h2, show w 0 = 1 by linarith] using hxR⟩
        · have h2pos : 0 < w 2 := lt_of_le_of_ne h2nn (Ne.symm h2)
          have hseg : b w ∈ segment ℝ xR xB := by
            rw [segment_eq_image₂]
            exact ⟨(w 0, w 2), ⟨h0nn, h2nn, by linarith⟩, by simp [b, h1]⟩
          rcases hRB hseg with h | h
          · exact ⟨0, h0pos, hw, h⟩
          · exact ⟨2, h2pos, hw, h⟩
      · have h1pos : 0 < w 1 := lt_of_le_of_ne h1nn (Ne.symm h1)
        by_cases h2 : w 2 = 0
        · have hseg : b w ∈ segment ℝ xR xG := by
            rw [segment_eq_image₂]
            exact ⟨(w 0, w 1), ⟨h0nn, h1nn, by linarith⟩, by simp [b, h2]⟩
          rcases hRG hseg with h | h
          · exact ⟨0, h0pos, hw, h⟩
          · exact ⟨1, h1pos, hw, h⟩
        · have h2pos : 0 < w 2 := lt_of_le_of_ne h2nn (Ne.symm h2)
          rcases hcov (hb_hull w hw) with (h | h) | h
          · exact ⟨0, h0pos, hw, h⟩
          · exact ⟨1, h1pos, hw, h⟩
          · exact ⟨2, h2pos, hw, h⟩
  obtain ⟨w, hw, hall⟩ := exists_mem_kkmSimplex_forall_mem_of_isClosed hC_closed hC_ne hC_cov
  exact ⟨b w, ⟨⟨⟨(hall 0).2, (hall 1).2⟩, (hall 2).2⟩, hb_hull w hw⟩⟩

/-- Rectangular form of the two-dimensional KKM lemma (`rem:rect`), proved by continuously
mapping the standard triangle $\mathrm{conv}\{(0,0), (1,0), (0,1)\}$ onto $[a, b] \times [c, d]$
so that the third edge splits into the two sides $\overline{x_B v_4}$ and $\overline{v_4 x_R}$. -/
theorem kkm_rectangle {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {C_R C_G C_B : Set (ℝ × ℝ)}
    (hCR_closed : IsClosed C_R) (hCG_closed : IsClosed C_G) (hCB_closed : IsClosed C_B)
    (hxR : (a, c) ∈ C_R) (hxG : (b, c) ∈ C_G) (hxB : (b, d) ∈ C_B)
    (hRG : segment ℝ (a, c) (b, c) ⊆ C_R ∪ C_G)
    (hGB : segment ℝ (b, c) (b, d) ⊆ C_G ∪ C_B)
    (hRB₁ : segment ℝ (b, d) (a, d) ⊆ C_R ∪ C_B)
    (hRB₂ : segment ℝ (a, d) (a, c) ⊆ C_R ∪ C_B)
    (hcov : Icc a b ×ˢ Icc c d ⊆ C_R ∪ C_G ∪ C_B) :
    (C_R ∩ C_G ∩ C_B ∩ (Icc a b ×ˢ Icc c d)).Nonempty := by
  let ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (max p.1 (2 * p.1 + 2 * p.2 - 1), min (2 * p.2) (1 - p.1))
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (a + (b - a) * (ψ p).1, c + (d - c) * (ψ p).2)
  have hψ_cont : Continuous ψ :=
    (continuous_fst.max
      (((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd)).sub continuous_const)).prodMk
      ((continuous_const.mul continuous_snd).min (continuous_const.sub continuous_fst))
  have hφ_cont : Continuous φ :=
    (continuous_const.add (continuous_const.mul (continuous_fst.comp hψ_cont))).prodMk
      (continuous_const.add (continuous_const.mul (continuous_snd.comp hψ_cont)))
  let T : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  have hT_conv : Convex ℝ T := by
    rintro p ⟨hp1, hp2, hp12⟩ q ⟨hq1, hq2, hq12⟩ u v hu hv huv
    refine ⟨add_nonneg (mul_nonneg hu hp1) (mul_nonneg hv hq1),
      add_nonneg (mul_nonneg hu hp2) (mul_nonneg hv hq2), ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    nlinarith
  have hhull_T : convexHull ℝ ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ)) ⊆ T :=
    convexHull_min (fun p hp ↦ by rcases hp with rfl | rfl | rfl <;> simp [T]) hT_conv
  have hφ_rect : ∀ p ∈ T, φ p ∈ Icc a b ×ˢ Icc c d := by
    rintro p ⟨hp1, hp2, hp12⟩
    have hψ1_0 : 0 ≤ (ψ p).1 := le_trans hp1 (le_max_left _ _)
    have hψ1_1 : (ψ p).1 ≤ 1 := max_le (by linarith) (by linarith)
    have hψ2_0 : 0 ≤ (ψ p).2 := le_min (by linarith) (by linarith)
    have hψ2_1 : (ψ p).2 ≤ 1 := le_trans (min_le_right _ _) (by linarith)
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hdc : 0 ≤ d - c := sub_nonneg.mpr hcd
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hφ00 : φ (0, 0) = (a, c) := by ext <;> dsimp [φ, ψ] <;> norm_num
  have hφ10 : φ (1, 0) = (b, c) := by ext <;> dsimp [φ, ψ] <;> norm_num
  have hφ01 : φ (0, 1) = (b, d) := by ext <;> dsimp [φ, ψ] <;> norm_num
  have hseg01 : φ '' segment ℝ (0, 0) (1, 0) ⊆ segment ℝ (a, c) (b, c) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [segment_eq_image] at hp ⊢
    rcases hp with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    dsimp only
    rw [show (1 - t) • ((0 : ℝ), (0 : ℝ)) + t • (1, 0) = (t, 0) from
      Prod.ext (by dsimp; ring) (by dsimp; ring)]
    have hψ : ψ (t, 0) = (t, 0) :=
      Prod.ext (max_eq_left (by linarith)) ((min_eq_left (by linarith)).trans (by norm_num))
    dsimp only [φ]
    rw [hψ]
    exact ⟨t, ⟨ht0, ht1⟩, Prod.ext (by dsimp; ring) (by dsimp; ring)⟩
  have hseg12 : φ '' segment ℝ (1, 0) (0, 1) ⊆ segment ℝ (b, c) (b, d) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [segment_eq_image] at hp ⊢
    rcases hp with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    dsimp only
    rw [show (1 - t) • ((1 : ℝ), (0 : ℝ)) + t • (0, 1) = (1 - t, t) from
      Prod.ext (by dsimp; ring) (by dsimp; ring)]
    have hψ : ψ (1 - t, t) = (1, t) :=
      Prod.ext ((max_eq_right (by linarith)).trans (by ring))
        ((min_eq_right (by linarith)).trans (by ring))
    dsimp only [φ]
    rw [hψ]
    exact ⟨t, ⟨ht0, ht1⟩, Prod.ext (by dsimp; ring) (by dsimp; ring)⟩
  have hseg02 : φ '' segment ℝ (0, 0) (0, 1) ⊆
      segment ℝ (b, d) (a, d) ∪ segment ℝ (a, d) (a, c) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [segment_eq_image] at hp
    rcases hp with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    dsimp only
    rw [show (1 - t) • ((0 : ℝ), (0 : ℝ)) + t • (0, 1) = (0, t) from
      Prod.ext (by dsimp; ring) (by dsimp; ring)]
    by_cases ht : t ≤ 1 / 2
    · refine Or.inr ?_
      rw [segment_eq_image]
      have hψ : ψ (0, t) = (0, 2 * t) :=
        Prod.ext (max_eq_left (by linarith)) (min_eq_left (by linarith))
      dsimp only [φ]
      rw [hψ]
      exact ⟨1 - 2 * t, ⟨by linarith, by linarith⟩, Prod.ext (by dsimp; ring) (by dsimp; ring)⟩
    · refine Or.inl ?_
      rw [segment_eq_image]
      have hψ : ψ (0, t) = (2 * t - 1, 1) :=
        Prod.ext ((max_eq_right (by linarith)).trans (by ring))
          ((min_eq_right (by linarith)).trans (by norm_num))
      dsimp only [φ]
      rw [hψ]
      exact ⟨2 - 2 * t, ⟨by linarith, by linarith⟩, Prod.ext (by dsimp; ring) (by dsimp; ring)⟩
  obtain ⟨p, ⟨⟨⟨hpR, hpG⟩, hpB⟩, hp_hull⟩⟩ :=
    kkm_triangle (hCR_closed.preimage hφ_cont) (hCG_closed.preimage hφ_cont)
      (hCB_closed.preimage hφ_cont) (by simpa [mem_preimage, hφ00] using hxR)
      (by simpa [mem_preimage, hφ10] using hxG) (by simpa [mem_preimage, hφ01] using hxB)
      (fun p hp ↦ hRG (hseg01 ⟨p, hp, rfl⟩))
      (fun p hp ↦ by rcases hseg02 ⟨p, hp, rfl⟩ with h1 | h2; exacts [hRB₁ h1, hRB₂ h2])
      (fun p hp ↦ hGB (hseg12 ⟨p, hp, rfl⟩))
      fun p hp ↦ hcov (hφ_rect p (hhull_T hp))
  exact ⟨φ p, ⟨⟨⟨hpR, hpG⟩, hpB⟩, hφ_rect p (hhull_T hp_hull)⟩⟩

/-! ### Stability of abelian squares around the five-piece colouring (`lem:Sperner-f`) -/

/-- Base five-piece colouring $f : \mathbb{R} \to \{R, G, B\}$ from Lemma `lem:Sperner-f`:
$G$ on $(-\infty, -3)$, $B$ on $[-3, -1)$, $R$ on $[-1, 1)$, $G$ on $[1, 3)$, and $B$ on
$[3, \infty)$. -/
noncomputable def spernerBaseColouring (x : ℝ) : Colour :=
  if x < -3 then .G else if x < -1 then .B else if x < 1 then .R else if x < 3 then .G else .B

theorem spernerBaseColouring_def (x : ℝ) :
    spernerBaseColouring x =
      if x < -3 then .G else if x < -1 then .B else if x < 1 then .R
      else if x < 3 then .G else .B := by
  rfl

/-- `spernerBaseColouring` is Borel measurable. -/
theorem measurable_spernerBaseColouring : Measurable spernerBaseColouring := by
  rw [show spernerBaseColouring = fun x ↦
      if x < -3 then .G else if x < -1 then .B else if x < 1 then .R
      else if x < 3 then .G else .B from funext spernerBaseColouring_def]
  exact Measurable.ite measurableSet_Iio measurable_const <|
    Measurable.ite measurableSet_Iio measurable_const <|
      Measurable.ite measurableSet_Iio measurable_const <|
        Measurable.ite measurableSet_Iio measurable_const measurable_const

private lemma preimage_spernerBaseColouring_R :
    spernerBaseColouring ⁻¹' {.R} = Ico (-1 : ℝ) 1 := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, spernerBaseColouring_def, mem_Ico]
  split_ifs with h1 h2 h3 h4 <;> constructor <;> intro h
  all_goals first | exact absurd h (by decide) | exact ⟨by linarith, h3⟩ | rfl | linarith

private lemma preimage_spernerBaseColouring_G :
    spernerBaseColouring ⁻¹' {.G} = Iio (-3 : ℝ) ∪ Ico 1 3 := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, spernerBaseColouring_def, mem_union, mem_Iio, mem_Ico]
  split_ifs with h1 h2 h3 h4 <;> constructor <;> intro h
  all_goals first
    | exact absurd h (by decide)
    | exact Or.inl h1
    | exact Or.inr ⟨by linarith, h4⟩
    | rfl
    | (rcases h with h | h <;> linarith)

private lemma preimage_spernerBaseColouring_B :
    spernerBaseColouring ⁻¹' {.B} = Ico (-3 : ℝ) (-1) ∪ Ici 3 := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, spernerBaseColouring_def, mem_union, mem_Ico, mem_Ici]
  split_ifs with h1 h2 h3 h4 <;> constructor <;> intro h
  all_goals first
    | exact absurd h (by decide)
    | exact Or.inl ⟨by linarith, h2⟩
    | exact Or.inr (by linarith)
    | rfl
    | (rcases h with h | h <;> linarith)

private lemma volume_real_inter_Icc_lipschitz (A : Set ℝ) (a₁ b₁ a₂ b₂ : ℝ) :
    |volume.real (A ∩ Icc a₁ b₁) - volume.real (A ∩ Icc a₂ b₂)| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  have hsub : ∀ p₁ q₁ p₂ q₂ : ℝ,
      volume.real (A ∩ Icc p₁ q₁) - volume.real (A ∩ Icc p₂ q₂) ≤ |p₁ - p₂| + |q₁ - q₂| := by
    intro p₁ q₁ p₂ q₂
    have hcov : A ∩ Icc p₁ q₁ ⊆ (A ∩ Icc p₂ q₂) ∪
        Icc (min p₁ p₂) (max p₁ p₂) ∪ Icc (min q₁ q₂) (max q₁ q₂) := by
      rintro x ⟨hxA, hp₁, hq₁⟩
      by_cases hx2 : p₂ ≤ x ∧ x ≤ q₂
      · exact Or.inl (Or.inl ⟨hxA, hx2⟩)
      · rcases not_and_or.mp hx2 with hlt | hgt
        · exact Or.inl (Or.inr ⟨le_trans (min_le_left _ _) hp₁,
            le_trans (lt_of_not_ge hlt).le (le_max_right _ _)⟩)
        · exact Or.inr ⟨le_trans (min_le_right _ _) (lt_of_not_ge hgt).le,
            le_trans hq₁ (le_max_left _ _)⟩
    have hv : volume (A ∩ Icc p₁ q₁) ≤ volume (A ∩ Icc p₂ q₂) +
        volume (Icc (min p₁ p₂) (max p₁ p₂)) + volume (Icc (min q₁ q₂) (max q₁ q₂)) :=
      (measure_mono hcov).trans
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    have hf1 : volume (A ∩ Icc p₁ q₁) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_right)
    have hf2 : volume (A ∩ Icc p₂ q₂) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_right)
    have htr := (ENNReal.toReal_le_toReal hf1
      (ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨hf2, measure_Icc_lt_top.ne⟩, measure_Icc_lt_top.ne⟩)).mpr hv
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf2, measure_Icc_lt_top.ne⟩)
      measure_Icc_lt_top.ne, ENNReal.toReal_add hf2 measure_Icc_lt_top.ne] at htr
    change volume.real (A ∩ Icc p₁ q₁) ≤ volume.real (A ∩ Icc p₂ q₂) +
      volume.real (Icc (min p₁ p₂) (max p₁ p₂)) +
      volume.real (Icc (min q₁ q₂) (max q₁ q₂)) at htr
    rw [Real.volume_real_Icc_of_le min_le_max, Real.volume_real_Icc_of_le min_le_max,
      max_sub_min_eq_abs, max_sub_min_eq_abs, abs_sub_comm p₂ p₁, abs_sub_comm q₂ q₁] at htr
    linarith
  rw [abs_le]
  exact ⟨by linarith [hsub a₂ b₂ a₁ b₁, abs_sub_comm a₂ a₁, abs_sub_comm b₂ b₁],
    hsub a₁ b₁ a₂ b₂⟩

private lemma continuous_volumeReal_inter_Icc (A : Set ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ volume.real (A ∩ Icc p.1 p.2)) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : |q.1 - p.1| < ε / 2 :=
    lt_of_le_of_lt (le_max_left _ _) (by simpa [Prod.dist_eq, Real.dist_eq] using hq)
  have h2 : |q.2 - p.2| < ε / 2 :=
    lt_of_le_of_lt (le_max_right _ _) (by simpa [Prod.dist_eq, Real.dist_eq] using hq)
  exact (volume_real_inter_Icc_lipschitz A q.1 q.2 p.1 p.2).trans_lt (by linarith)

private lemma ae_iff_of_subset_singleton {s t : Set ℝ} {c : ℝ}
    (h1 : s ⊆ t) (h2 : t \ s ⊆ {c}) : (s : Set ℝ) =ᵐ[volume] t := by
  refine ae_iff.mpr (measure_mono_null (t := {c}) (fun x hx ↦ ?_) Real.volume_singleton)
  by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t
  · exact False.elim (hx (iff_of_true hxs hxt))
  · exact False.elim (hxt (h1 hxs))
  · exact h2 ⟨hxt, hxs⟩
  · exact False.elim (hx (iff_of_false hxs hxt))

private lemma volumeReal_Ico_inter_Icc {u v a b : ℝ} :
    volume.real (Ico u v ∩ Icc a b) = max (min v b - max u a) 0 := by
  have hae : (Ico u v ∩ Icc a b : Set ℝ) =ᵐ[volume] Icc u v ∩ Icc a b :=
    ae_iff_of_subset_singleton (fun _ hx ↦ ⟨Ico_subset_Icc_self hx.1, hx.2⟩)
      fun _ ⟨⟨⟨_, hxv⟩, hxb⟩, hx2⟩ ↦ by_contra fun hne ↦ hx2 ⟨⟨‹_›, lt_of_le_of_ne hxv hne⟩, hxb⟩
  rw [measureReal_congr hae, Set.Icc_inter_Icc]
  exact Real.volume_real_Icc

private lemma volumeReal_Iio_inter_Icc {c a b : ℝ} :
    volume.real (Iio c ∩ Icc a b) = max (min c b - a) 0 := by
  have hae : (Iio c ∩ Icc a b : Set ℝ) =ᵐ[volume] Icc a (min c b) :=
    ae_iff_of_subset_singleton (fun _ ⟨hxc, ha, hb⟩ ↦ ⟨ha, le_min hxc.le hb⟩)
      fun _ ⟨⟨ha, hmin⟩, hx2⟩ ↦ by_contra fun hne ↦
        hx2 ⟨lt_of_le_of_ne (le_trans hmin (min_le_left _ _)) hne,
          ha, le_trans hmin (min_le_right _ _)⟩
  rw [measureReal_congr hae, Real.volume_real_Icc]

private lemma volumeReal_Ici_inter_Icc {c a b : ℝ} :
    volume.real (Ici c ∩ Icc a b) = max (b - max c a) 0 := by
  have heq : Ici c ∩ Icc a b = Icc (max c a) b := by
    ext x
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨max_le h1 h2, h3⟩,
      fun ⟨h1, h2⟩ ↦ ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, h2⟩⟩
  rw [heq, Real.volume_real_Icc]

private lemma volumeReal_union_inter_Icc {S₁ S₂ : Set ℝ}
    (hS₂ : MeasurableSet S₂) (hdisj : Disjoint S₁ S₂) (a b : ℝ) :
    volume.real ((S₁ ∪ S₂) ∩ Icc a b) =
      volume.real (S₁ ∩ Icc a b) + volume.real (S₂ ∩ Icc a b) := by
  rw [union_inter_distrib_right]
  refine measureReal_union (Disjoint.mono inter_subset_left inter_subset_left hdisj)
    (hS₂.inter measurableSet_Icc)
    (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_right))
    (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_right))

private lemma spernerBase_R_inter_Icc (a b : ℝ) :
    volume.real (spernerBaseColouring ⁻¹' {.R} ∩ Icc a b) =
      max (min 1 b - max (-1) a) 0 := by
  rw [preimage_spernerBaseColouring_R, volumeReal_Ico_inter_Icc]

private lemma spernerBase_G_inter_Icc (a b : ℝ) :
    volume.real (spernerBaseColouring ⁻¹' {.G} ∩ Icc a b) =
      max (min (-3) b - a) 0 + max (min 3 b - max 1 a) 0 := by
  rw [preimage_spernerBaseColouring_G,
    volumeReal_union_inter_Icc measurableSet_Ico
      (disjoint_iff_inf_le.mpr fun x ⟨hx1, hx2⟩ ↦ by linarith [hx1.out, hx2.1]) a b,
    volumeReal_Iio_inter_Icc, volumeReal_Ico_inter_Icc]

private lemma spernerBase_B_inter_Icc (a b : ℝ) :
    volume.real (spernerBaseColouring ⁻¹' {.B} ∩ Icc a b) =
      max (min (-1) b - max (-3) a) 0 + max (b - max 3 a) 0 := by
  rw [preimage_spernerBaseColouring_B,
    volumeReal_union_inter_Icc measurableSet_Ici
      (disjoint_iff_inf_le.mpr fun x ⟨hx1, hx2⟩ ↦ by linarith [hx1.2, hx2.out]) a b,
    volumeReal_Ico_inter_Icc, volumeReal_Ici_inter_Icc]

private lemma segment_horiz_subset {a b c : ℝ} (hab : a ≤ b) :
    segment ℝ (a, c) (b, c) ⊆ Icc a b ×ˢ {c} := by
  intro p hp
  rw [segment_eq_image] at hp
  rcases hp with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [mem_prod, mem_Icc, mem_singleton_iff, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul]
  exact ⟨⟨by nlinarith, by nlinarith⟩, by ring⟩

private lemma segment_vert_subset {a c d : ℝ} (hcd : c ≤ d) :
    segment ℝ (a, c) (a, d) ⊆ {a} ×ˢ Icc c d := by
  intro p hp
  rw [segment_eq_image] at hp
  rcases hp with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [mem_prod, mem_Icc, mem_singleton_iff, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul]
  exact ⟨by ring, ⟨by nlinarith, by nlinarith⟩⟩

private lemma colourLeft_le_colourRight_of_base_diff {g : ℝ → Colour}
    (hg : NullMeasurable g volume)
    {m l : ℝ} (hl : 0 ≤ l) (hsub : Icc (m - l) (m + l) ⊆ Icc (-9 : ℝ) 9)
    (hdist : distSet (Icc (-9 : ℝ) 9) g spernerBaseColouring ≤ ENNReal.ofReal (1 / 2))
    {X : Colour}
    (hdiff : 1 / 2 ≤ colourRight X (Icc (m - l) (m + l)) spernerBaseColouring -
      colourLeft X (Icc (m - l) (m + l)) spernerBaseColouring) :
    colourLeft X (Icc (m - l) (m + l)) g ≤ colourRight X (Icc (m - l) (m + l)) g := by
  have hpert := abs_colourRight_sub_colourLeft_sub_le (m := m) hl
    measurable_spernerBaseColouring.nullMeasurable hg X
  have hd_le : distSet (Icc (m - l) (m + l)) spernerBaseColouring g ≤ ENNReal.ofReal (1 / 2) := by
    rw [distSet_comm]
    exact (distSet_mono hsub g spernerBaseColouring).trans hdist
  have htr_le : (distSet (Icc (m - l) (m + l)) spernerBaseColouring g).toReal ≤ 1 / 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd_le
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  linarith [(abs_le.mp (hpert.trans htr_le)).2]

/-- Stability of abelian squares near `spernerBaseColouring` (`lem:Sperner-f`): every Lebesgue
measurable colouring $g : \mathbb{R} \to \{R, G, B\}$ with $d_{[-9, 9]}(g, f) \le 1/2$ has an
abelian square $U \subseteq [-9, 9]$. -/
theorem exists_isAbelianSquare_of_distSet_le_half {g : ℝ → Colour} (hg : NullMeasurable g volume)
    (hdist : distSet (Icc (-9 : ℝ) 9) g spernerBaseColouring ≤ ENNReal.ofReal (1 / 2)) :
    ∃ U : Set ℝ, U ⊆ Icc (-9 : ℝ) 9 ∧ IsAbelianSquare g U := by
  let L : Colour → ℝ × ℝ → ℝ := fun X p ↦ volume.real (g ⁻¹' {X} ∩ Icc (p.1 - p.2) p.1)
  let R : Colour → ℝ × ℝ → ℝ := fun X p ↦ volume.real (g ⁻¹' {X} ∩ Icc p.1 (p.1 + p.2))
  let C : Colour → Set (ℝ × ℝ) := fun X ↦ (univ ×ˢ Ici (0 : ℝ)) ∩ {p | L X p ≤ R X p}
  have hC_closed : ∀ X : Colour, IsClosed (C X) := fun X ↦
    (isClosed_univ.prod isClosed_Ici).inter (isClosed_le
      ((continuous_volumeReal_inter_Icc (g ⁻¹' {X})).comp
        ((continuous_fst.sub continuous_snd).prodMk continuous_fst))
      ((continuous_volumeReal_inter_Icc (g ⁻¹' {X})).comp
        (continuous_fst.prodMk (continuous_fst.add continuous_snd))))
  have hC_mem_iff : ∀ {X : Colour} {m l : ℝ}, 0 ≤ l →
      ((m, l) ∈ C X ↔ colourLeft X (Icc (m - l) (m + l)) g ≤
        colourRight X (Icc (m - l) (m + l)) g) := fun hl ↦ by
    simp only [C, L, R, mem_inter_iff, mem_prod, mem_univ, mem_Ici, true_and, mem_ofPred_eq,
      colourLeft_Icc_mid hl, colourRight_Icc_mid hl, and_iff_right hl]
  have hseg_left : ∀ {m l : ℝ}, m ∈ Icc (-1 : ℝ) 1 → l ∈ Icc (2 : ℝ) 8 →
      Icc (m - l) (m + l) ⊆ Icc (-9 : ℝ) 9 := fun hm hl x hx ↦
    ⟨by linarith [hm.1, hl.2, hx.1], by linarith [hm.2, hl.2, hx.2]⟩
  have hbase_mem : ∀ {X : Colour} {m l : ℝ}, m ∈ Icc (-1 : ℝ) 1 → l ∈ Icc (2 : ℝ) 8 →
      1 / 2 ≤ colourRight X (Icc (m - l) (m + l)) spernerBaseColouring -
        colourLeft X (Icc (m - l) (m + l)) spernerBaseColouring →
      (m, l) ∈ C X := fun hm hl hdiff ↦ (hC_mem_iff (by linarith [hl.1])).mpr
    (colourLeft_le_colourRight_of_base_diff hg (by linarith [hl.1])
      (hseg_left hm hl) hdist hdiff)
  have hmem_xR : ((-1 : ℝ), (2 : ℝ)) ∈ C .R := hbase_mem (by norm_num) (by norm_num) (by
    rw [colourLeft_Icc_mid (by norm_num), colourRight_Icc_mid (by norm_num),
      spernerBase_R_inter_Icc, spernerBase_R_inter_Icc]; norm_num)
  have hmem_xG : ((1 : ℝ), (2 : ℝ)) ∈ C .G := hbase_mem (by norm_num) (by norm_num) (by
    rw [colourLeft_Icc_mid (by norm_num), colourRight_Icc_mid (by norm_num),
      spernerBase_G_inter_Icc, spernerBase_G_inter_Icc]; norm_num)
  have hmem_xB : ((1 : ℝ), (8 : ℝ)) ∈ C .B := hbase_mem (by norm_num) (by norm_num) (by
    rw [colourLeft_Icc_mid (by norm_num), colourRight_Icc_mid (by norm_num),
      spernerBase_B_inter_Icc, spernerBase_B_inter_Icc]; norm_num)
  have hseg_RG : segment ℝ ((-1 : ℝ), (2 : ℝ)) (1, 2) ⊆ C .R ∪ C .G := by
    rintro ⟨m, l⟩ hp
    rcases segment_horiz_subset (by norm_num : (-1 : ℝ) ≤ 1) hp with ⟨hm, rfl⟩
    by_cases hm_half : m ≤ -1 / 2
    · refine Or.inl (hbase_mem hm (by norm_num) ?_)
      rw [colourLeft_Icc_mid (by norm_num), colourRight_Icc_mid (by norm_num),
        spernerBase_R_inter_Icc, spernerBase_R_inter_Icc]
      have hL : max (min 1 m - max (-1) (m - 2)) 0 ≤ m + 1 := max_le
        (by linarith [min_le_right (1 : ℝ) m, le_max_left (-1 : ℝ) (m - 2)]) (by linarith [hm.1])
      have hR : 1 - m ≤ max (min 1 (m + 2) - max (-1) m) 0 := le_trans (by
        linarith [le_min (le_refl (1 : ℝ)) (by linarith [hm.1] : 1 ≤ m + 2),
          max_le hm.1 (le_refl m)]) (le_max_left _ _)
      linarith
    · refine Or.inr (hbase_mem hm (by norm_num) ?_)
      rw [colourLeft_Icc_mid (by norm_num), colourRight_Icc_mid (by norm_num),
        spernerBase_G_inter_Icc, spernerBase_G_inter_Icc]
      have hL1 : max (min (-3) m - (m - 2)) 0 ≤ 0 :=
        max_le (by linarith [min_le_left (-3 : ℝ) m, hm.1]) le_rfl
      have hL2 : max (min 3 m - max 1 (m - 2)) 0 ≤ 0 :=
        max_le (by linarith [min_le_right (3 : ℝ) m, le_max_left (1 : ℝ) (m - 2), hm.2]) le_rfl
      have hR1 : 0 ≤ max (min (-3) (m + 2) - m) 0 := le_max_right _ _
      have hR2 : 1 / 2 ≤ max (min 3 (m + 2) - max 1 m) 0 := le_trans (by
        have : 3 / 2 ≤ min (3 : ℝ) (m + 2) :=
          le_min (by norm_num) (by linarith [not_le.mp hm_half])
        linarith [max_le (le_refl (1 : ℝ)) hm.2]) (le_max_left _ _)
      linarith
  have hseg_GB : segment ℝ ((1 : ℝ), (2 : ℝ)) (1, 8) ⊆ C .G ∪ C .B := by
    rintro ⟨m, l⟩ hp
    rcases segment_vert_subset (by norm_num : (2 : ℝ) ≤ 8) hp with ⟨rfl, hl⟩
    by_cases hl5 : l ≤ 5
    · refine Or.inl (hbase_mem (by norm_num) hl ?_)
      rw [colourLeft_Icc_mid (by linarith [hl.1]), colourRight_Icc_mid (by linarith [hl.1]),
        spernerBase_G_inter_Icc, spernerBase_G_inter_Icc]
      have hL1 : max (min (-3) 1 - (1 - l)) 0 ≤ 1 :=
        max_le (by linarith [min_le_left (-3 : ℝ) 1, hl5]) zero_le_one
      have hL2 : max (min 3 1 - max 1 (1 - l)) 0 ≤ 0 :=
        max_le (by linarith [min_le_right (3 : ℝ) 1, le_max_left (1 : ℝ) (1 - l)]) le_rfl
      have hR1 : 0 ≤ max (min (-3) (1 + l) - 1) 0 := le_max_right _ _
      have hR2 : 2 ≤ max (min 3 (1 + l) - max 1 1) 0 := le_trans (by
        linarith [le_min (le_refl (3 : ℝ)) (by linarith [hl.1] : (3 : ℝ) ≤ 1 + l),
          max_le (le_refl (1 : ℝ)) (le_refl (1 : ℝ))]) (le_max_left _ _)
      linarith
    · refine Or.inr (hbase_mem (by norm_num) hl ?_)
      rw [colourLeft_Icc_mid (by linarith [hl.1]), colourRight_Icc_mid (by linarith [hl.1]),
        spernerBase_B_inter_Icc, spernerBase_B_inter_Icc]
      have hL1 : max (min (-1) 1 - max (-3) (1 - l)) 0 ≤ 2 := max_le
        (by linarith [min_le_left (-1 : ℝ) 1, le_max_left (-3 : ℝ) (1 - l)]) (by norm_num)
      have hL2 : max (1 - max 3 (1 - l)) 0 ≤ 0 :=
        max_le (by linarith [le_max_left (3 : ℝ) (1 - l)]) le_rfl
      have hR1 : 0 ≤ max (min (-1) (1 + l) - max (-3) 1) 0 := le_max_right _ _
      have hR2 : 3 ≤ max (1 + l - max 3 1) 0 := le_trans (by
        linarith [max_le (le_refl (3 : ℝ)) (by norm_num : (1 : ℝ) ≤ 3),
          not_le.mp hl5]) (le_max_left _ _)
      linarith
  have hseg_RB1 : segment ℝ ((1 : ℝ), (8 : ℝ)) (-1, 8) ⊆ C .R ∪ C .B := by
    rintro ⟨m, l⟩ hp
    rw [segment_symm] at hp
    rcases segment_horiz_subset (by norm_num : (-1 : ℝ) ≤ 1) hp with ⟨hm, rfl⟩
    refine Or.inr (hbase_mem hm (by norm_num) ?_)
    rw [colourLeft_Icc_mid (by norm_num), colourRight_Icc_mid (by norm_num),
      spernerBase_B_inter_Icc, spernerBase_B_inter_Icc]
    have hL1 : max (min (-1) m - max (-3) (m - 8)) 0 ≤ 2 := max_le
      (by linarith [min_le_left (-1 : ℝ) m, le_max_left (-3 : ℝ) (m - 8)]) (by norm_num)
    have hL2 : max (m - max 3 (m - 8)) 0 ≤ 0 :=
      max_le (by linarith [le_max_left (3 : ℝ) (m - 8), hm.2]) le_rfl
    have hR1 : 0 ≤ max (min (-1) (m + 8) - max (-3) m) 0 := le_max_right _ _
    have hR2 : 4 ≤ max (m + 8 - max 3 m) 0 := le_trans (by
      linarith [max_le (le_refl (3 : ℝ)) (by linarith [hm.2] : m ≤ 3), hm.1]) (le_max_left _ _)
    linarith
  have hseg_RB2 : segment ℝ ((-1 : ℝ), (8 : ℝ)) (-1, 2) ⊆ C .R ∪ C .B := by
    rintro ⟨m, l⟩ hp
    rw [segment_symm] at hp
    rcases segment_vert_subset (by norm_num : (2 : ℝ) ≤ 8) hp with ⟨rfl, hl⟩
    refine Or.inl (hbase_mem (by norm_num) hl ?_)
    rw [colourLeft_Icc_mid (by linarith [hl.1]), colourRight_Icc_mid (by linarith [hl.1]),
      spernerBase_R_inter_Icc, spernerBase_R_inter_Icc]
    have hL : max (min 1 (-1) - max (-1) (-1 - l)) 0 ≤ 0 := max_le
      (by linarith [min_le_right (1 : ℝ) (-1), le_max_left (-1 : ℝ) (-1 - l)]) le_rfl
    have hR : 2 ≤ max (min 1 (-1 + l) - max (-1) (-1)) 0 := le_trans (by
      linarith [le_min (le_refl (1 : ℝ)) (by linarith [hl.1] : (1 : ℝ) ≤ -1 + l),
        max_le (le_refl (-1 : ℝ)) (le_refl (-1 : ℝ))]) (le_max_left _ _)
    linarith
  have hrect_cov : Icc (-1 : ℝ) 1 ×ˢ Icc (2 : ℝ) 8 ⊆ C .R ∪ C .G ∪ C .B := by
    rintro ⟨m, l⟩ ⟨hm, hl⟩
    have hl0 : 0 ≤ l := by linarith [hl.1]
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    have hgt : ∀ X : Colour,
        colourRight X (Icc (m - l) (m + l)) g < colourLeft X (Icc (m - l) (m + l)) g := fun X ↦
      lt_of_not_ge fun hle ↦ (by cases X <;> [exact hnot.1.1; exact hnot.1.2; exact hnot.2] :
        (m, l) ∉ C X) ((hC_mem_iff hl0).mpr hle)
    have hsumL := sum_colourLeft_Icc_mid (m := m) hl0 hg
    have hsumR := sum_colourRight_Icc_mid (m := m) hl0 hg
    have hlt_sum : ∑ X : Colour, colourRight X (Icc (m - l) (m + l)) g <
        ∑ X : Colour, colourLeft X (Icc (m - l) (m + l)) g :=
      Finset.sum_lt_sum (fun X _ ↦ (hgt X).le) ⟨Colour.R, Finset.mem_univ Colour.R, hgt Colour.R⟩
    linarith
  obtain ⟨⟨m₀, l₀⟩, ⟨⟨⟨hmR, hmG⟩, hmB⟩, ⟨hm0, hl0⟩⟩⟩ :=
    kkm_rectangle (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num : (2 : ℝ) ≤ 8)
      (hC_closed .R) (hC_closed .G) (hC_closed .B)
      hmem_xR hmem_xG hmem_xB hseg_RG hseg_GB hseg_RB1 hseg_RB2 hrect_cov
  have hl0_pos : 0 < l₀ := by linarith [hl0.1]
  have hle_all : ∀ X : Colour,
      colourLeft X (Icc (m₀ - l₀) (m₀ + l₀)) g ≤
        colourRight X (Icc (m₀ - l₀) (m₀ + l₀)) g := fun X ↦ by
    cases X
    · exact (hC_mem_iff hl0_pos.le).mp hmR
    · exact (hC_mem_iff hl0_pos.le).mp hmG
    · exact (hC_mem_iff hl0_pos.le).mp hmB
  have hsum_eq : ∑ X : Colour, colourLeft X (Icc (m₀ - l₀) (m₀ + l₀)) g =
      ∑ X : Colour, colourRight X (Icc (m₀ - l₀) (m₀ + l₀)) g := by
    rw [sum_colourLeft_Icc_mid hl0_pos.le hg, sum_colourRight_Icc_mid hl0_pos.le hg]
  exact ⟨Icc (m₀ - l₀) (m₀ + l₀), hseg_left hm0 hl0, (isAbelianSquare_Icc_mid_iff hl0_pos g).mpr
    fun X ↦ (Finset.sum_eq_sum_iff_of_le (fun Y _ ↦ hle_all Y)).mp hsum_eq X (Finset.mem_univ X)⟩

/-! ### Rescaling, dense open subset, and meagreness (`thm:not-first-cat`, `cor:3-avoiding-meagre`)
-/

/-- Modified colouring $g(h, \varepsilon)$ obtained from $h$ by replacing $h$ on
$[-\varepsilon, \varepsilon]$ with the rescaled base colouring $x \mapsto f(9x/\varepsilon)$. -/
noncomputable def scaledSpernerFun (h : ℝ → Colour) (ε : ℝ) (x : ℝ) : Colour :=
  if x ∈ Icc (-ε) ε then spernerBaseColouring (x * (9 / ε)) else h x

theorem scaledSpernerFun_def (h : ℝ → Colour) (ε : ℝ) (x : ℝ) :
    scaledSpernerFun h ε x =
      if x ∈ Icc (-ε) ε then spernerBaseColouring (x * (9 / ε)) else h x := by
  rfl

/-- `scaledSpernerFun h ε` is Borel measurable whenever `h` is measurable. -/
theorem measurable_scaledSpernerFun {h : ℝ → Colour} (hh : Measurable h) (ε : ℝ) :
    Measurable (scaledSpernerFun h ε) := by
  rw [show scaledSpernerFun h ε = fun x ↦
      if x ∈ Icc (-ε) ε then spernerBaseColouring (x * (9 / ε)) else h x from
    funext (scaledSpernerFun_def h ε)]
  exact Measurable.ite measurableSet_Icc
    (measurable_spernerBaseColouring.comp (measurable_id.mul_const _)) hh

/-- `scaledSpernerFun h ε` is Lebesgue measurable whenever `h` is Lebesgue measurable. -/
theorem nullMeasurable_scaledSpernerFun {h : ℝ → Colour} (hh : NullMeasurable h volume) (ε : ℝ) :
    NullMeasurable (scaledSpernerFun h ε) volume := by
  rw [show scaledSpernerFun h ε = fun x ↦
      if x ∈ Icc (-ε) ε then spernerBaseColouring (x * (9 / ε)) else h x from
    funext (scaledSpernerFun_def h ε)]
  exact nullMeasurable_ite measurableSet_Icc
    (measurable_spernerBaseColouring.comp (measurable_id.mul_const _)).nullMeasurable hh

/-- Class in $\mathcal{M}$ represented by `scaledSpernerFun h ε`. -/
noncomputable def scaledSperner (h : ColouringSpace) (ε : ℝ) : ColouringSpace :=
  ColouringSpace.mk (scaledSpernerFun h ε)
    (nullMeasurable_scaledSpernerFun h.nullMeasurable_coe ε)

theorem scaledSperner_def (h : ColouringSpace) (ε : ℝ) :
    scaledSperner h ε =
      ColouringSpace.mk (scaledSpernerFun h ε)
        (nullMeasurable_scaledSpernerFun h.nullMeasurable_coe ε) := by
  rfl

private lemma preimage_mul_inter_Icc {g' : ℝ → Colour} {ε a b : ℝ} (hε : 0 < ε) (X : Colour) :
    g' ⁻¹' {X} ∩ Icc (a * (ε / 9)) (b * (ε / 9)) =
      (· * (9 / ε)) ⁻¹' ((fun y ↦ g' (y * (ε / 9))) ⁻¹' {X} ∩ Icc a b) := by
  ext x
  have hx_eq : x * (9 / ε) * (ε / 9) = x := by field_simp
  have ha_eq : a * (ε / 9) * (9 / ε) = a := by field_simp
  have hb_eq : b * (ε / 9) * (9 / ε) = b := by field_simp
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Icc, hx_eq]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact ⟨fun h ↦ ha_eq ▸ mul_le_mul_of_nonneg_right h (by positivity),
      fun h ↦ hx_eq ▸ mul_le_mul_of_nonneg_right h (by positivity)⟩
  · exact ⟨fun h ↦ hb_eq ▸ mul_le_mul_of_nonneg_right h (by positivity),
      fun h ↦ hx_eq ▸ mul_le_mul_of_nonneg_right h (by positivity)⟩

/-- Rescaled version of Lemma `lem:Sperner-f`: every Lebesgue measurable colouring $g'$ within
$d_{[-\varepsilon, \varepsilon]}(g', g(h, \varepsilon)) \le \varepsilon / 18$ contains an abelian
square $U \subseteq [-\varepsilon, \varepsilon]$. -/
theorem exists_isAbelianSquare_subset_Icc_of_distSet_le {h g' : ℝ → Colour}
    (hg' : NullMeasurable g' volume) {ε : ℝ} (hε : 0 < ε)
    (hdist : distSet (Icc (-ε) ε) g' (scaledSpernerFun h ε) ≤ ENNReal.ofReal (ε / 18)) :
    ∃ U : Set ℝ, U ⊆ Icc (-ε) ε ∧ IsAbelianSquare g' U := by
  let g'' : ℝ → Colour := fun y ↦ g' (y * (ε / 9))
  have hqmp : QuasiMeasurePreserving (fun y : ℝ ↦ y * (ε / 9)) volume volume := by
    refine ⟨(measurable_mul_const _).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
    rw [Measure.map_apply (measurable_mul_const _) hs,
      Real.volume_preimage_mul_right (by positivity), h0, mul_zero]
  have hg'' : NullMeasurable g'' volume := hg'.comp_quasiMeasurePreserving hqmp
  have hpre : {y ∈ Icc (-9 : ℝ) 9 | g'' y ≠ spernerBaseColouring y} =
      (· * (ε / 9)) ⁻¹' {x ∈ Icc (-ε) ε | g' x ≠ scaledSpernerFun h ε x} := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, mem_Icc, g'', scaledSpernerFun]
    have hmul9 : y * (ε / 9) * (9 / ε) = y := by field_simp
    have h9n : -ε * (9 / ε) = -9 := by field_simp
    have h9p : ε * (9 / ε) = 9 := by field_simp
    constructor
    · rintro ⟨⟨hy1, hy2⟩, hne⟩
      have hε1 : -ε ≤ y * (ε / 9) := by nlinarith
      have hε2 : y * (ε / 9) ≤ ε := by nlinarith
      exact ⟨⟨hε1, hε2⟩, by simpa [hε1, hε2, hmul9] using hne⟩
    · rintro ⟨⟨hx1, hx2⟩, hne⟩
      have hy1 : (-9 : ℝ) ≤ y := by
        linarith [mul_le_mul_of_nonneg_right hx1 (by positivity : 0 ≤ 9 / ε)]
      have hy2 : y ≤ 9 := by
        linarith [mul_le_mul_of_nonneg_right hx2 (by positivity : 0 ≤ 9 / ε)]
      exact ⟨⟨hy1, hy2⟩, by simpa [hx1, hx2, hmul9] using hne⟩
  have hdist'' : distSet (Icc (-9 : ℝ) 9) g'' spernerBaseColouring ≤ ENNReal.ofReal (1 / 2) := by
    rw [distSet_def, hpre, Real.volume_preimage_mul_right (by positivity), ← distSet_def,
      inv_div, abs_of_pos (by positivity)]
    calc ENNReal.ofReal (9 / ε) * distSet (Icc (-ε) ε) g' (scaledSpernerFun h ε)
        ≤ ENNReal.ofReal (9 / ε) * ENNReal.ofReal (ε / 18) := mul_le_mul_right hdist _
      _ = ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp; norm_num
  obtain ⟨U, hU_sub, hU_sq⟩ := exists_isAbelianSquare_of_distSet_le_half hg'' hdist''
  rw [isAbelianSquare_def] at hU_sq
  obtain ⟨m, l, hl, rfl, hvol⟩ := hU_sq
  let m' := m * (ε / 9)
  let l' := l * (ε / 9)
  refine ⟨Icc (m' - l') (m' + l'), fun x hx ↦ ?_, ?_⟩
  · have hx_eq : x * (9 / ε) * (ε / 9) = x := by field_simp
    have h1 : (m' - l') * (9 / ε) = m - l := by dsimp [m', l']; field_simp
    have h2 : (m' + l') * (9 / ε) = m + l := by dsimp [m', l']; field_simp
    have hx1 : m - l ≤ x * (9 / ε) := by
      have hmul := mul_le_mul_of_nonneg_right hx.1 (by positivity : 0 ≤ 9 / ε)
      rwa [h1] at hmul
    have hx2 : x * (9 / ε) ≤ m + l := by
      have hmul := mul_le_mul_of_nonneg_right hx.2 (by positivity : 0 ≤ 9 / ε)
      rwa [h2] at hmul
    have hU9 := hU_sub ⟨hx1, hx2⟩
    have hlo : -9 * (ε / 9) ≤ x * (9 / ε) * (ε / 9) :=
      mul_le_mul_of_nonneg_right hU9.1 (by positivity : 0 ≤ ε / 9)
    have hhi : x * (9 / ε) * (ε / 9) ≤ 9 * (ε / 9) :=
      mul_le_mul_of_nonneg_right hU9.2 (by positivity : 0 ≤ ε / 9)
    rw [hx_eq] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  · rw [isAbelianSquare_def]
    refine ⟨m', l', mul_pos hl (by positivity), rfl, fun X ↦ ?_⟩
    rw [show m' - l' = (m - l) * (ε / 9) by dsimp [m', l']; ring,
      show m' = m * (ε / 9) from rfl,
      show m' + l' = (m + l) * (ε / 9) by dsimp [m', l']; ring,
      preimage_mul_inter_Icc hε X, preimage_mul_inter_Icc hε X,
      Real.volume_preimage_mul_right (by positivity),
      Real.volume_preimage_mul_right (by positivity), hvol X]

/-- Every ball $B(g(h, \varepsilon), \varepsilon / 72)$ ($0 < \varepsilon \le 1$) is contained in
the set of colourings in $\mathcal{M}$ having an abelian square. -/
theorem ball_scaledSperner_subset_hasAbelianSquare (h : ColouringSpace) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    Metric.ball (scaledSperner h ε) (ε / 72) ⊆ {g : ColouringSpace | g.HasAbelianSquare} := by
  intro g' hg'
  rw [Metric.mem_ball] at hg'
  have hI_sub : Icc (-ε) ε ⊆ Icc (-1 : ℝ) 1 := fun _ hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h4 := ColouringSpace.distSet_le_four_mul_dist hI_sub g' (scaledSperner h ε)
  have hae : (scaledSperner h ε : ℝ → Colour) =ᵐ[volume] scaledSpernerFun h ε := by
    rw [scaledSperner_def]
    exact ColouringSpace.coeFn_mk _ _
  have hreal_lt : (distSet (Icc (-ε) ε) (g' : ℝ → Colour) (scaledSpernerFun h ε)).toReal ≤
      ε / 18 := by
    rw [← distSet_congr_ae (Icc (-ε) ε) EventuallyEq.rfl hae]
    linarith
  have hfin : distSet (Icc (-ε) ε) (g' : ℝ → Colour) (scaledSpernerFun h ε) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (distSet_le_volume _ _ _)
  have hdist_le :
      distSet (Icc (-ε) ε) (g' : ℝ → Colour) (scaledSpernerFun h ε) ≤ ENNReal.ofReal (ε / 18) := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hreal_lt
  obtain ⟨U, -, hU⟩ :=
    exists_isAbelianSquare_subset_Icc_of_distSet_le g'.nullMeasurable_coe hε_pos hdist_le
  rw [mem_ofPred_eq, ColouringSpace.hasAbelianSquare_def]
  exact ⟨U, hU⟩

/-- Dense open subset $\widetilde{S} := \bigcup_{h \in \mathcal{M}} \bigcup_{0 < \varepsilon \le 1}
B(g(h, \varepsilon), \varepsilon / 72)$ of colourings containing an abelian square. -/
noncomputable def denseOpenAbelianSquareSet : Set ColouringSpace :=
  ⋃ (h : ColouringSpace) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1),
    Metric.ball (scaledSperner h ε) (ε / 72)

theorem denseOpenAbelianSquareSet_def :
    denseOpenAbelianSquareSet =
      ⋃ (h : ColouringSpace) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1),
        Metric.ball (scaledSperner h ε) (ε / 72) := by
  rfl

theorem denseOpenAbelianSquareSet_subset_hasAbelianSquare :
    denseOpenAbelianSquareSet ⊆ {g : ColouringSpace | g.HasAbelianSquare} := by
  intro g hg
  simp only [denseOpenAbelianSquareSet, mem_iUnion] at hg
  rcases hg with ⟨h, ε, hε_pos, hε_le, hg⟩
  exact ball_scaledSperner_subset_hasAbelianSquare h hε_pos hε_le hg

theorem isOpen_denseOpenAbelianSquareSet : IsOpen denseOpenAbelianSquareSet :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
    isOpen_iUnion fun _ ↦ Metric.isOpen_ball

/-- Distance bound $d_{\mathcal{M}}(h, g(h, \varepsilon)) \le 2\varepsilon$ for $\varepsilon \ge 0$.
-/
theorem dist_scaledSperner_le (h : ColouringSpace) {ε : ℝ} (hε : 0 ≤ ε) :
    dist h (scaledSperner h ε) ≤ 2 * ε := by
  have hae : (scaledSperner h ε : ℝ → Colour) =ᵐ[volume] scaledSpernerFun h ε := by
    rw [scaledSperner_def]
    exact ColouringSpace.coeFn_mk _ _
  have hcongr : distReal (h : ℝ → Colour) (scaledSperner h ε : ℝ → Colour) =
      distReal (h : ℝ → Colour) (scaledSpernerFun h ε) := by
    simp only [distReal_def]
    refine measure_congr ?_
    filter_upwards [hae] with x hx
    simp [hx]
  have hof : ENNReal.ofReal (dist h (scaledSperner h ε)) ≤ ENNReal.ofReal (2 * ε) := by
    calc ENNReal.ofReal (dist h (scaledSperner h ε))
        ≤ distReal (h : ℝ → Colour) (scaledSperner h ε : ℝ → Colour) :=
          ColouringSpace.ofReal_dist_le_distReal h (scaledSperner h ε)
      _ = distReal (h : ℝ → Colour) (scaledSpernerFun h ε) := hcongr
      _ ≤ volume (Icc (-ε) ε) := by
          rw [distReal_def]
          refine measure_mono fun x hx ↦ ?_
          simp only [mem_ofPred_eq, scaledSpernerFun] at hx
          by_contra hxIcc
          simp [hxIcc] at hx
      _ = ENNReal.ofReal (2 * ε) := by rw [Real.volume_Icc]; congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hof

theorem dense_denseOpenAbelianSquareSet : Dense denseOpenAbelianSquareSet := by
  rw [Metric.dense_iff]
  intro h r hr
  let ε : ℝ := min 1 (r / 3)
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  refine ⟨scaledSperner h ε, ?_, ?_⟩
  · have hdist : dist h (scaledSperner h ε) ≤ 2 * ε := dist_scaledSperner_le h hε_pos.le
    rw [Metric.mem_ball, dist_comm]
    exact hdist.trans_lt (by linarith [min_le_right 1 (r / 3)])
  · simp only [denseOpenAbelianSquareSet, mem_iUnion]
    exact ⟨h, ε, hε_pos, min_le_left _ _, Metric.mem_ball_self (by positivity)⟩

/-- Theorem `thm:not-first-cat`: the set $\{g \in \mathcal{M} : g \text{ has an abelian square}\}$
contains a dense open subset of $\mathcal{M}$. -/
theorem exists_dense_isOpen_subset_hasAbelianSquare :
    ∃ U : Set ColouringSpace,
      IsOpen U ∧ Dense U ∧ U ⊆ {g : ColouringSpace | g.HasAbelianSquare} :=
  ⟨denseOpenAbelianSquareSet, isOpen_denseOpenAbelianSquareSet, dense_denseOpenAbelianSquareSet,
    denseOpenAbelianSquareSet_subset_hasAbelianSquare⟩

/-- Corollary `cor:3-avoiding-meagre`: the set of three-colourings avoiding abelian squares is
nowhere dense (and in particular meagre) in $\mathcal{M}$. -/
theorem isNowhereDense_avoidsAbelianSquares :
    IsNowhereDense {g : ColouringSpace | g.AvoidsAbelianSquares} := by
  have hnd : IsNowhereDense denseOpenAbelianSquareSetᶜ :=
    (isClosed_compl_and_isNowhereDense_compl.mpr
      ⟨isOpen_denseOpenAbelianSquareSet, dense_denseOpenAbelianSquareSet⟩).2
  have hsub : {g : ColouringSpace | g.AvoidsAbelianSquares} ⊆ denseOpenAbelianSquareSetᶜ := by
    intro g hg
    rw [mem_ofPred_eq, ColouringSpace.avoidsAbelianSquares_iff_not_hasAbelianSquare] at hg
    exact fun hmem ↦ hg (denseOpenAbelianSquareSet_subset_hasAbelianSquare hmem)
  exact hnd.mono hsub

/-- Corollary `cor:3-avoiding-meagre`: the set of three-colourings avoiding abelian squares is
meagre in $\mathcal{M}$. -/
theorem isMeagre_avoidsAbelianSquares :
    IsMeagre {g : ColouringSpace | g.AvoidsAbelianSquares} :=
  isNowhereDense_avoidsAbelianSquares.isMeagre

/-! ### Baire category theorem and non-meagreness (`thm:Baire`, `cor:not-meagre`) -/

/-- Baire category theorem (`thm:Baire`): if a countable union $\bigcup_{n} E_n$ in a complete
metric space $X$ contains an open ball $B(x_0, r_0)$ ($r_0 > 0$), then some $E_n$ is dense in a
sub-ball $B(x, r) \subseteq B(x_0, r_0)$ and in particular is not nowhere dense. -/
theorem baire_category_ball_iUnion {X : Type*} [MetricSpace X] [CompleteSpace X]
    (E : ℕ → Set X) {x₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcov : Metric.ball x₀ r₀ ⊆ ⋃ n : ℕ, E n) :
    ∃ n : ℕ, ∃ x : X, ∃ r : ℝ,
      0 < r ∧ Metric.ball x r ⊆ Metric.ball x₀ r₀ ∧
      Metric.ball x r ⊆ closure (E n) ∧ ¬ IsNowhereDense (E n) := by
  let B := Metric.ball x₀ r₀
  have hB_not_meagre : ¬ IsMeagre B :=
    not_isMeagre_of_isOpen Metric.isOpen_ball ⟨x₀, Metric.mem_ball_self hr₀⟩
  have hB_sub : B ⊆ ⋃ n : ℕ, E n ∩ B := fun y hy ↦ by
    rcases mem_iUnion.mp (hcov hy) with ⟨n, hn⟩
    exact mem_iUnion.mpr ⟨n, hn, hy⟩
  have hnot_all_nd : ¬ ∀ n : ℕ, IsNowhereDense (E n ∩ B) := fun hnd ↦
    hB_not_meagre ((isMeagre_iUnion fun n ↦ (hnd n).isMeagre).mono hB_sub)
  push Not at hnot_all_nd
  obtain ⟨n, hn⟩ := hnot_all_nd
  obtain ⟨y, hy⟩ : (interior (closure (E n ∩ B))).Nonempty := nonempty_iff_ne_empty.mpr hn
  have hy_clB : y ∈ closure B := closure_mono inter_subset_right (interior_subset hy)
  obtain ⟨z, hz_int, hz_B⟩ := (mem_closure_iff_nhds.mp hy_clB)
    (interior (closure (E n ∩ B))) (isOpen_interior.mem_nhds hy)
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_interior.inter Metric.isOpen_ball) z ⟨hz_int, hz_B⟩
  have hball_cl : Metric.ball z r ⊆ closure (E n) :=
    hr_sub.trans (inter_subset_left.trans (interior_subset.trans (closure_mono inter_subset_left)))
  refine ⟨n, z, r, hr_pos, hr_sub.trans inter_subset_right, hball_cl, fun hnd_En ↦ ?_⟩
  have hsub_int : Metric.ball z r ⊆ interior (closure (E n)) :=
    interior_maximal hball_cl Metric.isOpen_ball
  rw [IsNowhereDense] at hnd_En
  rw [hnd_En, subset_empty_iff] at hsub_int
  exact Set.Nonempty.ne_empty ⟨z, Metric.mem_ball_self hr_pos⟩ hsub_int

/-- Contrapositive form of `thm:Baire`: a countable union of nowhere dense sets in a complete
metric space cannot contain an open ball. -/
theorem not_ball_subset_iUnion_isNowhereDense {X : Type*} [MetricSpace X] [CompleteSpace X]
    (E : ℕ → Set X) (hnd : ∀ n : ℕ, IsNowhereDense (E n)) {x₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ¬ (Metric.ball x₀ r₀ ⊆ ⋃ n : ℕ, E n) := fun hcov ↦ by
  obtain ⟨n, _, _, _, _, _, hn⟩ := baire_category_ball_iUnion E hr₀ hcov
  exact hn (hnd n)

/-- Corollary `cor:not-meagre`: the set of three-colourings in $\mathcal{M}$ having an abelian
square is not meagre in $\mathcal{M}$. -/
theorem not_isMeagre_hasAbelianSquare :
    ¬ IsMeagre {g : ColouringSpace | g.HasAbelianSquare} := by
  intro hmeagre
  obtain ⟨U, hU_open, hU_dense, hU_sub⟩ := exists_dense_isOpen_subset_hasAbelianSquare
  obtain ⟨x₀, hx₀⟩ := hU_dense.nonempty
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
  rw [isMeagre_iff_countable_union_isNowhereDense] at hmeagre
  rcases hmeagre with ⟨T, hT_nd, hT_count, hsub_T⟩
  rcases T.eq_empty_or_nonempty with rfl | hT_ne
  · simp only [sUnion_empty, subset_empty_iff] at hsub_T
    have hx0_mem : x₀ ∈ {g : ColouringSpace | g.HasAbelianSquare} := hU_sub hx₀
    rw [hsub_T] at hx0_mem
    exact hx0_mem
  · obtain ⟨E, hE_range⟩ := hT_count.exists_eq_range hT_ne
    have hE_nd : ∀ n : ℕ, IsNowhereDense (E n) := fun n ↦
      hT_nd (E n) (hE_range ▸ mem_range_self n)
    have hcov : Metric.ball x₀ r₀ ⊆ ⋃ n : ℕ, E n := by
      refine hr₀_sub.trans (hU_sub.trans (hsub_T.trans ?_))
      rw [hE_range, sUnion_range]
    exact not_ball_subset_iUnion_isNowhereDense E hE_nd hr₀ hcov

end Papers.arxiv_2610_28376
