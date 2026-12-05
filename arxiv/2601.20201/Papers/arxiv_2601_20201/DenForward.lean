module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaimei Huang, Yongzhou Wen, Sherry H. F.
   Yan, "Further refinements of Euler-Mahonian statistics for multipermutations",
   arXiv:2601.20201 (v1), https://arxiv.org/abs/2601.20201. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20201.Preliminaries

/-!
# The $g\mathrm{den}_h$-Labeling and Forward Insertion Map $\phi_{n, g, h}$

Forward insertion machinery in Lean with standard axioms for the $(g, \ell)$-refined Denert
bijection on multipermutations (`mem_gExcpSet_le_sub_gamma`, `gDenLabel`, `gDenLabelTuple`,
`gDenSpaceOfLabel`, `shiftInsertRight`, `shiftRemoveLeft`, `denPhi`, `denPhi_mem_multiPerms`).

## Main declarations

- `Papers.arxiv_2601_20201.gDenLabel`, `Papers.arxiv_2601_20201.gDenLabelTuple`,
  `Papers.arxiv_2601_20201.gDenSpaceOfLabel`: $g\mathrm{den}_h$-labeling and inverse lookup.
- `Papers.arxiv_2601_20201.shiftInsertRight`, `Papers.arxiv_2601_20201.shiftRemoveLeft`,
  `Papers.arxiv_2601_20201.denPhi`, `Papers.arxiv_2601_20201.denPhi_mem_multiPerms`: cyclic
  shift primitives and forward insertion map $\phi_{n, g, h}$.

## Source correspondence

Source: `den1.31.tex` (`arXiv:2601.20201v1`), Subsection 2.1 (lines
698–1074): Definition 2.4 (`gDenLabel`, `gDenLabelTuple`, `gDenSpaceOfLabel`), forward map
$\phi_{n, g, h}$ and Figures 1–2 (`denPhi`, `example_denPhi_case2_c7`, `example_denPhi_case3_c11`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_20201

private lemma getElem_congr_idx {α : Type*} (L : List α) {i j : ℕ} (hij : i = j)
    (hi : i < L.length) : L[i]'hi = L[j]'(hij ▸ hi) := by subst hij; rfl

/-! ### 1. Excedance Bound and the `g\mathrm{den}_h`-Labeling -/

section DenLabeling

/-- Every $i \in g\mathrm{Excp}_h(w)$ of $w \in \mathfrak{S}_{M' \cup \{n^b\}}$ with $1 \le g$
satisfies $1 \le i \le m' - \gamma_g$. -/
theorem mem_gExcpSet_le_sub_gamma {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h : ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) {i : ℕ} (hi : i ∈ gExcpSet g h w) :
    1 ≤ i ∧ i ≤ multSum k' - gammaSum (Fin.snoc k' 0) g := by
  obtain ⟨hi1, hi2, hgap, _⟩ := mem_gExcpSet_iff.mp hi
  have hlex := lexNormalForm_of_mem_multiPerms hw
  have hwi_le := (mem_of_mem_multiPerms hw (List.getElem_mem (by omega : i - 1 < w.length))).2
  have hj_len : i - 1 < (sortedWord (Fin.snoc k' b)).length := by
    rw [length_sortedWord]; have := length_of_mem_multiPerms hw; omega
  have hx_le : (sortedWord (Fin.snoc k' b))[i - 1]'hj_len ≤ n₀ := by
    have : (sortedWord (Fin.snoc k' b))[i - 1]'hj_len =
        w.lexNormalForm[i - 1]'(by simp; omega) := by simp [hlex]
    omega
  have hj_lt := (getElem_sortedWord_snoc_le_init_iff k' b (i - 1) hj_len).mp hx_le
  have hnot_gt : ¬ (n₀ + 1 <
      (sortedWord (Fin.snoc k' b))[i - 1]'(by rw [length_sortedWord, multSum_snoc]; omega) + g) :=
    by
    have : (sortedWord (Fin.snoc k' b))[i - 1]'(by rw [length_sortedWord, multSum_snoc]; omega) =
        w.lexNormalForm[i - 1]'(by simp; omega) := by simp [hlex]
    omega
  have := mt (getElem_sortedWord_snoc_gt_sub_iff k' 0 b hj_lt).mpr hnot_gt
  exact ⟨hi1, by omega⟩

/-- Subset form $g\mathrm{Excp}_h(w) \subseteq [1, m' - \gamma_g]$ for $1 \le g$. -/
theorem gExcpSet_subset_Icc_sub_gamma {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g : ℕ} (h : ℕ) (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) :
    gExcpSet g h w ⊆ Finset.Icc 1 (multSum k' - gammaSum (Fin.snoc k' 0) g) := fun _ hi ↦
  Finset.mem_Icc.mpr (mem_gExcpSet_le_sub_gamma hg hw hi)

/-- The $g\mathrm{den}_h$-label assigned to the $1$-indexed unstarred space $y \in [1, m' + 1]$ of
$w$ (`0` outside $[1, m' + 1]$). -/
def gDenLabel {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) (y : ℕ) : ℕ :=
  let m' := multSum k'; let γ := gammaSum (Fin.snoc k' 0) g
  if m' - γ < y then m' + 1 - y
  else if y ∈ gExcpSet g h w then γ + 1 + ((gExcpSet g h w).filter (y < ·)).card
  else if 1 ≤ y then γ + (gExcpSet g h w).card + 1 + (Finset.Ico 1 y \ gExcpSet g h w).card
  else 0

/-- Explicit unfolding of `gDenLabel`. -/
theorem gDenLabel_def {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) (y : ℕ) :
    gDenLabel k' g h w y =
      let m' := multSum k'; let γ := gammaSum (Fin.snoc k' 0) g
      if m' - γ < y then m' + 1 - y
      else if y ∈ gExcpSet g h w then γ + 1 + ((gExcpSet g h w).filter (y < ·)).card
      else if 1 ≤ y then γ + (gExcpSet g h w).card + 1 + (Finset.Ico 1 y \ gExcpSet g h w).card
      else 0 := rfl

/-- Right-tail evaluation of `gDenLabel`: for $m' - \gamma_g < y$, the label is $m' + 1 - y$. -/
theorem gDenLabel_of_gt_sub_gamma {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) {y : ℕ}
    (hy : multSum k' - gammaSum (Fin.snoc k' 0) g < y) :
    gDenLabel k' g h w y = multSum k' + 1 - y := by simp [gDenLabel_def, hy]

/-- Evaluation of `gDenLabel` at the $(m' + 1)$-st unstarred space is `0`. -/
@[simp, grind =]
theorem gDenLabel_last {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) :
    gDenLabel k' g h w (multSum k' + 1) = 0 := by
  rw [gDenLabel_of_gt_sub_gamma k' g h w (by omega)]; omega

/-- Excedance-space evaluation of `gDenLabel` for $y \le m' - \gamma_g$ in $g\mathrm{Excp}_h(w)$. -/
theorem gDenLabel_of_mem_gExcpSet {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) {y : ℕ}
    (hy_le : y ≤ multSum k' - gammaSum (Fin.snoc k' 0) g) (hy_mem : y ∈ gExcpSet g h w) :
    gDenLabel k' g h w y =
      gammaSum (Fin.snoc k' 0) g + 1 + ((gExcpSet g h w).filter (y < ·)).card := by
  simp [gDenLabel_def, show ¬ (multSum k' - gammaSum (Fin.snoc k' 0) g < y) by omega, hy_mem]

/-- Non-excedance formula $y + |\{i \in g\mathrm{Excp}_h(w) \mid y < i\}| + \gamma_g$ for
`gDenLabel` when $1 \le y \le m' - \gamma_g$ and $y \notin g\mathrm{Excp}_h(w)$. -/
theorem gDenLabel_nonExcp_eq {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ)
    (hsub : gExcpSet g h w ⊆ Finset.Icc 1 (multSum k' - gammaSum (Fin.snoc k' 0) g))
    {y : ℕ} (hy1 : 1 ≤ y) (hy2 : y ≤ multSum k' - gammaSum (Fin.snoc k' 0) g)
    (hy_not : y ∉ gExcpSet g h w) :
    gDenLabel k' g h w y =
      y + ((gExcpSet g h w).filter (y < ·)).card + gammaSum (Fin.snoc k' 0) g := by
  rw [gDenLabel_def]
  simp only [show ¬ (multSum k' - gammaSum (Fin.snoc k' 0) g < y) by omega, ite_false, hy_not,
    hy1, ite_true]
  set S := gExcpSet g h w
  have hpartS : S.card = (S.filter (y < ·)).card + (S.filter (¬ y < ·)).card := by
    conv_lhs => rw [← Finset.filter_union_filter_not_eq (y < ·) S]
    exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not S S (y < ·))
  have hle_eq : S.filter (¬ y < ·) = Finset.Ico 1 y ∩ S := by
    ext i; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico]
    refine ⟨fun ⟨hiS, hle⟩ ↦ ⟨⟨(Finset.mem_Icc.mp (hsub hiS)).1, ?_⟩, hiS⟩,
      fun ⟨⟨_, hlt⟩, hiS⟩ ↦ ⟨hiS, by omega⟩⟩
    have : i ≠ y := fun h ↦ hy_not (h ▸ hiS); omega
  have hIco := Finset.card_sdiff_add_card_inter (Finset.Ico 1 y) S
  have hcard_Ico : (Finset.Ico 1 y).card = y - 1 := by simp
  rw [hpartS, hle_eq]; omega

/-- Upper bound `gDenLabel k' g h w y ≤ multSum k'` for $1 \le y$. -/
theorem gDenLabel_le_multSum {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ)
    (hsub : gExcpSet g h w ⊆ Finset.Icc 1 (multSum k' - gammaSum (Fin.snoc k' 0) g))
    {y : ℕ} (hy1 : 1 ≤ y) : gDenLabel k' g h w y ≤ multSum k' := by
  have hγ : gammaSum (Fin.snoc k' 0) g ≤ multSum k' := gammaSum_snoc_le_multSum k' 0 g
  by_cases hgt : multSum k' - gammaSum (Fin.snoc k' 0) g < y
  · rw [gDenLabel_of_gt_sub_gamma k' g h w hgt]; omega
  · push Not at hgt
    have hcard : ((gExcpSet g h w).filter (y < ·)).card ≤
        multSum k' - gammaSum (Fin.snoc k' 0) g - y := by
      simpa using Finset.card_le_card (s := (gExcpSet g h w).filter (y < ·))
        (t := Finset.Ioc y (multSum k' - gammaSum (Fin.snoc k' 0) g)) fun i hi ↦
          Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hi).2,
            (Finset.mem_Icc.mp (hsub (Finset.mem_filter.mp hi).1)).2⟩
    by_cases hmem : y ∈ gExcpSet g h w
    · rw [gDenLabel_of_mem_gExcpSet k' g h w hgt hmem]; omega
    · rw [gDenLabel_nonExcp_eq k' g h w hsub hy1 hgt hmem]; omega

/-- Characterization of `gDenLabel k' g h w y ≤ γ` on $[1, m' + 1]$. -/
theorem gDenLabel_le_gamma_iff {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ)
    (hsub : gExcpSet g h w ⊆ Finset.Icc 1 (multSum k' - gammaSum (Fin.snoc k' 0) g))
    {y : ℕ} (hy1 : 1 ≤ y) (hy2 : y ≤ multSum k' + 1) :
    gDenLabel k' g h w y ≤ gammaSum (Fin.snoc k' 0) g ↔
      multSum k' - gammaSum (Fin.snoc k' 0) g < y := by
  have hγ : gammaSum (Fin.snoc k' 0) g ≤ multSum k' := gammaSum_snoc_le_multSum k' 0 g
  by_cases hgt : multSum k' - gammaSum (Fin.snoc k' 0) g < y
  · rw [gDenLabel_of_gt_sub_gamma k' g h w hgt]; omega
  · push Not at hgt
    by_cases hmem : y ∈ gExcpSet g h w
    · rw [gDenLabel_of_mem_gExcpSet k' g h w hgt hmem]; omega
    · rw [gDenLabel_nonExcp_eq k' g h w hsub hy1 hgt hmem]; omega

/-- Upper bound `gDenLabel k' g h w y ≤ s + γ` iff `m' - γ < y ∨ y ∈ gExcpSet g h w`. -/
theorem gDenLabel_le_card_add_gamma_iff {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ)
    {y : ℕ} (hy1 : 1 ≤ y) (hy2 : y ≤ multSum k' + 1) :
    gDenLabel k' g h w y ≤ (gExcpSet g h w).card + gammaSum (Fin.snoc k' 0) g ↔
      multSum k' - gammaSum (Fin.snoc k' 0) g < y ∨ y ∈ gExcpSet g h w := by
  have hγ : gammaSum (Fin.snoc k' 0) g ≤ multSum k' := gammaSum_snoc_le_multSum k' 0 g
  by_cases hgt : multSum k' - gammaSum (Fin.snoc k' 0) g < y
  · rw [gDenLabel_of_gt_sub_gamma k' g h w hgt]; simp only [hgt, true_or, iff_true]; omega
  · push Not at hgt
    by_cases hmem : y ∈ gExcpSet g h w
    · rw [gDenLabel_of_mem_gExcpSet k' g h w hgt hmem]
      have hss : (gExcpSet g h w).filter (y < ·) ⊂ gExcpSet g h w :=
        Finset.filter_ssubset.mpr ⟨y, hmem, Nat.lt_irrefl y⟩
      have := Finset.card_lt_card hss; simp only [hmem, or_true, iff_true]; omega
    · rw [gDenLabel_def]
      simp only [show ¬ (multSum k' - gammaSum (Fin.snoc k' 0) g < y) by omega, ite_false, hmem,
        hy1, ite_true, or_self, iff_false]; omega

/-- Tuple $T^{(b)} = (a_1, \dots, a_{m' + 1})$ of $g\mathrm{den}_h$-labels on unstarred spaces. -/
def gDenLabelTuple {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) :
    Fin (multSum k' + 1) → ℕ := fun pos ↦ gDenLabel k' g h w (pos.1 + 1)

/-- Explicit evaluation of `gDenLabelTuple`. -/
@[simp, grind =]
theorem gDenLabelTuple_apply {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ)
    (pos : Fin (multSum k' + 1)) :
    gDenLabelTuple k' g h w pos = gDenLabel k' g h w (pos.1 + 1) := rfl

private lemma gDenLabelTuple_ne_of_lt {n₀ : ℕ} {k' : Fin n₀ → ℕ} {g h : ℕ} {w : List ℕ}
    (hsub : gExcpSet g h w ⊆ Finset.Icc 1 (multSum k' - gammaSum (Fin.snoc k' 0) g))
    {p₁ p₂ : Fin (multSum k' + 1)} (hlt : p₁ < p₂) :
    gDenLabelTuple k' g h w p₁ ≠ gDenLabelTuple k' g h w p₂ := by
  intro heq; set y₁ := p₁.1 + 1; set y₂ := p₂.1 + 1
  have hy1_pos : 1 ≤ y₁ := Nat.succ_pos _; have hy2_pos : 1 ≤ y₂ := Nat.succ_pos _
  have hy2_le : y₂ ≤ multSum k' + 1 := p₂.isLt
  have hy_lt : y₁ < y₂ := Nat.add_lt_add_right hlt 1
  have hlbl : gDenLabel k' g h w y₁ = gDenLabel k' g h w y₂ := heq
  by_cases hgt₂ : multSum k' - gammaSum (Fin.snoc k' 0) g < y₂
  · by_cases hgt₁ : multSum k' - gammaSum (Fin.snoc k' 0) g < y₁
    · rw [gDenLabel_of_gt_sub_gamma k' g h w hgt₁,
        gDenLabel_of_gt_sub_gamma k' g h w hgt₂] at hlbl; omega
    · have h1 := mt (gDenLabel_le_gamma_iff k' g h w hsub hy1_pos (by omega)).mp hgt₁
      have h2 := (gDenLabel_le_gamma_iff k' g h w hsub hy2_pos hy2_le).mpr hgt₂; omega
  · push Not at hgt₂; have hgt₁ : y₁ ≤ multSum k' - gammaSum (Fin.snoc k' 0) g := by omega
    by_cases hm₁ : y₁ ∈ gExcpSet g h w <;> by_cases hm₂ : y₂ ∈ gExcpSet g h w
    · rw [gDenLabel_of_mem_gExcpSet k' g h w hgt₁ hm₁,
        gDenLabel_of_mem_gExcpSet k' g h w hgt₂ hm₂] at hlbl
      have hss : (gExcpSet g h w).filter (y₂ < ·) ⊂ (gExcpSet g h w).filter (y₁ < ·) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hx).1, hy_lt.trans (Finset.mem_filter.mp hx).2⟩, fun h_eq ↦ by
            have hy₂_in : y₂ ∈ (gExcpSet g h w).filter (y₁ < ·) :=
              Finset.mem_filter.mpr ⟨hm₂, hy_lt⟩
            rw [← h_eq, Finset.mem_filter] at hy₂_in; exact (lt_irrefl y₂) hy₂_in.2⟩
      have := Finset.card_lt_card hss; omega
    · have h1 := (gDenLabel_le_card_add_gamma_iff k' g h w hy1_pos (by omega)).mpr (Or.inr hm₁)
      have h2 := mt (gDenLabel_le_card_add_gamma_iff k' g h w hy2_pos hy2_le).mp
        (by simp [hm₂]; omega)
      omega
    · have h1 := mt (gDenLabel_le_card_add_gamma_iff k' g h w hy1_pos (by omega)).mp
        (by simp [hm₁]; omega)
      have h2 := (gDenLabel_le_card_add_gamma_iff k' g h w hy2_pos hy2_le).mpr (Or.inr hm₂)
      omega
    · have hn1 : ¬ (multSum k' - gammaSum (Fin.snoc k' 0) g < y₁) := by omega
      have hn2 : ¬ (multSum k' - gammaSum (Fin.snoc k' 0) g < y₂) := by omega
      rw [gDenLabel_def, gDenLabel_def] at hlbl
      simp only [hn1, hn2, ite_false, hm₁, hm₂, hy1_pos, hy2_pos, ite_true] at hlbl
      have hss : Finset.Ico 1 y₁ \ gExcpSet g h w ⊂ Finset.Ico 1 y₂ \ gExcpSet g h w :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset_sdiff
          (Finset.Ico_subset_Ico_right hy_lt.le) (Finset.Subset.refl _), fun h_eq ↦ by
            have hy₁_in : y₁ ∈ Finset.Ico 1 y₂ \ gExcpSet g h w :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨hy1_pos, hy_lt⟩, hm₁⟩
            rw [← h_eq, Finset.mem_sdiff, Finset.mem_Ico] at hy₁_in
            exact (lt_irrefl y₁) hy₁_in.1.2⟩
      have := Finset.card_lt_card hss; omega

/-- Injectivity of `gDenLabelTuple k' g h w` when $1 \le g$ and
$w \in \mathfrak{S}_{M' \cup \{n^b\}}$. -/
theorem gDenLabelTuple_injective {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h : ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) :
    Function.Injective (gDenLabelTuple k' g h w) := by
  have hsub := gExcpSet_subset_Icc_sub_gamma h hg hw
  intro p₁ p₂ heq; rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
  · exact absurd heq (gDenLabelTuple_ne_of_lt hsub hlt)
  · rfl
  · exact absurd heq.symm (gDenLabelTuple_ne_of_lt hsub hgt)

/-- Surjectivity onto `{0, ..., m'}`: image of `gDenLabelTuple` equals `Finset.Iic (multSum k')`. -/
theorem image_univ_gDenLabelTuple {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h : ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) :
    Finset.univ.image (gDenLabelTuple k' g h w) = Finset.Iic (multSum k') := by
  have hsub := gExcpSet_subset_Icc_sub_gamma h hg hw
  refine Finset.eq_of_subset_of_card_le (fun c hc ↦ ?_) ?_
  · obtain ⟨pos, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_Iic.mpr (gDenLabel_le_multSum k' g h w hsub (Nat.succ_pos _))
  · rw [Finset.card_image_of_injective _ (gDenLabelTuple_injective hg hw), Finset.card_fin,
      Nat.card_Iic]

/-- Inverse lookup of the $g\mathrm{den}_h$-labeling returning $y \in [1, m' + 1]$. -/
def gDenSpaceOfLabel {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) (c : ℕ) : ℕ :=
  match (List.finRange (multSum k' + 1)).find?
      (fun pos ↦ gDenLabel k' g h w (pos.1 + 1) == c) with
  | some pos => pos.1 + 1 | none => multSum k' + 1

/-- Explicit unfolding of `gDenSpaceOfLabel`. -/
theorem gDenSpaceOfLabel_def {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) (c : ℕ) :
    gDenSpaceOfLabel k' g h w c =
      match (List.finRange (multSum k' + 1)).find?
          (fun pos ↦ gDenLabel k' g h w (pos.1 + 1) == c) with
      | some pos => pos.1 + 1 | none => multSum k' + 1 := rfl

/-- Bounds $1 \le \mathrm{gDenSpaceOfLabel}\ k'\ g\ h\ w\ c \le m' + 1$ for all inputs. -/
theorem gDenSpaceOfLabel_bounds {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) (c : ℕ) :
    1 ≤ gDenSpaceOfLabel k' g h w c ∧ gDenSpaceOfLabel k' g h w c ≤ multSum k' + 1 := by
  rw [gDenSpaceOfLabel_def]; split
  · next pos _ => exact ⟨Nat.succ_pos _, pos.isLt⟩
  · exact ⟨Nat.succ_pos _, le_rfl⟩

/-- Left-inverse property `gDenSpaceOfLabel (gDenLabel y) = y` for $1 \le y \le m' + 1$. -/
theorem gDenSpaceOfLabel_gDenLabel {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h : ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) {y : ℕ} (hy1 : 1 ≤ y)
    (hy2 : y ≤ multSum k' + 1) :
    gDenSpaceOfLabel k' g h w (gDenLabel k' g h w y) = y := by
  let p₀ : Fin (multSum k' + 1) := ⟨y - 1, by omega⟩
  have hp₀_val : p₀.1 + 1 = y := by dsimp [p₀]; omega
  have hex : ∃ pos ∈ List.finRange (multSum k' + 1),
      (gDenLabel k' g h w (pos.1 + 1) == gDenLabel k' g h w y) = true :=
    ⟨p₀, List.mem_finRange p₀, by simp [hp₀_val]⟩
  obtain ⟨pos, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hpred : gDenLabel k' g h w (pos.1 + 1) = gDenLabel k' g h w (p₀.1 + 1) := by
    simpa [hp₀_val] using List.find?_some hfind
  rw [gDenSpaceOfLabel_def, hfind, gDenLabelTuple_injective hg hw hpred]; exact hp₀_val

/-- Right-inverse property `gDenLabel (gDenSpaceOfLabel c) = c` for $c \le m'$. -/
theorem gDenLabel_gDenSpaceOfLabel {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h : ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) {c : ℕ} (hc : c ≤ multSum k') :
    gDenLabel k' g h w (gDenSpaceOfLabel k' g h w c) = c := by
  have hc_mem : c ∈ Finset.univ.image (gDenLabelTuple k' g h w) := by
    rw [image_univ_gDenLabelTuple hg hw]; exact Finset.mem_Iic.mpr hc
  obtain ⟨pos, _, hlbl⟩ := Finset.mem_image.mp hc_mem
  rw [gDenLabelTuple_apply] at hlbl
  rw [← hlbl, gDenSpaceOfLabel_gDenLabel hg hw (Nat.succ_pos _) pos.isLt]

/-- Evaluation at `c = 0`: `gDenSpaceOfLabel k' g h w 0 = multSum k' + 1`. -/
theorem gDenSpaceOfLabel_zero {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h : ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) :
    gDenSpaceOfLabel k' g h w 0 = multSum k' + 1 := by
  conv_lhs => rw [← gDenLabel_last k' g h w]
  exact gDenSpaceOfLabel_gDenLabel hg hw (Nat.succ_pos _) le_rfl

private lemma lexNormalForm_eq_of_perm {w u : List ℕ} (hp : w.Perm u)
    (hu : u.Pairwise (· ≤ ·)) : w.lexNormalForm = u :=
  (List.lexNormalForm_eq_iff_perm.mpr hp).trans (List.lexNormalForm_eq_self_iff.mpr hu)

private lemma gExcpFinSet_of_lexNormalForm (g l : ℕ) {w u : List ℕ} (hu : w.lexNormalForm = u)
    (hlen : w.length = u.length) :
    gExcpFinSet g l w = Finset.univ.filter fun idx : Fin w.length ↦
      u[idx.1]'(hlen ▸ idx.2) + g ≤ w[idx.1] ∧ l ≤ w[idx.1] := by
  ext idx; simp only [mem_gExcpFinSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [List.getElem_of_eq hu]

private lemma image_univ_filter_eq_of_list {m : ℕ} {p : Fin m → Prop} [DecidablePred p]
    {f : Fin m → ℕ} {L : List ℕ} {s : Finset ℕ}
    (hL : ((List.finRange m).filter fun x ↦ decide (p x)).map f = L)
    (hs : ∀ x, x ∈ L ↔ x ∈ s) : (Finset.univ.filter p).image f = s := by ext x; simp [← hs, ← hL]

/-- Concrete verification of the $3\mathrm{den}_3$-labeling table on
$N = \{1^3, 2^3, 3, 4, 5^2, 6^2, 7^2\}$ and $w = 5121264732165$. -/
theorem example_gDenLabel_5121264732165 :
    let k' : Fin 6 → ℕ := ![3, 3, 1, 1, 2, 2]
    let w : List ℕ := [5, 1, 2, 1, 2, 6, 4, 7, 3, 2, 1, 6, 5]
    gammaSum (Fin.snoc k' 0) 3 = 4 ∧ gExcpSet 3 3 w = {1, 6, 8} ∧
      List.ofFn (gDenLabelTuple k' 3 3 w) = [7, 8, 9, 10, 11, 6, 12, 5, 4, 3, 2, 1, 0] := by
  dsimp only; set k' : Fin 6 → ℕ := ![3, 3, 1, 1, 2, 2]
  set w : List ℕ := [5, 1, 2, 1, 2, 6, 4, 7, 3, 2, 1, 6, 5]
  have hgam : gammaSum (Fin.snoc k' 0) 3 = 4 := by
    rw [gammaSum_snoc, Finset.sum_filter, Fin.sum_univ_def]; decide
  have hm' : multSum k' = 12 := by rw [multSum_def, Fin.sum_univ_def]; decide
  have hlex : w.lexNormalForm = [1, 1, 1, 2, 2, 2, 3, 4, 5, 5, 6, 6, 7] :=
    lexNormalForm_eq_of_perm (by decide) (by decide)
  have hgexcp : gExcpSet 3 3 w = {1, 6, 8} := by
    rw [gExcpSet_def, gExcpFinSet_of_lexNormalForm 3 3 hlex rfl]
    exact image_univ_filter_eq_of_list (L := [1, 6, 8]) (by decide) (by simp)
  refine ⟨hgam, hgexcp, List.ext_getElem (by simp [hm']) fun i hi1 _ ↦ ?_⟩
  have h1 : 1 ≤ i + 1 := Nat.succ_pos _
  have hcard : ({1, 6, 8} : Finset ℕ).card = 3 := by decide
  rw [List.getElem_ofFn, gDenLabelTuple_apply, gDenLabel_def]
  simp only [hm', hgam, hgexcp, h1, ite_true, hcard]
  have hval : ∀ idx : Fin 13,
      (if 12 - 4 < idx.1 + 1 then 12 + 1 - (idx.1 + 1)
        else if idx.1 + 1 ∈ ({1, 6, 8} : Finset ℕ) then
          4 + 1 + (({1, 6, 8} : Finset ℕ).filter (idx.1 + 1 < ·)).card
        else 4 + 3 + 1 + (Finset.Ico 1 (idx.1 + 1) \ {1, 6, 8}).card) =
          [7, 8, 9, 10, 11, 6, 12, 5, 4, 3, 2, 1, 0][idx.1] := fun idx ↦ by
    fin_cases idx <;> decide
  exact hval ⟨i, by simpa [hm'] using hi1⟩

end DenLabeling

/-! ### 2. Unified Cyclic Shift Primitives and the Forward Map `\phi_{n, g, h}` -/

section ShiftAndDenPhi

/-- Right cyclic-shift insertion of `val` into `w` along $1$-indexed `posList`. -/
def shiftInsertRight (val : ℕ) (w : List ℕ) (posList : List ℕ) : List ℕ :=
  let extPos := posList ++ [w.length + 1]
  List.ofFn fun i : Fin (w.length + 1) ↦
    match (List.finRange extPos.length).find? (fun z ↦ extPos[z.1] == i.1 + 1) with
    | some z => if z.1 = 0 then val else w.getD (extPos[z.1 - 1]'(by omega) - 1) 0
    | none => w.getD i.1 0

/-- Explicit unfolding of `shiftInsertRight`. -/
theorem shiftInsertRight_def (val : ℕ) (w : List ℕ) (posList : List ℕ) :
    shiftInsertRight val w posList =
      let extPos := posList ++ [w.length + 1]
      List.ofFn fun i : Fin (w.length + 1) ↦
        match (List.finRange extPos.length).find? (fun z ↦ extPos[z.1] == i.1 + 1) with
        | some z => if z.1 = 0 then val else w.getD (extPos[z.1 - 1]'(by omega) - 1) 0
        | none => w.getD i.1 0 := rfl

/-- Left cyclic-shift removal on `u` along $1$-indexed `posList`. -/
def shiftRemoveLeft (u : List ℕ) (posList : List ℕ) : List ℕ :=
  let extPos := posList ++ [u.length]
  List.ofFn fun i : Fin (u.length - 1) ↦
    match (List.finRange posList.length).find? (fun z ↦ posList[z.1] == i.1 + 1) with
    | some z => u.getD (extPos[z.1 + 1]'(by simp [extPos]) - 1) 0
    | none => u.getD i.1 0

/-- Explicit unfolding of `shiftRemoveLeft`. -/
theorem shiftRemoveLeft_def (u : List ℕ) (posList : List ℕ) :
    shiftRemoveLeft u posList =
      let extPos := posList ++ [u.length]
      List.ofFn fun i : Fin (u.length - 1) ↦
        match (List.finRange posList.length).find? (fun z ↦ posList[z.1] == i.1 + 1) with
        | some z => u.getD (extPos[z.1 + 1]'(by simp [extPos]) - 1) 0
        | none => u.getD i.1 0 := rfl

/-- Length of `shiftInsertRight val w posList` is `w.length + 1`. -/
@[simp, grind =]
theorem length_shiftInsertRight (val : ℕ) (w posList : List ℕ) :
    (shiftInsertRight val w posList).length = w.length + 1 := by simp [shiftInsertRight_def]

/-- Length of `shiftRemoveLeft u posList` is `u.length - 1`. -/
@[simp, grind =]
theorem length_shiftRemoveLeft (u posList : List ℕ) :
    (shiftRemoveLeft u posList).length = u.length - 1 := by simp [shiftRemoveLeft_def]

private lemma getElem_shiftInsertRight_raw (val : ℕ) (w posList : List ℕ) {i : ℕ}
    (hi : i < (shiftInsertRight val w posList).length) :
    (shiftInsertRight val w posList)[i]'hi =
      let extPos := posList ++ [w.length + 1]
      match (List.finRange extPos.length).find? (fun z ↦ extPos[z.1] == i + 1) with
      | some z => if z.1 = 0 then val else w.getD (extPos[z.1 - 1]'(by omega) - 1) 0
      | none => w.getD i 0 := by
  rw [List.getElem_of_eq (shiftInsertRight_def val w posList) _, List.getElem_ofFn]

private lemma getElem_shiftRemoveLeft_raw (u posList : List ℕ) {i : ℕ}
    (hi : i < (shiftRemoveLeft u posList).length) :
    (shiftRemoveLeft u posList)[i]'hi =
      let extPos := posList ++ [u.length]
      match (List.finRange posList.length).find? (fun z ↦ posList[z.1] == i + 1) with
      | some z => u.getD (extPos[z.1 + 1]'(by simp [extPos]) - 1) 0
      | none => u.getD i 0 := by
  rw [List.getElem_of_eq (shiftRemoveLeft_def u posList) _, List.getElem_ofFn]

private lemma find?_finRange_eq_some_of_nodup {L : List ℕ} (hnod : L.Nodup) {k : ℕ}
    (hk : k < L.length) :
    (List.finRange L.length).find? (fun z ↦ L[z.1] == L[k]) = some ⟨k, hk⟩ := by
  have hex : ∃ z ∈ List.finRange L.length, (L[z.1] == L[k]) = true :=
    ⟨⟨k, hk⟩, List.mem_finRange ⟨k, hk⟩, by simp⟩
  obtain ⟨z, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have heq : L[z.1] = L[k] := by simpa using List.find?_some hfind
  exact Fin.ext (Fin.val_eq_of_eq ((List.nodup_iff_injective_get.mp hnod) heq)) ▸ hfind

private lemma find?_finRange_eq_none_of_notMem {L : List ℕ} {q : ℕ} (hq : q ∉ L) :
    (List.finRange L.length).find? (fun z ↦ L[z.1] == q) = none := by
  rw [List.find?_eq_none]; intro z _; simp only [beq_iff_eq]; intro h
  exact hq (h ▸ List.getElem_mem z.2)

private lemma pairwise_lt_append_singleton {posList : List ℕ} {top : ℕ}
    (hpair : posList.Pairwise (· < ·)) (hlt : ∀ p ∈ posList, p < top) :
    (posList ++ [top]).Pairwise (· < ·) :=
  List.pairwise_append.mpr ⟨hpair, List.pairwise_singleton _ _, fun p hp _ hq ↦
    List.mem_singleton.mp hq ▸ hlt p hp⟩

/-- Along an empty position list, `shiftInsertRight val w []` appends `val` at the right end. -/
@[simp, grind =]
theorem shiftInsertRight_nil (val : ℕ) (w : List ℕ) : shiftInsertRight val w [] = w ++ [val] := by
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  rw [getElem_shiftInsertRight_raw]; dsimp only; simp only [List.nil_append]
  by_cases hi : i < w.length
  · rw [find?_finRange_eq_none_of_notMem (by simp; omega), List.getD_eq_getElem _ _ hi,
      List.getElem_append_left hi]
  · have heq : i = w.length := by simp at hi1; omega
    subst heq; simp [List.finRange_succ]

/-- At any $1$-indexed `q ∈ [1, w.length]` with `q ∉ posList`, `shiftInsertRight` preserves `w`. -/
theorem getElem_shiftInsertRight_of_notMem (val : ℕ) (w posList : List ℕ) {q : ℕ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ w.length) (hq_not : q ∉ posList) :
    (shiftInsertRight val w posList)[q - 1]'(by simp; omega) = w[q - 1]'(by omega) := by
  have hnot_ext : q ∉ posList ++ [w.length + 1] := by
    simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hq_not, by omega⟩
  rw [getElem_shiftInsertRight_raw]; dsimp only
  simp only [show q - 1 + 1 = q by omega, find?_finRange_eq_none_of_notMem hnot_ext]
  exact List.getD_eq_getElem w 0 (by omega)

/-- Unified `extPos[0]` evaluation of `shiftInsertRight`. -/
theorem getElem_shiftInsertRight_extPos_zero (val : ℕ) (w : List ℕ) {posList : List ℕ}
    (hpair : posList.Pairwise (· < ·)) (hbnd : ∀ p ∈ posList, 1 ≤ p ∧ p ≤ w.length) :
    (shiftInsertRight val w posList)[(posList ++ [w.length + 1])[0]'(by simp) - 1]'(by
      rcases posList with _ | ⟨p, ps⟩
      · simp
      · have := hbnd p List.mem_cons_self; simp; omega) = val := by
  set extPos := posList ++ [w.length + 1]
  have hext_nod : extPos.Nodup :=
    (pairwise_lt_append_singleton hpair fun p hp ↦ by have := (hbnd p hp).2; omega).imp ne_of_lt
  have hp_pos : 1 ≤ extPos[0]'(by simp [extPos]) := by
    rcases posList with _ | ⟨p, ps⟩
    · simp [extPos]
    · exact (hbnd p List.mem_cons_self).1
  rw [getElem_shiftInsertRight_raw]; dsimp only
  change (match (List.finRange extPos.length).find?
      (fun z ↦ extPos[z.1] == extPos[0]'(by simp [extPos]) - 1 + 1) with
    | some z => if z.1 = 0 then val else w.getD (extPos[z.1 - 1]'(by omega) - 1) 0
    | none => w.getD (extPos[0]'(by simp [extPos]) - 1) 0) = val
  simp only [show extPos[0]'(by simp [extPos]) - 1 + 1 = extPos[0]'(by simp [extPos]) by omega]
  rw [find?_finRange_eq_some_of_nodup hext_nod (by simp [extPos])]; simp

/-- Unified `extPos[z + 1]` evaluation of `shiftInsertRight` for `z < posList.length`. -/
theorem getElem_shiftInsertRight_extPos_succ (val : ℕ) (w : List ℕ) {posList : List ℕ}
    (hpair : posList.Pairwise (· < ·)) (hbnd : ∀ p ∈ posList, 1 ≤ p ∧ p ≤ w.length)
    {z : ℕ} (hz : z < posList.length) :
    (shiftInsertRight val w posList)[(posList ++ [w.length + 1])[z + 1]'(by simp; omega) - 1]'(by
      by_cases hz1 : z + 1 < posList.length
      · have := hbnd posList[z + 1] (List.getElem_mem hz1)
        simp [List.getElem_append_left hz1]; omega
      · simp [show z + 1 = posList.length by omega]) = w[posList[z] - 1]'(by
          have := hbnd posList[z] (List.getElem_mem hz); omega) := by
  set extPos := posList ++ [w.length + 1]
  have hext_nod : extPos.Nodup :=
    (pairwise_lt_append_singleton hpair fun p hp ↦ by have := (hbnd p hp).2; omega).imp ne_of_lt
  have hpos_z1 : 1 ≤ extPos[z + 1]'(by simp [extPos]; omega) := by
    by_cases hz1 : z + 1 < posList.length
    · simpa [extPos, List.getElem_append_left hz1] using
        (hbnd posList[z + 1] (List.getElem_mem hz1)).1
    · simp [extPos, show z + 1 = posList.length by omega]
  rw [getElem_shiftInsertRight_raw]; dsimp only
  change (match (List.finRange extPos.length).find?
      (fun idx ↦ extPos[idx.1] == extPos[z + 1]'(by simp [extPos]; omega) - 1 + 1) with
    | some idx => if idx.1 = 0 then val else w.getD (extPos[idx.1 - 1]'(by omega) - 1) 0
    | none => w.getD (extPos[z + 1]'(by simp [extPos]; omega) - 1) 0) = _
  simp only [show extPos[z + 1]'(by simp [extPos]; omega) - 1 + 1 =
    extPos[z + 1]'(by simp [extPos]; omega) by omega]
  rw [find?_finRange_eq_some_of_nodup hext_nod (by simp [extPos]; omega)]
  have hext_z : extPos[z]'(by simp [extPos]; omega) = posList[z] := List.getElem_append_left hz
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, hext_z]
  exact List.getD_eq_getElem w 0 (by have := hbnd posList[z] (List.getElem_mem hz); omega)

/-- At `posList[0]`, `shiftInsertRight` places `val`. -/
theorem getElem_shiftInsertRight_head (val : ℕ) (w : List ℕ) {posList : List ℕ}
    (hpair : posList.Pairwise (· < ·)) (hbnd : ∀ p ∈ posList, 1 ≤ p ∧ p ≤ w.length)
    (hne : posList ≠ []) :
    (shiftInsertRight val w posList)[posList[0]'(List.length_pos_iff.mpr hne) - 1]'(by
      have h0 := List.length_pos_iff.mpr hne
      have := hbnd (posList[0]'h0) (List.getElem_mem h0); simp; omega) = val := by
  have h0 : 0 < posList.length := List.length_pos_iff.mpr hne
  have heq : (posList ++ [w.length + 1])[0]'(by simp) = posList[0]'h0 :=
    List.getElem_append_left h0
  exact (getElem_congr_idx _ (by omega) _).symm.trans
    (getElem_shiftInsertRight_extPos_zero val w hpair hbnd)

/-- At `posList[z + 1]`, `shiftInsertRight` places `w[posList[z] - 1]`. -/
theorem getElem_shiftInsertRight_succ (val : ℕ) (w : List ℕ) {posList : List ℕ}
    (hpair : posList.Pairwise (· < ·)) (hbnd : ∀ p ∈ posList, 1 ≤ p ∧ p ≤ w.length)
    {z : ℕ} (hz : z + 1 < posList.length) :
    (shiftInsertRight val w posList)[posList[z + 1] - 1]'(by
      have := hbnd posList[z + 1] (List.getElem_mem hz); simp; omega) =
      w[posList[z]'(by omega) - 1]'(by
        have := hbnd posList[z] (List.getElem_mem (by omega)); omega) := by
  have heq : (posList ++ [w.length + 1])[z + 1]'(by simp; omega) = posList[z + 1] :=
    List.getElem_append_left hz
  exact (getElem_congr_idx _ (by omega) _).symm.trans
    (getElem_shiftInsertRight_extPos_succ val w hpair hbnd (by omega))

/-- At `w.length` ($1$-indexed `w.length + 1`), `shiftInsertRight` places last-shifted entry. -/
theorem getElem_shiftInsertRight_last (val : ℕ) (w : List ℕ) {posList : List ℕ}
    (hpair : posList.Pairwise (· < ·)) (hbnd : ∀ p ∈ posList, 1 ≤ p ∧ p ≤ w.length)
    (hne : posList ≠ []) :
    (shiftInsertRight val w posList)[w.length]'(by simp) =
      w[posList[posList.length - 1]'(by have := List.length_pos_iff.mpr hne; omega) - 1]'(by
        have hlen := List.length_pos_iff.mpr hne
        have := hbnd posList[posList.length - 1] (List.getElem_mem (by omega)); omega) := by
  have hlen : 0 < posList.length := List.length_pos_iff.mpr hne
  have h := getElem_shiftInsertRight_extPos_succ val w hpair hbnd (z := posList.length - 1)
    (by omega)
  have hidx : (posList ++ [w.length + 1])[posList.length - 1 + 1]'(by simp; omega) =
      w.length + 1 := by simp [show posList.length - 1 + 1 = posList.length by omega]
  exact (getElem_congr_idx _ (by omega) _).symm.trans h

/-- Cons recurrence for `shiftInsertRight`. -/
theorem shiftInsertRight_cons (val : ℕ) (w : List ℕ) {p : ℕ} {ps : List ℕ}
    (hpair : (p :: ps).Pairwise (· < ·)) (hbnd : ∀ q ∈ p :: ps, 1 ≤ q ∧ q ≤ w.length) :
    shiftInsertRight val w (p :: ps) =
      shiftInsertRight (w[p - 1]'(by have := hbnd p List.mem_cons_self; omega))
        (w.set (p - 1) val) ps := by
  obtain ⟨hp_lt, hps_pair⟩ := List.pairwise_cons.mp hpair
  have hp_bnd := hbnd p List.mem_cons_self
  have hps_bnd : ∀ q ∈ ps, 1 ≤ q ∧ q ≤ (w.set (p - 1) val).length := fun q hq ↦ by
    simpa using hbnd q (List.mem_cons_of_mem p hq)
  set w' := w.set (p - 1) val; have hw'_len : w'.length = w.length := by simp [w']
  set val' := w[p - 1]'(by omega)
  refine List.ext_getElem (by simp [hw'_len]) fun q hq1 _ ↦ ?_
  by_cases hqp : q + 1 = p
  · have hq_idx : q = p - 1 := by omega
    subst hq_idx
    have h1 := getElem_shiftInsertRight_head val w hpair hbnd (List.cons_ne_nil p ps)
    have h2 := getElem_shiftInsertRight_of_notMem val' w' ps hp_bnd.1 (by omega)
      (fun hm ↦ (lt_irrefl p) (hp_lt p hm))
    exact h1.trans (h2.trans (by simp [w'])).symm
  · by_cases hmem : q + 1 ∈ ps ++ [w.length + 1]
    · obtain ⟨z, hz, hget⟩ := List.getElem_of_mem hmem
      have hq_idx : q = (ps ++ [w.length + 1])[z] - 1 := by omega
      subst hq_idx; rcases z with _ | z'
      · have h1 := getElem_shiftInsertRight_extPos_succ val w hpair hbnd (z := 0) (Nat.succ_pos _)
        have h2 := getElem_shiftInsertRight_extPos_zero val' w' hps_pair hps_bnd
        have hidx1 : (p :: ps ++ [w.length + 1])[0 + 1]'(by simp) =
            (ps ++ [w.length + 1])[0]'(by simp) := rfl
        have hidx2 : (ps ++ [w'.length + 1])[0]'(by simp) =
            (ps ++ [w.length + 1])[0]'(by simp) := by simp only [hw'_len]
        exact ((getElem_congr_idx _ (by omega) _).trans h1).trans
          ((getElem_congr_idx _ (by omega) _).trans h2).symm
      · have hz' : z' < ps.length := by simp at hz; omega
        have h1 := getElem_shiftInsertRight_extPos_succ val w hpair hbnd (Nat.succ_lt_succ hz')
        have h2 := getElem_shiftInsertRight_extPos_succ val' w' hps_pair hps_bnd hz'
        have hne_p : p - 1 ≠ ps[z'] - 1 := by have := hp_lt ps[z'] (List.getElem_mem hz'); omega
        have hw'_get : w'[ps[z'] - 1]'(by
            have := hps_bnd ps[z'] (List.getElem_mem hz'); omega) =
            w[ps[z'] - 1]'(by
              have := hbnd ps[z'] (List.mem_cons_of_mem p (List.getElem_mem hz')); omega) := by
          simp [w', List.getElem_set_ne hne_p]
        have hidx2 : (ps ++ [w'.length + 1])[z' + 1]'(by simp; omega) =
            (ps ++ [w.length + 1])[z' + 1]'(by simp; omega) := by simp only [hw'_len]
        exact ((getElem_congr_idx _ rfl _).trans h1).trans
          (((getElem_congr_idx _ (by omega) _).trans h2).trans hw'_get).symm
    · have hnot_ps : q + 1 ∉ ps := fun hm ↦ hmem (List.mem_append_left _ hm)
      have hne_top : q + 1 ≠ w.length + 1 := fun ht ↦
        hmem (List.mem_append_right _ (List.mem_singleton.mpr ht))
      have hq_le : q + 1 ≤ w.length := by simp at hq1; omega
      have h1 := getElem_shiftInsertRight_of_notMem val w (p :: ps) (Nat.succ_pos q) hq_le
        (by simp [hqp, hnot_ps])
      have h2 := getElem_shiftInsertRight_of_notMem val' w' ps (Nat.succ_pos q) (by omega) hnot_ps
      have hw'_get : w'[q]'(by omega) = w[q]'(by omega) := by
        simp [w', List.getElem_set_ne (by omega : p - 1 ≠ q)]
      exact h1.trans (h2.trans hw'_get).symm

private lemma perm_getElem_cons_set :
    ∀ (val : ℕ) (w : List ℕ) {idx : ℕ} (hidx : idx < w.length),
      (w[idx] :: w.set idx val).Perm (val :: w)
  | _, [], _, hidx => absurd hidx (Nat.not_lt_zero _)
  | val, a :: as, 0, _ => List.Perm.swap val a as
  | val, a :: as, k + 1, hidx => by
      have hk : k < as.length := by simp at hidx; omega
      simp only [List.getElem_cons_succ, List.set_cons_succ]
      exact (List.Perm.swap a (as[k]'hk) _).trans
        (((perm_getElem_cons_set val as hk).cons a).trans (List.Perm.swap val a as))

/-- `shiftInsertRight val w posList` is a permutation of `val :: w`. -/
theorem perm_shiftInsertRight :
    ∀ (val : ℕ) (w : List ℕ) {posList : List ℕ},
      posList.Pairwise (· < ·) → (∀ p ∈ posList, 1 ≤ p ∧ p ≤ w.length) →
      (shiftInsertRight val w posList).Perm (val :: w)
  | val, w, [], _, _ => by rw [shiftInsertRight_nil]; exact List.perm_append_singleton val w
  | val, w, p :: ps, hpair, hbnd => by
      have hp := hbnd p List.mem_cons_self
      rw [shiftInsertRight_cons val w hpair hbnd]
      exact (perm_shiftInsertRight (w[p - 1]'(by omega)) (w.set (p - 1) val)
        (List.pairwise_cons.mp hpair).2 fun q hq ↦ by
          simpa using hbnd q (List.mem_cons_of_mem p hq)).trans
        (perm_getElem_cons_set val w (by omega))

/-- At any $1$-indexed `q ∈ [1, u.length - 1]` with `q ∉ posList`, `shiftRemoveLeft` preserves
`u`. -/
theorem getElem_shiftRemoveLeft_of_notMem (u posList : List ℕ) {q : ℕ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ u.length - 1) (hq_not : q ∉ posList) :
    (shiftRemoveLeft u posList)[q - 1]'(by simp; omega) = u[q - 1]'(by omega) := by
  rw [getElem_shiftRemoveLeft_raw]; dsimp only
  simp only [show q - 1 + 1 = q by omega, find?_finRange_eq_none_of_notMem hq_not]
  exact List.getD_eq_getElem u 0 (by omega)

/-- At `posList[z]` (`z < posList.length`), `shiftRemoveLeft` places `u[extPos[z + 1] - 1]`. -/
theorem getElem_shiftRemoveLeft_pos (u : List ℕ) {posList : List ℕ}
    (hpair : posList.Pairwise (· < ·)) (hbnd : ∀ p ∈ posList, 1 ≤ p ∧ p ≤ u.length - 1)
    {z : ℕ} (hz : z < posList.length) :
    (shiftRemoveLeft u posList)[posList[z] - 1]'(by
      have := hbnd posList[z] (List.getElem_mem hz); simp; omega) =
      u[(posList ++ [u.length])[z + 1]'(by simp; omega) - 1]'(by
        have := hbnd posList[z] (List.getElem_mem hz)
        by_cases hz1 : z + 1 < posList.length
        · have := hbnd posList[z + 1] (List.getElem_mem hz1)
          simp [List.getElem_append_left hz1]; omega
        · simp [show z + 1 = posList.length by omega]; omega) := by
  have hp_b := hbnd posList[z] (List.getElem_mem hz)
  have hidx_lt : (posList ++ [u.length])[z + 1]'(by simp; omega) - 1 < u.length := by
    by_cases hz1 : z + 1 < posList.length
    · have := hbnd posList[z + 1] (List.getElem_mem hz1)
      simp [List.getElem_append_left hz1]; omega
    · simp [show z + 1 = posList.length by omega]; omega
  rw [getElem_shiftRemoveLeft_raw]; dsimp only
  change (match (List.finRange posList.length).find?
      (fun idx ↦ posList[idx.1] == posList[z] - 1 + 1) with
    | some idx => u.getD ((posList ++ [u.length])[idx.1 + 1]'(by simp) - 1) 0
    | none => u.getD (posList[z] - 1) 0) = _
  simp only [show posList[z] - 1 + 1 = posList[z] by omega,
    find?_finRange_eq_some_of_nodup (hpair.imp ne_of_lt) hz]
  exact List.getD_eq_getElem u 0 hidx_lt

/-- Left-inverse law `shiftRemoveLeft (shiftInsertRight val w posList) posList = w`. -/
@[simp, grind =]
theorem shiftRemoveLeft_shiftInsertRight (val : ℕ) (w : List ℕ) {posList : List ℕ}
    (hpair : posList.Pairwise (· < ·)) (hbnd : ∀ p ∈ posList, 1 ≤ p ∧ p ≤ w.length) :
    shiftRemoveLeft (shiftInsertRight val w posList) posList = w := by
  set u := shiftInsertRight val w posList
  have hu_len : u.length = w.length + 1 := length_shiftInsertRight val w posList
  have hbnd_u : ∀ p ∈ posList, 1 ≤ p ∧ p ≤ u.length - 1 := fun p hp ↦ by
    rw [hu_len]; exact hbnd p hp
  refine List.ext_getElem (by simp [hu_len]) fun i hi1 _ ↦ ?_
  by_cases hmem : i + 1 ∈ posList
  · obtain ⟨z, hz, hget⟩ := List.getElem_of_mem hmem
    have hrem := getElem_shiftRemoveLeft_pos u hpair hbnd_u hz
    have hins := getElem_shiftInsertRight_extPos_succ val w hpair hbnd hz
    have hidx1 : (posList ++ [u.length])[z + 1]'(by simp; omega) =
        (posList ++ [w.length + 1])[z + 1]'(by simp; omega) := by simp [hu_len]
    exact ((getElem_congr_idx _ (by omega) _).trans hrem).trans
      (((getElem_congr_idx u (by omega) _).trans hins).trans (getElem_congr_idx w (by omega) _))
  · exact (getElem_shiftRemoveLeft_of_notMem u posList (Nat.succ_pos i)
      (by rw [hu_len]; omega) hmem).trans
      (getElem_shiftInsertRight_of_notMem val w posList (Nat.succ_pos i) (by omega) hmem)

/-- Right-inverse law
`shiftInsertRight (u[extPos[0] - 1]) (shiftRemoveLeft u posList) posList = u`. -/
theorem shiftInsertRight_shiftRemoveLeft (u : List ℕ) {posList : List ℕ} (hu : 1 ≤ u.length)
    (hpair : posList.Pairwise (· < ·)) (hbnd : ∀ p ∈ posList, 1 ≤ p ∧ p ≤ u.length - 1) :
    shiftInsertRight (u[(posList ++ [u.length])[0]'(by simp) - 1]'(by
      rcases posList with _ | ⟨p, ps⟩
      · simp; omega
      · have := hbnd p List.mem_cons_self; simp; omega))
      (shiftRemoveLeft u posList) posList = u := by
  set w := shiftRemoveLeft u posList
  have hw_len : w.length = u.length - 1 := length_shiftRemoveLeft u posList
  have hw1 : w.length + 1 = u.length := by omega
  have hbnd_w : ∀ p ∈ posList, 1 ≤ p ∧ p ≤ w.length := fun p hp ↦ by rw [hw_len]; exact hbnd p hp
  set p₀ := (posList ++ [u.length])[0]'(by simp)
  set val := u[p₀ - 1]'(by
    rcases posList with _ | ⟨p, ps⟩
    · simp [p₀]; omega
    · have := hbnd p List.mem_cons_self; simp [p₀]; omega)
  refine List.ext_getElem (by simp [hw1]) fun q _ _ ↦ ?_
  by_cases hmem : q + 1 ∈ posList ++ [w.length + 1]
  · obtain ⟨z, hz, hget⟩ := List.getElem_of_mem hmem
    rcases z with _ | z'
    · have h0 := getElem_shiftInsertRight_extPos_zero val w hpair hbnd_w
      have hp0_eq : (posList ++ [w.length + 1])[0]'(by simp) = p₀ := by simp [p₀, hw1]
      have hq_eq : q = p₀ - 1 := by have : p₀ = q + 1 := hp0_eq.symm.trans hget; omega
      subst hq_eq; exact (getElem_congr_idx _ (by omega) _).symm.trans h0
    · have hz'_lt : z' < posList.length := by simp at hz; omega
      have hins := getElem_shiftInsertRight_extPos_succ val w hpair hbnd_w hz'_lt
      have hrem := getElem_shiftRemoveLeft_pos u hpair hbnd hz'_lt
      have hq_eq : q = (posList ++ [w.length + 1])[z' + 1]'hz - 1 := by omega
      subst hq_eq
      have hidx_u : (posList ++ [u.length])[z' + 1]'(by simp; omega) =
          (posList ++ [w.length + 1])[z' + 1]'hz := by simp [hw1]
      exact (hins.trans hrem).trans (getElem_congr_idx u (by omega) _)
  · have hq_not : q + 1 ∉ posList := fun hp ↦ hmem (List.mem_append_left _ hp)
    have hq_ne_top : q + 1 ≠ w.length + 1 := fun ht ↦
      hmem (List.mem_append_right _ (List.mem_singleton.mpr ht))
    have hq_le_w : q + 1 ≤ w.length := by omega
    exact (getElem_shiftInsertRight_of_notMem val w posList (Nat.succ_pos q) hq_le_w hq_not).trans
      (getElem_shiftRemoveLeft_of_notMem u posList (Nat.succ_pos q) (by omega) hq_not)

/-- Sorted list $i_1 < \dots < i_a$ of $1$-indexed positions in `gExcpSet g h w` that are
$\ge y$. -/
def denPhiExcpFrom (g h : ℕ) (w : List ℕ) (y : ℕ) : List ℕ :=
  ((List.range w.length).map (· + 1)).filter fun i ↦ decide (y ≤ i ∧ i ∈ gExcpSet g h w)

/-- Explicit unfolding of `denPhiExcpFrom`. -/
theorem denPhiExcpFrom_def (g h : ℕ) (w : List ℕ) (y : ℕ) :
    denPhiExcpFrom g h w y =
      ((List.range w.length).map (· + 1)).filter fun i ↦ decide (y ≤ i ∧ i ∈ gExcpSet g h w) := rfl

/-- Smallest $0$-indexed cutoff `kIdx < iList.length` in Case 2 of $\phi_{n,g,h}$ satisfying
$w_{i_k} < x_{i_{k + 1}} + g$ (with convention $x_{i_{a + 1}} = n₀ + 1$). -/
def denPhiStopIdx (n₀ g h : ℕ) (w : List ℕ) (y : ℕ) : ℕ :=
  let iList := denPhiExcpFrom g h w y
  match (List.finRange iList.length).find? (fun z ↦
      let xNext :=
        if _ : z.1 + 1 < iList.length then w.lexNormalForm.getD (iList[z.1 + 1] - 1) (n₀ + 1)
        else n₀ + 1
      w.getD (iList[z.1] - 1) 0 < xNext + g) with
  | some z => z.1 | none => iList.length - 1

/-- Explicit unfolding of `denPhiStopIdx`. -/
theorem denPhiStopIdx_def (n₀ g h : ℕ) (w : List ℕ) (y : ℕ) :
    denPhiStopIdx n₀ g h w y =
      let iList := denPhiExcpFrom g h w y
      match (List.finRange iList.length).find? (fun z ↦
          let xNext :=
            if _ : z.1 + 1 < iList.length then w.lexNormalForm.getD (iList[z.1 + 1] - 1) (n₀ + 1)
            else n₀ + 1
          w.getD (iList[z.1] - 1) 0 < xNext + g) with
      | some z => z.1 | none => iList.length - 1 := rfl

/-- Smallest $1$-indexed position $p$ whose sorted-word entry satisfies
$x_p \ge \mathrm{val} - g + 1$. -/
def denPhiSplitPos (g : ℕ) (w : List ℕ) (val : ℕ) : ℕ :=
  1 + w.lexNormalForm.countP (· < val - g + 1)

/-- Explicit unfolding of `denPhiSplitPos`. -/
theorem denPhiSplitPos_def (g : ℕ) (w : List ℕ) (val : ℕ) :
    denPhiSplitPos g w val = 1 + w.lexNormalForm.countP (· < val - g + 1) := rfl

/-- Sorted list $j_1 < \dots < j_b$ of $1$-indexed non-excedance positions $j \ge p$ in `w`. -/
def denPhiNexcpFrom (g h : ℕ) (w : List ℕ) (p : ℕ) : List ℕ :=
  ((List.range w.length).map (· + 1)).filter fun j ↦ decide (p ≤ j ∧ j ∉ gExcpSet g h w)

/-- Explicit unfolding of `denPhiNexcpFrom`. -/
theorem denPhiNexcpFrom_def (g h : ℕ) (w : List ℕ) (p : ℕ) :
    denPhiNexcpFrom g h w p =
      ((List.range w.length).map (· + 1)).filter fun j ↦ decide (p ≤ j ∧ j ∉ gExcpSet g h w) := rfl

/-- Forward multipermutation insertion map
$\phi_{n, g, h} : \mathfrak{S}_{N'} \times \{0, \dots, m'\} \to \mathfrak{S}_N$ ($n = n₀ + 1$). -/
def denPhi {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) (c : ℕ) : List ℕ :=
  if c = 0 then
    shiftInsertRight (n₀ + 1) w (((List.range w.length).map (· + 1)).filter (multSum k' + 1 ≤ ·))
  else
    let y := gDenSpaceOfLabel k' g h w c
    if y ∈ gExcpSet g h w then
      let iList := denPhiExcpFrom g h w y
      let kIdx := denPhiStopIdx n₀ g h w y
      let ik := iList.getD kIdx y
      shiftInsertRight (n₀ + 1) w
        (iList.take (kIdx + 1) ++ denPhiNexcpFrom g h w (denPhiSplitPos g w (w.getD (ik - 1) 0)))
    else shiftInsertRight (n₀ + 1) w (y :: denPhiNexcpFrom g h w (y + 1))

/-- Explicit unfolding of `denPhi`. -/
theorem denPhi_def {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) (c : ℕ) :
    denPhi k' g h w c =
      if c = 0 then
        shiftInsertRight (n₀ + 1) w
          (((List.range w.length).map (· + 1)).filter (multSum k' + 1 ≤ ·))
      else
        let y := gDenSpaceOfLabel k' g h w c
        if y ∈ gExcpSet g h w then
          let iList := denPhiExcpFrom g h w y
          let kIdx := denPhiStopIdx n₀ g h w y
          let ik := iList.getD kIdx y
          shiftInsertRight (n₀ + 1) w (iList.take (kIdx + 1) ++
            denPhiNexcpFrom g h w (denPhiSplitPos g w (w.getD (ik - 1) 0)))
        else shiftInsertRight (n₀ + 1) w (y :: denPhiNexcpFrom g h w (y + 1)) := rfl

/-- Case 1 unfolding of `denPhi` (`c = 0`). -/
theorem denPhi_zero {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) :
    denPhi k' g h w 0 =
      shiftInsertRight (n₀ + 1) w
        (((List.range w.length).map (· + 1)).filter (multSum k' + 1 ≤ ·)) := by simp [denPhi_def]

/-- Case 2 unfolding of `denPhi` (`c ≠ 0` and `y ∈ gExcpSet g h w`). -/
theorem denPhi_of_mem_gExcpSet {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) {c : ℕ}
    (hc : c ≠ 0) (hy : gDenSpaceOfLabel k' g h w c ∈ gExcpSet g h w) :
    denPhi k' g h w c =
      let y := gDenSpaceOfLabel k' g h w c
      let iList := denPhiExcpFrom g h w y
      let kIdx := denPhiStopIdx n₀ g h w y
      let ik := iList.getD kIdx y
      shiftInsertRight (n₀ + 1) w (iList.take (kIdx + 1) ++
        denPhiNexcpFrom g h w (denPhiSplitPos g w (w.getD (ik - 1) 0))) := by
  simp [denPhi_def, hc, hy]

/-- Case 3 unfolding of `denPhi` (`c ≠ 0` and `y ∉ gExcpSet g h w`). -/
theorem denPhi_of_notMem_gExcpSet {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) {c : ℕ}
    (hc : c ≠ 0) (hy : gDenSpaceOfLabel k' g h w c ∉ gExcpSet g h w) :
    denPhi k' g h w c =
      let y := gDenSpaceOfLabel k' g h w c
      shiftInsertRight (n₀ + 1) w (y :: denPhiNexcpFrom g h w (y + 1)) := by
  simp [denPhi_def, hc, hy]

/-- Length of `denPhi k' g h w c` is `w.length + 1`. -/
@[simp, grind =]
theorem length_denPhi {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) (c : ℕ) :
    (denPhi k' g h w c).length = w.length + 1 := by
  by_cases hc : c = 0
  · subst hc; rw [denPhi_zero, length_shiftInsertRight]
  · by_cases hy : gDenSpaceOfLabel k' g h w c ∈ gExcpSet g h w
    · rw [denPhi_of_mem_gExcpSet k' g h w hc hy]; simp
    · rw [denPhi_of_notMem_gExcpSet k' g h w hc hy]; simp

private lemma pairwise_lt_map_range_succ (m : ℕ) :
    ((List.range m).map (· + 1)).Pairwise (· < ·) :=
  List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h ↦ Nat.add_lt_add_right h 1)

private lemma getElem_lt_iff_lt_countP_of_pairwise :
    ∀ {L : List ℕ}, L.Pairwise (· ≤ ·) → ∀ {idx target : ℕ} (hidx : idx < L.length),
      L[idx] < target ↔ idx < L.countP (· < target)
  | [], _, _, _, hidx => absurd hidx (Nat.not_lt_zero _)
  | a :: as, hpair, idx, target, hidx => by
      obtain ⟨ha_le, has_pair⟩ := List.pairwise_cons.mp hpair
      by_cases hat : a < target
      · rw [List.countP_cons_of_pos (by simpa using hat)]
        rcases idx with _ | idx'
        · simp [hat]
        · have hidx' : idx' < as.length := by simp at hidx; omega
          have := getElem_lt_iff_lt_countP_of_pairwise has_pair (target := target) hidx'
          simp only [List.getElem_cons_succ]; omega
      · rw [List.countP_cons_of_neg (by simpa using hat)]
        have hall : ∀ y ∈ as, ¬ y < target := fun y hy ↦ by have := ha_le y hy; omega
        rw [List.countP_eq_zero.mpr fun y hy ↦ by simp [hall y hy]]
        rcases idx with _ | idx'
        · simp [hat]
        · have hidx' : idx' < as.length := by simp at hidx; omega
          simp only [List.getElem_cons_succ]
          exact ⟨fun h ↦ absurd h (hall as[idx'] (List.getElem_mem hidx')),
            fun h ↦ absurd h (Nat.not_lt_zero _)⟩

/-- Sorted-word threshold characterization of `denPhiSplitPos g w val`. -/
theorem lt_denPhiSplitPos_iff {g : ℕ} {w : List ℕ} {val q : ℕ} (hq1 : 1 ≤ q)
    (hq2 : q ≤ w.length) :
    q < denPhiSplitPos g w val ↔
      w.lexNormalForm[q - 1]'(by simp; omega) < val - g + 1 := by
  rw [denPhiSplitPos_def]
  have := getElem_lt_iff_lt_countP_of_pairwise w.pairwise_le_lexNormalForm
    (idx := q - 1) (target := val - g + 1) (by simp; omega)
  omega

/-- Complementary lower-bound characterization of `denPhiSplitPos g w val`. -/
theorem denPhiSplitPos_le_iff {g : ℕ} {w : List ℕ} {val q : ℕ} (hq1 : 1 ≤ q)
    (hq2 : q ≤ w.length) :
    denPhiSplitPos g w val ≤ q ↔
      val - g + 1 ≤ w.lexNormalForm[q - 1]'(by simp; omega) := by
  rw [← not_lt, lt_denPhiSplitPos_iff hq1 hq2, not_lt]

/-- When all multiplicities in `k'` are positive (and `1 ≤ b` if `val - g + 1 = n₀ + 1`),
`val - g + 1` occurs literally at position `p = denPhiSplitPos g w val` in `w.lexNormalForm`. -/
theorem getElem_lexNormalForm_denPhiSplitPos {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g val : ℕ}
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b))
    (hk_pos : ∀ r : Fin n₀, 1 ≤ k' r) (hb_pos : val - g + 1 = n₀ + 1 → 1 ≤ b)
    (hval_lo : g ≤ val) (hval_hi : val ≤ n₀ + 1) (hg : 1 ≤ g) :
    let p := denPhiSplitPos g w val
    ∃ hp : 1 ≤ p ∧ p ≤ w.length, w.lexNormalForm[p - 1]'(by simp; omega) = val - g + 1 := by
  dsimp only; set target := val - g + 1
  have ht_bounds : 1 ≤ target ∧ target ≤ n₀ + 1 := by omega
  have ht_mem : target ∈ w.lexNormalForm := by
    rw [lexNormalForm_of_mem_multiPerms hw, ← List.count_pos_iff, count_sortedWord,
      dite_eq_left ht_bounds]
    by_cases htop : target = n₀ + 1
    · rw [show (⟨target - 1, by omega⟩ : Fin (n₀ + 1)) = Fin.last n₀ from Fin.ext (by simp [htop]),
        Fin.snoc_last]; exact hb_pos htop
    · rw [show (⟨target - 1, by omega⟩ : Fin (n₀ + 1)) =
        (⟨target - 1, by omega⟩ : Fin n₀).castSucc from rfl, Fin.snoc_castSucc]; exact hk_pos _
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ht_mem
  have hidx_w : idx < w.length := by simpa using hidx
  have hp_pos : 1 ≤ denPhiSplitPos g w val := by rw [denPhiSplitPos_def]; omega
  have hp_le : denPhiSplitPos g w val ≤ idx + 1 :=
    (denPhiSplitPos_le_iff (Nat.succ_pos idx) (by omega)).mpr (le_of_eq hget.symm)
  have hp_w : denPhiSplitPos g w val ≤ w.length := by omega
  refine ⟨⟨hp_pos, hp_w⟩, ?_⟩
  have hge := (denPhiSplitPos_le_iff hp_pos hp_w).mp le_rfl
  rcases eq_or_lt_of_le hp_le with heq | hlt
  · exact (getElem_congr_idx w.lexNormalForm (by omega : denPhiSplitPos g w val - 1 = idx)
      (by simp; omega)).trans hget
  · have := (List.pairwise_iff_getElem.mp w.pairwise_le_lexNormalForm)
      (denPhiSplitPos g w val - 1) idx (by simp; omega) hidx (by omega); omega

private lemma filter_map_range_ge (m' : ℕ) :
    ∀ d : ℕ, (((List.range (m' + d)).map (· + 1)).filter (m' + 1 ≤ ·)) =
      (List.range d).map (m' + 1 + ·)
  | 0 => List.filter_eq_nil_iff.mpr fun x hx ↦ by
      simp only [List.mem_map, List.mem_range, decide_eq_true_eq] at hx ⊢
      obtain ⟨a, ha, rfl⟩ := hx; omega
  | d + 1 => by
      rw [← Nat.add_assoc, List.range_succ, List.map_append, List.filter_append,
        filter_map_range_ge m' d, List.range_succ, List.map_append]
      simp [Nat.add_assoc, Nat.add_comm 1 d]

/-- When `c = 0` and `multSum k' ≤ w.length`, `denPhi` inserts `n₀ + 1` after the `m'`-th
letter. -/
theorem denPhi_zero_eq_take_append_drop {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) {w : List ℕ}
    (hlen : multSum k' ≤ w.length) :
    denPhi k' g h w 0 = w.take (multSum k') ++ [n₀ + 1] ++ w.drop (multSum k') := by
  rw [denPhi_zero]; set m' := multSum k'
  set posList := ((List.range w.length).map (· + 1)).filter (m' + 1 ≤ ·)
  have hpos_eq : posList = (List.range (w.length - m')).map (m' + 1 + ·) := by
    change (((List.range w.length).map (· + 1)).filter (m' + 1 ≤ ·)) = _
    conv_lhs => rw [show w.length = m' + (w.length - m') by omega]
    exact filter_map_range_ge m' (w.length - m')
  have hpair : posList.Pairwise (· < ·) := (pairwise_lt_map_range_succ w.length).filter _
  have hbnd : ∀ p ∈ posList, 1 ≤ p ∧ p ≤ w.length := fun p hp ↦ by
    simp only [posList, List.mem_filter, List.mem_map, List.mem_range] at hp
    obtain ⟨⟨a, ha, rfl⟩, _⟩ := hp; omega
  refine List.ext_getElem (by simp [Nat.min_eq_left hlen]; omega) fun i hi1 _ ↦ ?_
  by_cases hi_lt : i < m'
  · rw [List.getElem_append_left (by simp [Nat.min_eq_left hlen]; omega),
      List.getElem_append_left (by simp [Nat.min_eq_left hlen, hi_lt]), List.getElem_take]
    exact getElem_shiftInsertRight_of_notMem (n₀ + 1) w posList (Nat.succ_pos i) (by omega)
      (by simp [hpos_eq]; omega)
  · by_cases hi_eq : i = m'
    · subst hi_eq
      have h0 := getElem_shiftInsertRight_extPos_zero (n₀ + 1) w hpair hbnd
      have hext0 : (posList ++ [w.length + 1])[0]'(by simp) = m' + 1 := by
        by_cases hmw : w.length - m' = 0
        · simp [hpos_eq, hmw]; omega
        · simp [hpos_eq, show 0 < w.length - m' by omega]
      rw [List.getElem_append_left (by simp [Nat.min_eq_left hlen]),
        List.getElem_append_right (by simp [Nat.min_eq_left hlen])]
      simp only [List.length_take, Nat.min_eq_left hlen, Nat.sub_self, List.getElem_singleton]
      exact (getElem_congr_idx _ (by omega) _).symm.trans h0
    · have hz_lt : i - (m' + 1) < posList.length := by simp [hpos_eq]; simp at hi1; omega
      have hsucc := getElem_shiftInsertRight_extPos_succ (n₀ + 1) w hpair hbnd hz_lt
      have hext_s : (posList ++ [w.length + 1])[i - (m' + 1) + 1]'(by simp; omega) = i + 1 := by
        by_cases hz1 : i - (m' + 1) + 1 < posList.length
        · rw [List.getElem_append_left hz1]; simp [hpos_eq] at hz1 ⊢; omega
        · have heq : i - (m' + 1) + 1 = posList.length := by omega
          simp only [heq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
          simp [hpos_eq] at heq; omega
      have hpz : posList[i - (m' + 1)]'hz_lt = i := by simp [hpos_eq]; omega
      rw [List.getElem_append_right (by simp [Nat.min_eq_left hlen]; omega)]
      simp only [List.length_append, List.length_take, Nat.min_eq_left hlen, List.length_singleton,
        List.getElem_drop]
      exact ((getElem_congr_idx _ (by omega) _).symm.trans hsucc).trans
        (getElem_congr_idx w (by omega) _)

/-- Well-formedness of Case 2's position list `iList.take (kIdx + 1) ++ jList`. -/
theorem denPhi_case2_posList_props (n₀ : ℕ) {g h : ℕ} {w : List ℕ} {y : ℕ}
    (hy : y ∈ gExcpSet g h w) :
    let iList := denPhiExcpFrom g h w y
    let kIdx := denPhiStopIdx n₀ g h w y
    let ik := iList.getD kIdx y
    let p := denPhiSplitPos g w (w.getD (ik - 1) 0)
    let posList := iList.take (kIdx + 1) ++ denPhiNexcpFrom g h w p
    0 < iList.length ∧ kIdx < iList.length ∧ iList.getD 0 0 = y ∧
      ik ∈ gExcpSet g h w ∧ ik < p ∧ posList ≠ [] ∧ posList.getD 0 0 = y ∧
      posList.Pairwise (· < ·) ∧ (∀ q ∈ posList, 1 ≤ q ∧ q ≤ w.length) := by
  dsimp only; set iList := denPhiExcpFrom g h w y; set kIdx := denPhiStopIdx n₀ g h w y
  set ik := iList.getD kIdx y; set p := denPhiSplitPos g w (w.getD (ik - 1) 0)
  set jList := denPhiNexcpFrom g h w p
  obtain ⟨hy1, hy2, _⟩ := mem_gExcpSet_iff.mp hy
  have hi_pair : iList.Pairwise (· < ·) := (pairwise_lt_map_range_succ w.length).filter _
  have hj_pair : jList.Pairwise (· < ·) := (pairwise_lt_map_range_succ w.length).filter _
  have mem_iList : ∀ q, q ∈ iList ↔ 1 ≤ q ∧ q ≤ w.length ∧ y ≤ q ∧ q ∈ gExcpSet g h w :=
    fun q ↦ by
      simp only [iList, denPhiExcpFrom_def, List.mem_filter, List.mem_map, List.mem_range,
        decide_eq_true_eq]
      exact ⟨fun ⟨⟨a, ha, hq⟩, hyq, hqS⟩ ↦ ⟨by omega, by omega, hyq, hqS⟩,
        fun ⟨hq1, hq2, hyq, hqS⟩ ↦ ⟨⟨q - 1, by omega, by omega⟩, hyq, hqS⟩⟩
  have hy_in : y ∈ iList := (mem_iList y).mpr ⟨hy1, hy2, le_rfl, hy⟩
  have hi_pos : 0 < iList.length := List.length_pos_of_mem hy_in
  have hk_lt : kIdx < iList.length := by
    change denPhiStopIdx n₀ g h w y < iList.length; rw [denPhiStopIdx_def]; dsimp only
    split
    · next z _ => exact z.2
    · exact Nat.sub_lt hi_pos Nat.one_pos
  have hi0_ge : y ≤ iList[0] := ((mem_iList iList[0]).mp (List.getElem_mem hi_pos)).2.2.1
  obtain ⟨y_idx, hy_idx, hy_get⟩ := List.getElem_of_mem hy_in
  have hi0_le : iList[0] ≤ y := by
    rcases eq_or_lt_of_le (Nat.zero_le y_idx) with h0 | hpos
    · exact le_of_eq ((getElem_congr_idx iList h0 hi_pos).trans hy_get)
    · have := (List.pairwise_iff_getElem.mp hi_pair) 0 y_idx hi_pos hy_idx hpos; omega
  have hi0_eq : iList[0] = y := by omega
  have hi0_getD : iList.getD 0 0 = y := (List.getD_eq_getElem iList 0 hi_pos).trans hi0_eq
  have hik_eq : ik = iList[kIdx] := List.getD_eq_getElem iList y hk_lt
  have hik_excp : ik ∈ gExcpSet g h w :=
    ((mem_iList ik).mp (hik_eq ▸ List.getElem_mem hk_lt)).2.2.2
  obtain ⟨hik1, hik2, hik_gap, _⟩ := mem_gExcpSet_iff.mp hik_excp
  have hw_ik : w.getD (ik - 1) 0 = w[ik - 1]'(by omega) := List.getD_eq_getElem w 0 (by omega)
  have hik_lt_p : ik < p := by
    rw [show p = denPhiSplitPos g w (w.getD (ik - 1) 0) from rfl, hw_ik,
      lt_denPhiSplitPos_iff hik1 hik2]; omega
  have htake_pos : 0 < (iList.take (kIdx + 1)).length := by simp [hi_pos]
  have hpos_ne : iList.take (kIdx + 1) ++ jList ≠ [] :=
    List.append_ne_nil_of_left_ne_nil (List.ne_nil_of_length_pos htake_pos) jList
  have hpos0 : (iList.take (kIdx + 1) ++ jList).getD 0 0 = y := by
    rw [List.getD_eq_getElem _ 0 (List.length_pos_iff.mpr hpos_ne),
      List.getElem_append_left htake_pos, List.getElem_take]; exact hi0_eq
  have hpair_pos : (iList.take (kIdx + 1) ++ jList).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨hi_pair.take, hj_pair, fun a ha b hb ↦ ?_⟩
    obtain ⟨idx, hidx_take, rfl⟩ := List.getElem_of_mem ha
    rw [List.getElem_take] at *
    have hidx_len : idx < (iList.take (kIdx + 1)).length := hidx_take
    rw [List.length_take] at hidx_len
    have ha_le_ik : iList[idx]'(by omega) ≤ ik := by
      rw [hik_eq]
      rcases eq_or_lt_of_le (by omega : idx ≤ kIdx) with rfl | hlt
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hi_pair) idx kIdx (by omega) hk_lt hlt)
    simp only [jList, denPhiNexcpFrom_def, List.mem_filter, List.mem_map, List.mem_range,
      decide_eq_true_eq] at hb; omega
  have hbnd_pos : ∀ q ∈ iList.take (kIdx + 1) ++ jList, 1 ≤ q ∧ q ≤ w.length := fun q hq ↦ by
    rcases List.mem_append.mp hq with hqi | hqj
    · have := (mem_iList q).mp (List.mem_of_mem_take hqi); exact ⟨this.1, this.2.1⟩
    · simp only [jList, denPhiNexcpFrom_def, List.mem_filter, List.mem_map, List.mem_range] at hqj
      obtain ⟨⟨a, ha, rfl⟩, _⟩ := hqj; omega
  exact ⟨hi_pos, hk_lt, hi0_getD, hik_excp, hik_lt_p, hpos_ne, hpos0, hpair_pos, hbnd_pos⟩

/-- Well-formedness of Case 3's position list `y :: denPhiNexcpFrom g h w (y + 1)`. -/
theorem denPhi_case3_posList_props (g h : ℕ) (w : List ℕ) {y : ℕ} (hy1 : 1 ≤ y)
    (hy2 : y ≤ w.length) :
    (y :: denPhiNexcpFrom g h w (y + 1)).Pairwise (· < ·) ∧
      ∀ q ∈ y :: denPhiNexcpFrom g h w (y + 1), 1 ≤ q ∧ q ≤ w.length := by
  refine ⟨List.pairwise_cons.mpr ⟨fun j hj ↦ ?_,
    (pairwise_lt_map_range_succ w.length).filter _⟩, fun q hq ↦ ?_⟩
  · simp only [denPhiNexcpFrom_def, List.mem_filter, List.mem_map, List.mem_range,
      decide_eq_true_eq] at hj; omega
  · rcases List.mem_cons.mp hq with rfl | hj
    · exact ⟨hy1, hy2⟩
    · simp only [denPhiNexcpFrom_def, List.mem_filter, List.mem_map, List.mem_range] at hj
      obtain ⟨⟨a, ha, rfl⟩, _⟩ := hj; omega

/-- `denPhi k' g h w c` is a permutation of `(n₀ + 1) :: w`. -/
theorem perm_denPhi {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g : ℕ} (h : ℕ) {c : ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) (hc : c ≤ multSum k') :
    (denPhi k' g h w c).Perm ((n₀ + 1) :: w) := by
  have hw_len : w.length = multSum k' + b := by rw [length_of_mem_multiPerms hw, multSum_snoc]
  by_cases hc0 : c = 0
  · subst hc0; rw [denPhi_zero]
    refine perm_shiftInsertRight (n₀ + 1) w
      ((pairwise_lt_map_range_succ w.length).filter _) fun p hp ↦ ?_
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
    obtain ⟨⟨a, ha, rfl⟩, _⟩ := hp; omega
  · by_cases hy_mem : gDenSpaceOfLabel k' g h w c ∈ gExcpSet g h w
    · rw [denPhi_of_mem_gExcpSet k' g h w hc0 hy_mem]
      have hprops := denPhi_case2_posList_props n₀ hy_mem
      exact perm_shiftInsertRight (n₀ + 1) w hprops.2.2.2.2.2.2.2.1 hprops.2.2.2.2.2.2.2.2
    · rw [denPhi_of_notMem_gExcpSet k' g h w hc0 hy_mem]
      have hy_bnd := gDenSpaceOfLabel_bounds k' g h w c
      have hlbl := gDenLabel_gDenSpaceOfLabel (h := h) hg hw hc
      have hy_ne_last : gDenSpaceOfLabel k' g h w c ≠ multSum k' + 1 := fun heq ↦ by
        rw [heq, gDenLabel_last] at hlbl; exact hc0 hlbl.symm
      have hprops := denPhi_case3_posList_props g h w hy_bnd.1 (by omega)
      exact perm_shiftInsertRight (n₀ + 1) w hprops.1 hprops.2

/-- Membership $\phi_{n, g, h}(w, c) \in \mathfrak{S}_{M' \cup \{n^{b + 1}\}}$. -/
theorem denPhi_mem_multiPerms {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h c : ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) (hc : c ≤ multSum k') :
    denPhi k' g h w c ∈ multiPerms (Fin.snoc k' (b + 1)) := by
  rw [mem_multiPerms_iff]
  have hsw : sortedWord (Fin.snoc k' (b + 1)) = sortedWord (Fin.snoc k' b) ++ [n₀ + 1] := by
    simp [sortedWord_snoc, List.replicate_succ', List.append_assoc]
  rw [hsw]
  exact (perm_denPhi h hg hw hc).trans ((List.Perm.cons (n₀ + 1) (mem_multiPerms_iff.mp hw)).trans
    (List.perm_append_singleton (n₀ + 1) _).symm)

/-- Prefix preservation: positions strictly left of space `y` are unchanged by `denPhi`. -/
theorem getElem_denPhi_of_lt_space {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h c : ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) {j : ℕ}
    (hj : j + 1 < gDenSpaceOfLabel k' g h w c) :
    (denPhi k' g h w c)[j]'(by
      have := gDenSpaceOfLabel_bounds k' g h w c; have := length_of_mem_multiPerms hw
      simp [multSum_snoc] at *; omega) =
      w[j]'(by
        have := gDenSpaceOfLabel_bounds k' g h w c; have := length_of_mem_multiPerms hw
        simp [multSum_snoc] at *; omega) := by
  have hw_len : w.length = multSum k' + b := by rw [length_of_mem_multiPerms hw, multSum_snoc]
  have hy_bnd := gDenSpaceOfLabel_bounds k' g h w c
  have hj_le_w : j + 1 ≤ w.length := by omega
  by_cases hc0 : c = 0
  · subst hc0; have := gDenSpaceOfLabel_zero (h := h) hg hw
    rw [List.getElem_of_eq (denPhi_zero k' g h w) _]
    refine getElem_shiftInsertRight_of_notMem (n₀ + 1) w _ (Nat.succ_pos j) hj_le_w ?_
    simp only [List.mem_filter, decide_eq_true_eq, not_and]; intro _; omega
  · by_cases hy_mem : gDenSpaceOfLabel k' g h w c ∈ gExcpSet g h w
    · rw [List.getElem_of_eq (denPhi_of_mem_gExcpSet k' g h w hc0 hy_mem) _]
      have hprops := denPhi_case2_posList_props n₀ hy_mem
      refine getElem_shiftInsertRight_of_notMem (n₀ + 1) w _ (Nat.succ_pos j) hj_le_w fun hmem ↦ ?_
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
      have hpos_ne := hprops.2.2.2.2.2.1
      have h0_eq := (List.getD_eq_getElem _ 0 (List.length_pos_iff.mpr hpos_ne)).symm.trans
        hprops.2.2.2.2.2.2.1
      rcases eq_or_lt_of_le (Nat.zero_le idx) with rfl | hpos
      · omega
      · have := (List.pairwise_iff_getElem.mp hprops.2.2.2.2.2.2.2.1) 0 idx
          (List.length_pos_iff.mpr hpos_ne) hidx hpos; omega
    · rw [List.getElem_of_eq (denPhi_of_notMem_gExcpSet k' g h w hc0 hy_mem) _]
      refine getElem_shiftInsertRight_of_notMem (n₀ + 1) w _ (Nat.succ_pos j) hj_le_w ?_
      simp only [List.mem_cons, denPhiNexcpFrom_def, List.mem_filter, decide_eq_true_eq]
      rintro (heq | ⟨_, hge, _⟩) <;> omega

/-- At space `y = gDenSpaceOfLabel k' g h w c` for `0 < c ≤ m'`, `denPhi` places `n₀ + 1`. -/
theorem getElem_denPhi_space_of_pos {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h c : ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) (hc0 : 0 < c) (hc : c ≤ multSum k') :
    (denPhi k' g h w c)[gDenSpaceOfLabel k' g h w c - 1]'(by
      have := gDenSpaceOfLabel_bounds k' g h w c; have := length_of_mem_multiPerms hw
      simp [multSum_snoc] at *; omega) = n₀ + 1 := by
  have hw_len : w.length = multSum k' + b := by rw [length_of_mem_multiPerms hw, multSum_snoc]
  have hy_bnd := gDenSpaceOfLabel_bounds k' g h w c
  have hne0 : c ≠ 0 := by omega
  by_cases hy_mem : gDenSpaceOfLabel k' g h w c ∈ gExcpSet g h w
  · rw [List.getElem_of_eq (denPhi_of_mem_gExcpSet k' g h w hne0 hy_mem) _]
    have hprops := denPhi_case2_posList_props n₀ hy_mem
    have hpos_ne := hprops.2.2.2.2.2.1
    have hhead := getElem_shiftInsertRight_head (n₀ + 1) w hprops.2.2.2.2.2.2.2.1
      hprops.2.2.2.2.2.2.2.2 hpos_ne
    have h0_eq := (List.getD_eq_getElem _ 0 (List.length_pos_iff.mpr hpos_ne)).symm.trans
      hprops.2.2.2.2.2.2.1
    exact (getElem_congr_idx _ (by omega) _).symm.trans hhead
  · rw [List.getElem_of_eq (denPhi_of_notMem_gExcpSet k' g h w hne0 hy_mem) _]
    have hlbl := gDenLabel_gDenSpaceOfLabel (h := h) hg hw hc
    have hy_ne_last : gDenSpaceOfLabel k' g h w c ≠ multSum k' + 1 := fun heq ↦ by
      rw [heq, gDenLabel_last] at hlbl; omega
    have hprops := denPhi_case3_posList_props g h w hy_bnd.1 (by omega)
    simpa using getElem_shiftInsertRight_head (n₀ + 1) w hprops.1 hprops.2 (List.cons_ne_nil _ _)

/-- Concrete evaluation of Case 2 of $\phi_{7, 3, 3}$ on $w = 5121264732165$ and $c = 7$. -/
theorem example_denPhi_case2_c7 :
    let k' : Fin 6 → ℕ := ![3, 3, 1, 1, 2, 2]
    let w : List ℕ := [5, 1, 2, 1, 2, 6, 4, 7, 3, 2, 1, 6, 5]
    gDenSpaceOfLabel k' 3 3 w 7 = 1 ∧
      denPhi k' 3 3 w 7 = [7, 1, 2, 1, 2, 5, 4, 7, 6, 3, 2, 1, 6, 5] := by
  dsimp only; set k' : Fin 6 → ℕ := ![3, 3, 1, 1, 2, 2]
  set w : List ℕ := [5, 1, 2, 1, 2, 6, 4, 7, 3, 2, 1, 6, 5]
  have hm' : multSum k' = 12 := by rw [multSum_def, Fin.sum_univ_def]; decide
  have hw : w ∈ multiPerms (Fin.snoc k' 1) :=
    mem_multiPerms_iff_count.mpr ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hlex : w.lexNormalForm = [1, 1, 1, 2, 2, 2, 3, 4, 5, 5, 6, 6, 7] :=
    lexNormalForm_of_mem_multiPerms hw
  have hgexcp : gExcpSet 3 3 w = {1, 6, 8} := example_gDenLabel_5121264732165.2.1
  have hlbl1 : gDenLabel k' 3 3 w 1 = 7 := by
    have h0 := congrArg (fun L ↦ L.getD 0 0) example_gDenLabel_5121264732165.2.2
    have hlen0 : 0 < (List.ofFn (gDenLabelTuple k' 3 3 w)).length := by
      rw [List.length_ofFn, hm']; decide
    rw [List.getD_eq_getElem _ 0 hlen0, List.getElem_ofFn, gDenLabelTuple_apply] at h0; exact h0
  have hy : gDenSpaceOfLabel k' 3 3 w 7 = 1 := by
    rw [← hlbl1]
    exact gDenSpaceOfLabel_gDenLabel (by decide) hw (Nat.succ_pos 0) (by rw [hm']; decide)
  refine ⟨hy, ?_⟩
  have hiList : denPhiExcpFrom 3 3 w 1 = [1, 6, 8] := by rw [denPhiExcpFrom_def, hgexcp]; decide
  have hkIdx : denPhiStopIdx 6 3 3 w 1 = 1 := by
    rw [denPhiStopIdx_def]; dsimp only
    have hcongr : ∀ L : List ℕ, L = [1, 6, 8] →
        (match (List.finRange L.length).find? (fun z ↦
            let xNext := if _ : z.1 + 1 < L.length then w.lexNormalForm.getD (L[z.1 + 1] - 1) 7
              else 7
            w.getD (L[z.1] - 1) 0 < xNext + 3) with
          | some z => z.1 | none => L.length - 1) = 1 := by rintro _ rfl; rw [hlex]; decide
    exact hcongr _ hiList
  have hp : denPhiSplitPos 3 w 6 = 8 := by rw [denPhiSplitPos_def, hlex]; decide
  have hjList : denPhiNexcpFrom 3 3 w 8 = [9, 10, 11, 12, 13] := by
    rw [denPhiNexcpFrom_def, hgexcp]; decide
  have h1_mem : gDenSpaceOfLabel k' 3 3 w 7 ∈ gExcpSet 3 3 w := by rw [hy, hgexcp]; simp
  rw [denPhi_of_mem_gExcpSet k' 3 3 w (by decide) h1_mem]
  dsimp only; rw [hy, hiList, hkIdx]
  change shiftInsertRight 7 w ([1, 6] ++ denPhiNexcpFrom 3 3 w (denPhiSplitPos 3 w 6)) = _
  rw [hp, hjList]; decide

/-- Concrete evaluation of Case 3 of $\phi_{7, 3, 3}$ on $w = 5121264732165$ and $c = 11$. -/
theorem example_denPhi_case3_c11 :
    let k' : Fin 6 → ℕ := ![3, 3, 1, 1, 2, 2]
    let w : List ℕ := [5, 1, 2, 1, 2, 6, 4, 7, 3, 2, 1, 6, 5]
    gDenSpaceOfLabel k' 3 3 w 11 = 5 ∧
      denPhi k' 3 3 w 11 = [5, 1, 2, 1, 7, 6, 2, 7, 4, 3, 2, 1, 6, 5] := by
  dsimp only; set k' : Fin 6 → ℕ := ![3, 3, 1, 1, 2, 2]
  set w : List ℕ := [5, 1, 2, 1, 2, 6, 4, 7, 3, 2, 1, 6, 5]
  have hm' : multSum k' = 12 := by rw [multSum_def, Fin.sum_univ_def]; decide
  have hw : w ∈ multiPerms (Fin.snoc k' 1) :=
    mem_multiPerms_iff_count.mpr ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hgexcp : gExcpSet 3 3 w = {1, 6, 8} := example_gDenLabel_5121264732165.2.1
  have hlbl5 : gDenLabel k' 3 3 w 5 = 11 := by
    have h4 := congrArg (fun L ↦ L.getD 4 0) example_gDenLabel_5121264732165.2.2
    have hlen4 : 4 < (List.ofFn (gDenLabelTuple k' 3 3 w)).length := by
      rw [List.length_ofFn, hm']; decide
    rw [List.getD_eq_getElem _ 0 hlen4, List.getElem_ofFn, gDenLabelTuple_apply] at h4; exact h4
  have hy : gDenSpaceOfLabel k' 3 3 w 11 = 5 := by
    rw [← hlbl5]; exact gDenSpaceOfLabel_gDenLabel (by decide) hw (by decide) (by rw [hm']; decide)
  refine ⟨hy, ?_⟩
  have hjList : denPhiNexcpFrom 3 3 w 6 = [7, 9, 10, 11, 12, 13] := by
    rw [denPhiNexcpFrom_def, hgexcp]; decide
  have h5_not : gDenSpaceOfLabel k' 3 3 w 11 ∉ gExcpSet 3 3 w := by rw [hy, hgexcp]; simp
  rw [denPhi_of_notMem_gExcpSet k' 3 3 w (by decide) h5_not]
  dsimp only; rw [hy, hjList]; decide

end ShiftAndDenPhi

end Papers.arxiv_2601_20201
