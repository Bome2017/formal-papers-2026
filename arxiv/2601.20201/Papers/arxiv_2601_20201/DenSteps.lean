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

public import Papers.arxiv_2601_20201.DenForwardExcp

/-!
# Iterative Construction and Step Invariants of $\Phi^{\mathrm{den}}_{g, h}$

Defines the iterative partition-insertion algorithm $\Phi^{\mathrm{den}}_{g, h}$ on
multipermutations in Lean with standard Lean axioms, evaluates the worked four-step insertion
table on $w = 3224143121$ with $\lambda = (9, 9, 5, 4)$, and proves prefix label-set invariance,
the maximum-label bound, insertion-space monotonicity, and the prefix-$n$ absence invariant.

## Main declarations

- `Papers.arxiv_2601_20201.chooseDenPos`, `Papers.arxiv_2601_20201.phiDenStep`,
  `Papers.arxiv_2601_20201.phiDenWord`, `Papers.arxiv_2601_20201.phiDenRem`,
  `Papers.arxiv_2601_20201.phiDenY`, `Papers.arxiv_2601_20201.phiDenChosenLabel`,
  `Papers.arxiv_2601_20201.phiDen`: iterative construction of $\Phi^{\mathrm{den}}_{g, h}$.
- `Papers.arxiv_2601_20201.perm_map_phiDenChosenLabel_ofFn`,
  `Papers.arxiv_2601_20201.example_phiDen_3224143121`: multiset permutation between chosen
  labels and $\lambda$, and the worked four-step evaluation on $w = 3224143121$.
- `Papers.arxiv_2601_20201.image_Icc_gDenLabel_of_le_sub_gamma`,
  `Papers.arxiv_2601_20201.gDenLabel_ge_on_Icc_of_gt_card`,
  `Papers.arxiv_2601_20201.image_Icc_gDenLabel_denPhi`: prefix label-set interval formula,
  maximum-label bound, and prefix label-set invariance under `denPhi`.
- `Papers.arxiv_2601_20201.phiDenY_succ_le`,
  `Papers.arxiv_2601_20201.getElem_phiDenWord_ne_top_of_lt_y`,
  `Papers.arxiv_2601_20201.getElem_phiDenWord_ne_top_of_lt_phiDenY`: weak decrease
  $y_{b + 1} \le y_b$ and absence of $n$ strictly to the left of $y_b$.

## Source correspondence

Source: `den1.31.tex` (`arXiv:2601.20201v1`), Subsection 2.2
(lines 1619–1905):
- Lines 1619–1635 ($\Phi^{\mathrm{den}}_{g, h}$): `chooseDenPos`–`phiDen`,
  `phiDenWord_mem_and_card_rem`, `perm_map_phiDenChosenLabel_ofFn`.
- Lines 1639–1818 (Worked four-step insertion table): `example_phiDen_3224143121`.
- Lines 1821–1844 (Lemma 2.8 `\label{lem-y_b}` and `\label{eq-set}`):
  `image_Icc_gDenLabel_of_le_sub_gamma`, `image_Icc_gDenLabel_denPhi`, `phiDenY_succ_le`.
- Lines 1861–1865 (Prefix-$n$ absence in Lemma 2.9 `\label{lem-Phi-den1}`):
  `getElem_phiDenWord_prev_y_eq_top`, `getElem_phiDenWord_ne_top_of_lt_y`,
  `getElem_phiDenWord_ne_top_of_lt_phiDenY`.
- Lines 1903–1905: `gDenLabel_ge_on_Icc_of_gt_card`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_20201

/-! ### 1. Iterative Construction `\Phi^{\mathrm{den}}_{g, h}` and Basic Step Invariants -/

section PhiDenAlgorithm

/-- Greatest $1$-indexed space `y ∈ Finset.Icc 1 (multSum k' + 1)` whose `gDenLabel k' g h w y`
belongs to `rem : Multiset ℕ` (defaulting to `0` if disjoint). -/
def chooseDenPos {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) (rem : Multiset ℕ) : ℕ :=
  ((Finset.Icc 1 (multSum k' + 1)).filter fun y ↦ gDenLabel k' g h w y ∈ rem).sup id

/-- Explicit unfolding of `chooseDenPos`. -/
theorem chooseDenPos_def {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) (rem : Multiset ℕ) :
    chooseDenPos k' g h w rem =
      ((Finset.Icc 1 (multSum k' + 1)).filter fun y ↦ gDenLabel k' g h w y ∈ rem).sup id := rfl

/-- Single step `(w, rem) ↦ (denPhi k' g h w c, rem.erase c)` of $\Phi^{\mathrm{den}}_{g, h}$. -/
def phiDenStep {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ)
    (st : List ℕ × Multiset ℕ) : List ℕ × Multiset ℕ :=
  let y := chooseDenPos k' g h st.1 st.2
  let c := gDenLabel k' g h st.1 y
  (denPhi k' g h st.1 c, st.2.erase c)

/-- Explicit unfolding of `phiDenStep`. -/
theorem phiDenStep_def {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (st : List ℕ × Multiset ℕ) :
    phiDenStep k' g h st =
      let y := chooseDenPos k' g h st.1 st.2
      let c := gDenLabel k' g h st.1 y
      (denPhi k' g h st.1 c, st.2.erase c) := rfl

/-- State `(w^{(b)}, \lambda^{(b)})` after `b` iterations of `phiDenStep` from `(w, rem)`. -/
def phiDenState {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h b : ℕ) (w : List ℕ)
    (rem : Multiset ℕ) : List ℕ × Multiset ℕ :=
  (phiDenStep k' g h)^[b] (w, rem)

/-- Explicit unfolding of `phiDenState`. -/
theorem phiDenState_def {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h b : ℕ) (w : List ℕ) (rem : Multiset ℕ) :
    phiDenState k' g h b w rem = (phiDenStep k' g h)^[b] (w, rem) := rfl

/-- Word $w^{(b)}$ at step `b` of $\Phi^{\mathrm{den}}_{g, h}$. -/
def phiDenWord {n₀ a : ℕ} (k' : Fin n₀ → ℕ) (g h b : ℕ) (w : List ℕ) (lam : Fin a → ℕ) : List ℕ :=
  (phiDenState k' g h b w (List.ofFn lam : Multiset ℕ)).1

/-- Explicit unfolding of `phiDenWord`. -/
theorem phiDenWord_def {n₀ a : ℕ} (k' : Fin n₀ → ℕ) (g h b : ℕ) (w : List ℕ) (lam : Fin a → ℕ) :
    phiDenWord k' g h b w lam = (phiDenState k' g h b w (List.ofFn lam : Multiset ℕ)).1 := rfl

/-- Remaining label multiset $\lambda^{(b)}$ at step `b` of $\Phi^{\mathrm{den}}_{g, h}$. -/
def phiDenRem {n₀ a : ℕ} (k' : Fin n₀ → ℕ) (g h b : ℕ) (w : List ℕ)
    (lam : Fin a → ℕ) : Multiset ℕ :=
  (phiDenState k' g h b w (List.ofFn lam : Multiset ℕ)).2

/-- Explicit unfolding of `phiDenRem`. -/
theorem phiDenRem_def {n₀ a : ℕ} (k' : Fin n₀ → ℕ) (g h b : ℕ) (w : List ℕ) (lam : Fin a → ℕ) :
    phiDenRem k' g h b w lam = (phiDenState k' g h b w (List.ofFn lam : Multiset ℕ)).2 := rfl

/-- Selected space index $y_b$ at step `b` of $\Phi^{\mathrm{den}}_{g, h}$. -/
def phiDenY {n₀ a : ℕ} (k' : Fin n₀ → ℕ) (g h b : ℕ) (w : List ℕ) (lam : Fin a → ℕ) : ℕ :=
  chooseDenPos k' g h (phiDenWord k' g h b w lam) (phiDenRem k' g h b w lam)

/-- Explicit unfolding of `phiDenY`. -/
theorem phiDenY_def {n₀ a : ℕ} (k' : Fin n₀ → ℕ) (g h b : ℕ) (w : List ℕ) (lam : Fin a → ℕ) :
    phiDenY k' g h b w lam =
      chooseDenPos k' g h (phiDenWord k' g h b w lam) (phiDenRem k' g h b w lam) := rfl

/-- Selected label $a^{(b)}_{y_b}$ at step `b` of $\Phi^{\mathrm{den}}_{g, h}$. -/
def phiDenChosenLabel {n₀ a : ℕ} (k' : Fin n₀ → ℕ) (g h b : ℕ) (w : List ℕ) (lam : Fin a → ℕ) : ℕ :=
  gDenLabel k' g h (phiDenWord k' g h b w lam) (phiDenY k' g h b w lam)

/-- Explicit unfolding of `phiDenChosenLabel`. -/
theorem phiDenChosenLabel_def {n₀ a : ℕ} (k' : Fin n₀ → ℕ) (g h b : ℕ) (w : List ℕ)
    (lam : Fin a → ℕ) :
    phiDenChosenLabel k' g h b w lam =
      gDenLabel k' g h (phiDenWord k' g h b w lam) (phiDenY k' g h b w lam) := rfl

/-- Forward insertion map $\Phi^{\mathrm{den}}_{g, h}$ inserting `a` copies of `n₀ + 1` into `w`. -/
def phiDen {n₀ a : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) (lam : Fin a → ℕ) : List ℕ :=
  phiDenWord k' g h a w lam

/-- Explicit unfolding of `phiDen`. -/
theorem phiDen_def {n₀ a : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) (lam : Fin a → ℕ) :
    phiDen k' g h w lam = phiDenWord k' g h a w lam := rfl

/-- Initial word $w^{(0)} = w$ of $\Phi^{\mathrm{den}}_{g, h}$. -/
theorem phiDenWord_zero {n₀ a : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) (lam : Fin a → ℕ) :
    phiDenWord k' g h 0 w lam = w := rfl

/-- Initial remaining label multiset $\lambda^{(0)}$ of $\Phi^{\mathrm{den}}_{g, h}$. -/
theorem phiDenRem_zero {n₀ a : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (w : List ℕ) (lam : Fin a → ℕ) :
    phiDenRem k' g h 0 w lam = (List.ofFn lam : Multiset ℕ) := rfl

/-- One-step recurrence for `phiDenState`. -/
theorem phiDenState_succ {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h b : ℕ) (w : List ℕ) (rem : Multiset ℕ) :
    phiDenState k' g h (b + 1) w rem = phiDenStep k' g h (phiDenState k' g h b w rem) :=
  Function.iterate_succ_apply' (phiDenStep k' g h) b (w, rem)

/-- One-step word recurrence $w^{(b + 1)} = \phi_{n, g, h}(w^{(b)}, a^{(b)}_{y_b})$. -/
theorem phiDenWord_succ {n₀ a : ℕ} (k' : Fin n₀ → ℕ) (g h b : ℕ) (w : List ℕ) (lam : Fin a → ℕ) :
    phiDenWord k' g h (b + 1) w lam =
      denPhi k' g h (phiDenWord k' g h b w lam) (phiDenChosenLabel k' g h b w lam) := by
  simp only [phiDenWord, phiDenChosenLabel, phiDenY, phiDenRem, phiDenState_succ, phiDenStep]

/-- One-step remainder recurrence $\lambda^{(b + 1)} = \lambda^{(b)} \setminus \{a^{(b)}_{y_b}\}$.
-/
theorem phiDenRem_succ {n₀ a : ℕ} (k' : Fin n₀ → ℕ) (g h b : ℕ) (w : List ℕ) (lam : Fin a → ℕ) :
    phiDenRem k' g h (b + 1) w lam =
      (phiDenRem k' g h b w lam).erase (phiDenChosenLabel k' g h b w lam) := by
  simp only [phiDenRem, phiDenChosenLabel, phiDenY, phiDenWord, phiDenState_succ, phiDenStep]

/-- Injectivity of `gDenLabel k' g h w` on `Finset.Icc 1 (multSum k' + 1)` when `1 ≤ g` and
`w ∈ multiPerms (Fin.snoc k' b)`. -/
theorem injOn_gDenLabel_Icc {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h : ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) :
    Set.InjOn (gDenLabel k' g h w) (Finset.Icc 1 (multSum k' + 1) : Set ℕ) := by
  intro r₁ hr₁ r₂ hr₂ heq
  obtain ⟨h1₁, h2₁⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hr₁)
  obtain ⟨h1₂, h2₂⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hr₂)
  have hs := congrArg (gDenSpaceOfLabel k' g h w) heq
  rwa [gDenSpaceOfLabel_gDenLabel hg hw h1₁ h2₁, gDenSpaceOfLabel_gDenLabel hg hw h1₂ h2₂] at hs

/-- Surjectivity of `gDenLabel k' g h w` from `Finset.Icc 1 (multSum k' + 1)` onto
`Finset.Iic (multSum k')` when `1 ≤ g` and `w ∈ multiPerms (Fin.snoc k' b)`. -/
theorem image_Icc_gDenLabel {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h : ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) :
    (Finset.Icc 1 (multSum k' + 1)).image (gDenLabel k' g h w) = Finset.Iic (multSum k') := by
  rw [← image_univ_gDenLabelTuple (g := g) (h := h) hg hw]; ext c
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_univ, true_and, gDenLabelTuple_apply]
  exact ⟨fun ⟨r, ⟨hr1, hr2⟩, hr⟩ ↦ ⟨⟨r - 1, by omega⟩, by dsimp; rwa [Nat.sub_add_cancel hr1]⟩,
    fun ⟨pos, hpos⟩ ↦ ⟨pos.1 + 1, ⟨Nat.succ_pos _, pos.isLt⟩, hpos⟩⟩

private lemma mem_chooseDenPos_of_sub {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h : ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) {rem : Multiset ℕ}
    (hne : rem ≠ 0) (hsub : ∀ x ∈ rem, x ∈ Finset.Iic (multSum k')) :
    chooseDenPos k' g h w rem ∈ Finset.Icc 1 (multSum k' + 1) ∧
      gDenLabel k' g h w (chooseDenPos k' g h w rem) ∈ rem ∧
      ∀ r ∈ Finset.Icc 1 (multSum k' + 1), gDenLabel k' g h w r ∈ rem →
        r ≤ chooseDenPos k' g h w rem := by
  let S := (Finset.Icc 1 (multSum k' + 1)).filter fun y ↦ gDenLabel k' g h w y ∈ rem
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have hx_img : x ∈ (Finset.Icc 1 (multSum k' + 1)).image (gDenLabel k' g h w) := by
    rw [image_Icc_gDenLabel hg hw]; exact hsub x hx
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hx_img
  obtain ⟨y₁, hy₁, hsup⟩ := Finset.exists_mem_eq_sup S ⟨y₀, Finset.mem_filter.mpr ⟨hy₀, hx⟩⟩ id
  have hcho : chooseDenPos k' g h w rem = y₁ := by rw [chooseDenPos_def]; exact hsup
  obtain ⟨hy₁_Icc, hy₁_mem⟩ := Finset.mem_filter.mp hy₁
  refine ⟨hcho ▸ hy₁_Icc, hcho ▸ hy₁_mem, fun r hr hrm ↦ ?_⟩
  rw [chooseDenPos_def]; exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hr, hrm⟩)

private lemma mem_phiDenRem_subset_initial {n₀ a : ℕ} (k' : Fin n₀ → ℕ) (g h b : ℕ)
    (w : List ℕ) (lam : Fin a → ℕ) :
    ∀ x ∈ phiDenRem k' g h b w lam, x ∈ (List.ofFn lam : Multiset ℕ) := by
  induction b with
  | zero => intro x hx; exact hx
  | succ b ih => intro x hx; rw [phiDenRem_succ] at hx; exact ih x (Multiset.mem_of_mem_erase hx)

/-- Every entry remaining in `phiDenRem` when `lam ∈ boundedPartitions a (multSum k')` lies in
`Finset.Iic (multSum k')`. -/
theorem phiDenRem_le_of_mem_boundedPartitions {n₀ a : ℕ} {k' : Fin n₀ → ℕ} {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) (g h b : ℕ) (w : List ℕ) :
    ∀ x ∈ phiDenRem k' g h b w lam, x ∈ Finset.Iic (multSum k') := fun x hx ↦ by
  have hx0 := mem_phiDenRem_subset_initial k' g h b w lam x hx
  simp only [Multiset.mem_coe, List.mem_ofFn] at hx0; obtain ⟨i, rfl⟩ := hx0
  exact Finset.mem_Iic.mpr ((mem_boundedPartitions_iff.mp hlam).2 i)

/-- Membership and remainder-cardinality invariant along $\Phi^{\mathrm{den}}_{g, h}$: for `b ≤ a`,
`w^{(b)} ∈ multiPerms (Fin.snoc k' b)` and `|\lambda^{(b)}| = a - b`. -/
theorem phiDenWord_mem_and_card_rem {n₀ a g h : ℕ} {k' : Fin n₀ → ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) :
    ∀ b, b ≤ a →
      phiDenWord k' g h b w lam ∈ multiPerms (Fin.snoc k' b) ∧
      (phiDenRem k' g h b w lam).card = a - b := by
  intro b; induction b with
  | zero =>
    intro _; refine ⟨?_, by simp [phiDenRem_zero]⟩
    rw [phiDenWord_zero, multiPerms_snoc_zero]; exact hw
  | succ b ih =>
    intro hb; obtain ⟨hw_b, hcard_b⟩ := ih (by omega)
    have hne : phiDenRem k' g h b w lam ≠ 0 := by
      intro heq; rw [heq, Multiset.card_zero] at hcard_b; omega
    have hsub := phiDenRem_le_of_mem_boundedPartitions hlam g h b w
    obtain ⟨_, hmem, _⟩ := mem_chooseDenPos_of_sub (h := h) hg hw_b hne hsub
    rw [← phiDenY_def, ← phiDenChosenLabel_def] at hmem
    have hc_le : phiDenChosenLabel k' g h b w lam ≤ multSum k' := Finset.mem_Iic.mp (hsub _ hmem)
    refine ⟨by rw [phiDenWord_succ]; exact denPhi_mem_multiPerms hg hw_b hc_le, ?_⟩
    rw [phiDenRem_succ]
    have hcard_er :
        ((phiDenRem k' g h b w lam).erase (phiDenChosenLabel k' g h b w lam)).card + 1 =
          (phiDenRem k' g h b w lam).card := by
      rw [Multiset.card_erase_of_mem hmem, Nat.pred_eq_sub_one]
      exact Nat.sub_add_cancel (Multiset.card_pos_iff_exists_mem.mpr ⟨_, hmem⟩)
    omega

/-- Multipermutation membership of intermediate words $w^{(b)}$ for `b ≤ a`. -/
theorem phiDenWord_mem_multiPerms {n₀ a g h : ℕ} {k' : Fin n₀ → ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) {b : ℕ} (hb : b ≤ a) :
    phiDenWord k' g h b w lam ∈ multiPerms (Fin.snoc k' b) :=
  (phiDenWord_mem_and_card_rem hg hw hlam b hb).1

/-- Multipermutation membership of the final image $\Phi^{\mathrm{den}}_{g, h}(w, \lambda)$. -/
theorem phiDen_mem_multiPerms {n₀ a g h : ℕ} {k' : Fin n₀ → ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) :
    phiDen k' g h w lam ∈ multiPerms (Fin.snoc k' a) :=
  phiDenWord_mem_multiPerms hg hw hlam le_rfl

private lemma phiDen_choose_props {n₀ a g h : ℕ} {k' : Fin n₀ → ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) {b : ℕ} (hb : b < a) :
    phiDenY k' g h b w lam ∈ Finset.Icc 1 (multSum k' + 1) ∧
      phiDenChosenLabel k' g h b w lam ∈ phiDenRem k' g h b w lam ∧
      ∀ r ∈ Finset.Icc 1 (multSum k' + 1),
        gDenLabel k' g h (phiDenWord k' g h b w lam) r ∈ phiDenRem k' g h b w lam →
          r ≤ phiDenY k' g h b w lam := by
  obtain ⟨hw_b, hcard_b⟩ := phiDenWord_mem_and_card_rem (h := h) hg hw hlam b hb.le
  have hne : phiDenRem k' g h b w lam ≠ 0 := by
    intro heq; rw [heq, Multiset.card_zero] at hcard_b; omega
  exact mem_chooseDenPos_of_sub hg hw_b hne (phiDenRem_le_of_mem_boundedPartitions hlam g h b w)

/-- Every selected space index $y_b$ (`b < a`) lies in `[1, m' + 1]`. -/
theorem phiDenY_bounds {n₀ a g h : ℕ} {k' : Fin n₀ → ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) {b : ℕ} (hb : b < a) :
    1 ≤ phiDenY k' g h b w lam ∧ phiDenY k' g h b w lam ≤ multSum k' + 1 :=
  Finset.mem_Icc.mp (phiDen_choose_props hg hw hlam hb).1

/-- At every step `b < a`, the chosen label $a^{(b)}_{y_b}$ belongs to $\lambda^{(b)}$. -/
theorem phiDenChosenLabel_mem_rem {n₀ a g h : ℕ} {k' : Fin n₀ → ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) {b : ℕ} (hb : b < a) :
    phiDenChosenLabel k' g h b w lam ∈ phiDenRem k' g h b w lam :=
  (phiDen_choose_props hg hw hlam hb).2.1

/-- At every step `b < a`, the chosen label satisfies $a^{(b)}_{y_b} \le m'$. -/
theorem phiDenChosenLabel_le_multSum {n₀ a g h : ℕ} {k' : Fin n₀ → ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) {b : ℕ} (hb : b < a) :
    phiDenChosenLabel k' g h b w lam ≤ multSum k' :=
  Finset.mem_Iic.mp (phiDenRem_le_of_mem_boundedPartitions hlam g h b w _
    (phiDenChosenLabel_mem_rem hg hw hlam hb))

/-- Maximality of $y_b$: any space `1 ≤ r ≤ m' + 1` whose label belongs to $\lambda^{(b)}$
satisfies `r ≤ y_b`. -/
theorem phiDenY_ge_of_mem_rem {n₀ a g h : ℕ} {k' : Fin n₀ → ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) {b : ℕ} (hb : b < a) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ multSum k' + 1)
    (hmem : gDenLabel k' g h (phiDenWord k' g h b w lam) r ∈ phiDenRem k' g h b w lam) :
    r ≤ phiDenY k' g h b w lam :=
  (phiDen_choose_props hg hw hlam hb).2.2 r (Finset.mem_Icc.mpr ⟨hr1, hr2⟩) hmem

/-- Inverse-space recovery: for `b < a`, `gDenSpaceOfLabel` of `phiDenChosenLabel` equals
`phiDenY`. -/
theorem gDenSpaceOfLabel_phiDenChosenLabel {n₀ a g h : ℕ} {k' : Fin n₀ → ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) {b : ℕ} (hb : b < a) :
    gDenSpaceOfLabel k' g h (phiDenWord k' g h b w lam)
      (phiDenChosenLabel k' g h b w lam) = phiDenY k' g h b w lam := by
  have hwb := phiDenWord_mem_multiPerms (h := h) hg hw hlam hb.le
  have hyb := phiDenY_bounds (h := h) hg hw hlam hb
  rw [phiDenChosenLabel_def]; exact gDenSpaceOfLabel_gDenLabel hg hwb hyb.1 hyb.2

/-- Across all `a` steps, the list of chosen labels
$(a^{(0)}_{y_0}, \dots, a^{(a - 1)}_{y_{a - 1}})$ is a permutation of `List.ofFn lam`. -/
theorem perm_map_phiDenChosenLabel_ofFn {n₀ a g h : ℕ} {k' : Fin n₀ → ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) :
    ((List.finRange a).map fun i : Fin a ↦
      phiDenChosenLabel k' g h i.1 w lam).Perm (List.ofFn lam) := by
  let lbl : ℕ → ℕ := fun b ↦ phiDenChosenLabel k' g h b w lam
  have hrem : ∀ b, b ≤ a →
      phiDenRem k' g h b w lam + ((List.finRange b).map fun i : Fin b ↦ lbl i.1 : List ℕ) =
        (List.ofFn lam : Multiset ℕ) := by
    intro b; induction b with
    | zero => intro _; simp [phiDenRem_zero]
    | succ b ih =>
      intro hb
      have hmem := phiDenChosenLabel_mem_rem (h := h) hg hw hlam (by omega : b < a)
      have hcons : lbl b ::ₘ phiDenRem k' g h (b + 1) w lam = phiDenRem k' g h b w lam := by
        change phiDenChosenLabel k' g h b w lam ::ₘ phiDenRem k' g h (b + 1) w lam = _
        rw [phiDenRem_succ]; exact Multiset.cons_erase hmem
      have htail : (((List.finRange (b + 1)).map fun i : Fin (b + 1) ↦ lbl i.1 : List ℕ) :
          Multiset ℕ) = lbl b ::ₘ
            (((List.finRange b).map fun i : Fin b ↦ lbl i.1 : List ℕ) : Multiset ℕ) := by
        rw [List.finRange_succ_last, List.map_append, List.map_singleton]
        simp only [Fin.val_last, Fin.val_castSucc, List.map_map, Function.comp_def,
          ← Multiset.coe_add, Multiset.coe_singleton]
        rw [add_comm, Multiset.singleton_add]
      have hrearr : phiDenRem k' g h (b + 1) w lam +
          (lbl b ::ₘ (((List.finRange b).map fun i : Fin b ↦ lbl i.1 : List ℕ) : Multiset ℕ)) =
          (lbl b ::ₘ phiDenRem k' g h (b + 1) w lam) +
            (((List.finRange b).map fun i : Fin b ↦ lbl i.1 : List ℕ) : Multiset ℕ) := by
        rw [Multiset.cons_add, add_comm (phiDenRem k' g h (b + 1) w lam), Multiset.cons_add]
        exact congrArg _ (add_comm _ _)
      rw [htail, hrearr, hcons]; exact ih (by omega)
  have hrem_a : phiDenRem k' g h a w lam = 0 := by
    rw [← Multiset.card_eq_zero]
    exact (phiDenWord_mem_and_card_rem (h := h) hg hw hlam a le_rfl).2.trans (Nat.sub_self a)
  rw [← Multiset.coe_eq_coe]; simpa [hrem_a] using hrem a le_rfl

end PhiDenAlgorithm

/-! ### 2. Worked Four-Step Insertion Table on `w = 3224143121` -/

section WorkedExample

private lemma chooseDenPos_of_tuple_eq {n₀ : ℕ} {k' : Fin n₀ → ℕ} {g h m' : ℕ}
    (hm' : multSum k' = m') {w T L : List ℕ} {y : ℕ}
    (hT : List.ofFn (gDenLabelTuple k' g h w) = T)
    (hy1 : 1 ≤ y) (hy2 : y ≤ m' + 1) (hmem : T.getD (y - 1) 0 ∈ L)
    (hmax : ∀ i : Fin (m' + 1), T.getD i.1 0 ∈ L → i.1 + 1 ≤ y) :
    chooseDenPos k' g h w (L : Multiset ℕ) = y := by
  have hget (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ m' + 1) :
      gDenLabel k' g h w r = T.getD (r - 1) 0 := by
    have hr_lt : r - 1 < (List.ofFn (gDenLabelTuple k' g h w)).length := by
      rw [List.length_ofFn, hm']; omega
    rw [← hT, List.getD_eq_getElem _ 0 hr_lt, List.getElem_ofFn, gDenLabelTuple_apply]
    congr 1; dsimp; omega
  rw [chooseDenPos_def]
  refine le_antisymm (Finset.sup_le fun r hr ↦ ?_)
    (Finset.le_sup (f := id) (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hy1, hm' ▸ hy2⟩, Multiset.mem_coe.mpr (hget y hy1 hy2 ▸ hmem)⟩))
  obtain ⟨hrI, hrm⟩ := Finset.mem_filter.mp hr
  obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hrI
  have hr2' : r ≤ m' + 1 := hm' ▸ hr2
  have h := hmax ⟨r - 1, by omega⟩ (by simpa [hget r hr1 hr2'] using Multiset.mem_coe.mp hrm)
  dsimp only [id_eq] at h ⊢; omega

private lemma ofFn_gDenLabelTuple_eq_of_excp {n₀ : ℕ} {k' : Fin n₀ → ℕ} {g h m' γ : ℕ} (sc : ℕ)
    (hm' : multSum k' = m') (hγ : gammaSum (Fin.snoc k' 0) g = γ)
    {w : List ℕ} {S : Finset ℕ} (hS : gExcpSet g h w = S) (hsc : S.card = sc)
    {T : List ℕ} (hTlen : T.length = m' + 1)
    (heval : ∀ idx : Fin (m' + 1),
      (if m' - γ < idx.1 + 1 then m' + 1 - (idx.1 + 1)
        else if idx.1 + 1 ∈ S then γ + 1 + (S.filter (idx.1 + 1 < ·)).card
        else γ + sc + 1 + (Finset.Ico 1 (idx.1 + 1) \ S).card) = T[idx.1]'(by omega)) :
    List.ofFn (gDenLabelTuple k' g h w) = T :=
  List.ext_getElem (by rw [List.length_ofFn, hm', hTlen]) fun i hi _ ↦ by
    have hi' : i < m' + 1 := by simpa [List.length_ofFn, hm'] using hi
    have hpos : 1 ≤ i + 1 := Nat.succ_pos _
    rw [List.getElem_ofFn, gDenLabelTuple_apply, gDenLabel_def]
    simp only [hm', hγ, hS, hsc, hpos, ite_true]
    exact heval ⟨i, hi'⟩

private lemma gDenLabel_eq_getD_of_tuple {n₀ : ℕ} {k' : Fin n₀ → ℕ} {g h m' : ℕ}
    (hm' : multSum k' = m') {w T : List ℕ}
    (hT : List.ofFn (gDenLabelTuple k' g h w) = T) {y : ℕ} (hy1 : 1 ≤ y) (hy2 : y ≤ m' + 1) :
    gDenLabel k' g h w y = T.getD (y - 1) 0 := by
  have hy_lt : y - 1 < (List.ofFn (gDenLabelTuple k' g h w)).length := by
    rw [List.length_ofFn, hm']; omega
  rw [← hT, List.getD_eq_getElem _ 0 hy_lt, List.getElem_ofFn, gDenLabelTuple_apply]
  congr 1; dsimp; omega

private lemma gExcpSet_eq_of_list_ex (g h : ℕ) {w u : List ℕ} (hu : w.lexNormalForm = u)
    (hlen : w.length = u.length) (L : List ℕ)
    (hL : (((List.finRange w.length).filter fun idx ↦
      decide (u[idx.1]'(hlen ▸ idx.2) + g ≤ w[idx.1] ∧ h ≤ w[idx.1])).map
      fun idx ↦ idx.1 + 1) = L) :
    gExcpSet g h w = L.toFinset := by
  ext x; rw [gExcpSet_def, ← hL, List.mem_toFinset, List.mem_map]
  simp only [Finset.mem_image, mem_gExcpFinSet_iff, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  refine exists_congr fun idx ↦ ?_; rw [List.getElem_of_eq hu]

private lemma denPhiStopIdx_eq_of_lists {n₀ g h y : ℕ} {w u L : List ℕ}
    (hi : denPhiExcpFrom g h w y = L) (hu : w.lexNormalForm = u) :
    denPhiStopIdx n₀ g h w y =
      match (List.finRange L.length).find? (fun z ↦
          let xNext :=
            if _ : z.1 + 1 < L.length then u.getD (L[z.1 + 1] - 1) (n₀ + 1) else n₀ + 1
          w.getD (L[z.1] - 1) 0 < xNext + g) with
      | some z => z.1 | none => L.length - 1 := by
  rw [denPhiStopIdx_def]; dsimp only
  have h1 : ∀ u0 : List ℕ, u0 = u → ∀ L0 : List ℕ, L0 = L →
      (match (List.finRange L0.length).find? (fun z ↦
          let xNext :=
            if h1 : z.1 + 1 < L0.length then u0.getD (L0[z.1 + 1] - 1) (n₀ + 1) else n₀ + 1
          w.getD (L0[z.1] - 1) 0 < xNext + g) with
      | some z => z.1 | none => L0.length - 1) =
      (match (List.finRange L.length).find? (fun z ↦
          let xNext :=
            if h1 : z.1 + 1 < L.length then u.getD (L[z.1 + 1] - 1) (n₀ + 1) else n₀ + 1
          w.getD (L[z.1] - 1) 0 < xNext + g) with
      | some z => z.1 | none => L.length - 1) := by
    rintro _ rfl _ rfl; rfl
  exact h1 _ hu _ hi

private lemma eval_ex_step (sc y c : ℕ) (u L_S : List ℕ) (S : Finset ℕ) (T : List ℕ)
    {b : ℕ} {wb rem_b w0 : List ℕ} {lam : Fin 4 → ℕ}
    (hm' : multSum (![3, 3, 2, 2] : Fin 4 → ℕ) = 10)
    (hγ : gammaSum (Fin.snoc (![3, 3, 2, 2] : Fin 4 → ℕ) 0) 2 = 2)
    (hwb : phiDenWord (![3, 3, 2, 2] : Fin 4 → ℕ) 2 3 b w0 lam = wb)
    (hrb : phiDenRem (![3, 3, 2, 2] : Fin 4 → ℕ) 2 3 b w0 lam = (rem_b : Multiset ℕ))
    (hw_mem : wb ∈ multiPerms (Fin.snoc (![3, 3, 2, 2] : Fin 4 → ℕ) b))
    (hsw : sortedWord (Fin.snoc (![3, 3, 2, 2] : Fin 4 → ℕ) b) = u) (hlen : wb.length = u.length)
    (hLS : (((List.finRange wb.length).filter fun idx ↦
      decide (u[idx.1]'(hlen ▸ idx.2) + 2 ≤ wb[idx.1] ∧ 3 ≤ wb[idx.1])).map
      fun idx ↦ idx.1 + 1) = L_S)
    (hS_eq : L_S.toFinset = S) (hsc : S.card = sc) (hTlen : T.length = 11)
    (heval : ∀ idx : Fin 11,
      (if 10 - 2 < idx.1 + 1 then 10 + 1 - (idx.1 + 1)
        else if idx.1 + 1 ∈ S then 2 + 1 + (S.filter (idx.1 + 1 < ·)).card
        else 2 + sc + 1 + (Finset.Ico 1 (idx.1 + 1) \ S).card) = T[idx.1]'(by omega))
    (hy1 : 1 ≤ y) (hy2 : y ≤ 11) (hmem : T.getD (y - 1) 0 ∈ rem_b)
    (hmax : ∀ i : Fin 11, T.getD i.1 0 ∈ rem_b → i.1 + 1 ≤ y) (hc : T.getD (y - 1) 0 = c) :
    let k' : Fin 4 → ℕ := ![3, 3, 2, 2]
    wb.lexNormalForm = u ∧ gExcpSet 2 3 wb = S ∧
      List.ofFn (gDenLabelTuple k' 2 3 (phiDenWord k' 2 3 b w0 lam)) = T ∧
      phiDenY k' 2 3 b w0 lam = y ∧ phiDenChosenLabel k' 2 3 b w0 lam = c ∧
      gDenSpaceOfLabel k' 2 3 wb c = y := by
  dsimp only
  let k' : Fin 4 → ℕ := ![3, 3, 2, 2]
  have hlex : wb.lexNormalForm = u := (lexNormalForm_of_mem_multiPerms hw_mem).trans hsw
  have hS : gExcpSet 2 3 wb = S := (gExcpSet_eq_of_list_ex 2 3 hlex hlen L_S hLS).trans hS_eq
  have hT : List.ofFn (gDenLabelTuple k' 2 3 wb) = T :=
    ofFn_gDenLabelTuple_eq_of_excp sc hm' hγ hS hsc hTlen heval
  have hy_eq : phiDenY k' 2 3 b w0 lam = y := by
    rw [phiDenY_def, hwb, hrb]; exact chooseDenPos_of_tuple_eq hm' hT hy1 hy2 hmem hmax
  have hc_lbl : gDenLabel k' 2 3 wb y = c := (gDenLabel_eq_getD_of_tuple hm' hT hy1 hy2).trans hc
  have hc_eq : phiDenChosenLabel k' 2 3 b w0 lam = c := by
    rw [phiDenChosenLabel_def, hwb, hy_eq, hc_lbl]
  have hsp : gDenSpaceOfLabel k' 2 3 wb c = y := by
    rw [← hc_lbl]; exact gDenSpaceOfLabel_gDenLabel (by decide) hw_mem hy1 (hm'.symm ▸ hy2)
  exact ⟨hlex, hS, hwb.symm ▸ hT, hy_eq, hc_eq, hsp⟩

private lemma example_phiDen_init :
    ([3, 2, 2, 4, 1, 4, 3, 1, 2, 1] : List ℕ) ∈ multiPerms (![3, 3, 2, 2] : Fin 4 → ℕ) ∧
      (![9, 9, 5, 4] : Fin 4 → ℕ) ∈
        boundedPartitions 4 (multSum (![3, 3, 2, 2] : Fin 4 → ℕ)) ∧
      multSum (![3, 3, 2, 2] : Fin 4 → ℕ) = 10 ∧
      gammaSum (Fin.snoc (![3, 3, 2, 2] : Fin 4 → ℕ) 0) 2 = 2 := by
  have hw : [3, 2, 2, 4, 1, 4, 3, 1, 2, 1] ∈ multiPerms (![3, 3, 2, 2] : Fin 4 → ℕ) :=
    mem_multiPerms_iff_count.mpr ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hm' : multSum (![3, 3, 2, 2] : Fin 4 → ℕ) = 10 := by
    rw [multSum_def, Fin.sum_univ_def]; decide
  have hgam : gammaSum (Fin.snoc (![3, 3, 2, 2] : Fin 4 → ℕ) 0) 2 = 2 := by
    rw [gammaSum_snoc, Finset.sum_filter, Fin.sum_univ_def]; decide
  have hlam : (![9, 9, 5, 4] : Fin 4 → ℕ) ∈
      boundedPartitions 4 (multSum (![3, 3, 2, 2] : Fin 4 → ℕ)) := by
    rw [mem_boundedPartitions_iff, hm']
    exact ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide,
      fun i ↦ by fin_cases i <;> decide⟩
  exact ⟨hw, hlam, hm', hgam⟩

private lemma example_phiDen_step0 :
    let k' : Fin 4 → ℕ := ![3, 3, 2, 2]
    let w : List ℕ := [3, 2, 2, 4, 1, 4, 3, 1, 2, 1]
    let lam : Fin 4 → ℕ := ![9, 9, 5, 4]
    List.ofFn (gDenLabelTuple k' 2 3 (phiDenWord k' 2 3 0 w lam)) =
        [5, 6, 7, 4, 8, 3, 9, 10, 2, 1, 0] ∧
      phiDenY k' 2 3 0 w lam = 7 ∧ phiDenChosenLabel k' 2 3 0 w lam = 9 ∧
      phiDenWord k' 2 3 1 w lam = [3, 2, 2, 4, 1, 4, 5, 3, 1, 2, 1] ∧
      phiDenRem k' 2 3 1 w lam = ([9, 5, 4] : List ℕ) := by
  dsimp only; obtain ⟨hw, _, hm', hgam⟩ := example_phiDen_init
  have hw0 : [3, 2, 2, 4, 1, 4, 3, 1, 2, 1] ∈
      multiPerms (Fin.snoc (![3, 3, 2, 2] : Fin 4 → ℕ) 0) := by rwa [multiPerms_snoc_zero]
  have h0r : phiDenRem (![3, 3, 2, 2] : Fin 4 → ℕ) 2 3 0 [3, 2, 2, 4, 1, 4, 3, 1, 2, 1]
      (![9, 9, 5, 4] : Fin 4 → ℕ) = ([9, 9, 5, 4] : List ℕ) := by decide
  obtain ⟨_, h0S, h0T, h0y, h0c, hsp⟩ := eval_ex_step 3 7 9
    [1, 1, 1, 2, 2, 2, 3, 3, 4, 4] [1, 4, 6] {1, 4, 6} [5, 6, 7, 4, 8, 3, 9, 10, 2, 1, 0]
    hm' hgam rfl h0r hw0 (by rw [sortedWord_def]; decide) rfl (by decide) (by decide) (by decide)
    rfl (fun idx ↦ by fin_cases idx <;> decide) (by decide) (by decide) (by decide)
    (fun i hi ↦ by fin_cases i <;> revert hi <;> decide) rfl
  change gExcpSet 2 3 [3, 2, 2, 4, 1, 4, 3, 1, 2, 1] = _ at h0S
  change gDenSpaceOfLabel (![3, 3, 2, 2] : Fin 4 → ℕ) 2 3
    [3, 2, 2, 4, 1, 4, 3, 1, 2, 1] 9 = 7 at hsp
  have hnotS : gDenSpaceOfLabel (![3, 3, 2, 2] : Fin 4 → ℕ) 2 3
      [3, 2, 2, 4, 1, 4, 3, 1, 2, 1] 9 ∉ gExcpSet 2 3 [3, 2, 2, 4, 1, 4, 3, 1, 2, 1] := by
    rw [hsp, h0S]; decide
  have hjList : denPhiNexcpFrom 2 3 [3, 2, 2, 4, 1, 4, 3, 1, 2, 1] 8 = [8, 9, 10] := by
    rw [denPhiNexcpFrom_def, h0S]; decide
  refine ⟨h0T, h0y, h0c, ?_, by rw [phiDenRem_succ, h0r, h0c]; rfl⟩
  rw [phiDenWord_succ, phiDenWord_zero, h0c,
    denPhi_of_notMem_gExcpSet (![3, 3, 2, 2] : Fin 4 → ℕ) 2 3 _ (by decide) hnotS]
  dsimp only; rw [hsp, hjList]; decide

private lemma example_phiDen_step1 {w : List ℕ} {lam : Fin 4 → ℕ}
    (h1w : phiDenWord (![3, 3, 2, 2] : Fin 4 → ℕ) 2 3 1 w lam =
      [3, 2, 2, 4, 1, 4, 5, 3, 1, 2, 1])
    (h1r : phiDenRem (![3, 3, 2, 2] : Fin 4 → ℕ) 2 3 1 w lam = ([9, 5, 4] : List ℕ)) :
    let k' : Fin 4 → ℕ := ![3, 3, 2, 2]
    List.ofFn (gDenLabelTuple k' 2 3 (phiDenWord k' 2 3 1 w lam)) =
        [6, 7, 8, 5, 9, 4, 3, 10, 2, 1, 0] ∧
      phiDenY k' 2 3 1 w lam = 6 ∧ phiDenChosenLabel k' 2 3 1 w lam = 4 ∧
      phiDenWord k' 2 3 2 w lam = [3, 2, 2, 4, 1, 5, 5, 4, 3, 1, 2, 1] ∧
      phiDenRem k' 2 3 2 w lam = ([9, 5] : List ℕ) := by
  dsimp only; obtain ⟨_, _, hm', hgam⟩ := example_phiDen_init
  have hw1 : [3, 2, 2, 4, 1, 4, 5, 3, 1, 2, 1] ∈
      multiPerms (Fin.snoc (![3, 3, 2, 2] : Fin 4 → ℕ) 1) :=
    mem_multiPerms_iff_count.mpr ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  obtain ⟨hlex1, h1S, h1T, h1y, h1c, hsp⟩ := eval_ex_step 4 6 4
    [1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 5] [1, 4, 6, 7] {1, 4, 6, 7} [6, 7, 8, 5, 9, 4, 3, 10, 2, 1, 0]
    hm' hgam h1w h1r hw1 (by rw [sortedWord_def]; decide) rfl (by decide) (by decide) (by decide)
    rfl (fun idx ↦ by fin_cases idx <;> decide) (by decide) (by decide) (by decide)
    (fun i hi ↦ by fin_cases i <;> revert hi <;> decide) rfl
  have hmemS : gDenSpaceOfLabel (![3, 3, 2, 2] : Fin 4 → ℕ) 2 3
      [3, 2, 2, 4, 1, 4, 5, 3, 1, 2, 1] 4 ∈ gExcpSet 2 3 [3, 2, 2, 4, 1, 4, 5, 3, 1, 2, 1] := by
    rw [hsp, h1S]; decide
  have hiList : denPhiExcpFrom 2 3 [3, 2, 2, 4, 1, 4, 5, 3, 1, 2, 1] 6 = [6, 7] := by
    rw [denPhiExcpFrom_def, h1S]; decide
  have hkIdx : denPhiStopIdx 4 2 3 [3, 2, 2, 4, 1, 4, 5, 3, 1, 2, 1] 6 = 0 := by
    rw [denPhiStopIdx_eq_of_lists hiList hlex1]; decide
  have hp : denPhiSplitPos 2 [3, 2, 2, 4, 1, 4, 5, 3, 1, 2, 1] 4 = 7 := by
    rw [denPhiSplitPos_def, hlex1]; decide
  have hjList : denPhiNexcpFrom 2 3 [3, 2, 2, 4, 1, 4, 5, 3, 1, 2, 1] 7 = [8, 9, 10, 11] := by
    rw [denPhiNexcpFrom_def, h1S]; decide
  refine ⟨h1T, h1y, h1c, ?_, by rw [phiDenRem_succ, h1r, h1c]; rfl⟩
  rw [phiDenWord_succ, h1w, h1c,
    denPhi_of_mem_gExcpSet (![3, 3, 2, 2] : Fin 4 → ℕ) 2 3 _ (by decide) hmemS]
  dsimp only; rw [hsp, hiList, hkIdx]
  change shiftInsertRight 5 [3, 2, 2, 4, 1, 4, 5, 3, 1, 2, 1]
    ([6] ++ denPhiNexcpFrom 2 3 [3, 2, 2, 4, 1, 4, 5, 3, 1, 2, 1]
      (denPhiSplitPos 2 [3, 2, 2, 4, 1, 4, 5, 3, 1, 2, 1] 4)) = _
  rw [hp, hjList]; decide

private lemma example_phiDen_step2 {w : List ℕ} {lam : Fin 4 → ℕ}
    (h2w : phiDenWord (![3, 3, 2, 2] : Fin 4 → ℕ) 2 3 2 w lam =
      [3, 2, 2, 4, 1, 5, 5, 4, 3, 1, 2, 1])
    (h2r : phiDenRem (![3, 3, 2, 2] : Fin 4 → ℕ) 2 3 2 w lam = ([9, 5] : List ℕ)) :
    let k' : Fin 4 → ℕ := ![3, 3, 2, 2]
    List.ofFn (gDenLabelTuple k' 2 3 (phiDenWord k' 2 3 2 w lam)) =
        [6, 7, 8, 5, 9, 4, 3, 10, 2, 1, 0] ∧
      phiDenY k' 2 3 2 w lam = 5 ∧ phiDenChosenLabel k' 2 3 2 w lam = 9 ∧
      phiDenWord k' 2 3 3 w lam = [3, 2, 2, 4, 5, 5, 5, 1, 4, 3, 1, 2, 1] ∧
      phiDenRem k' 2 3 3 w lam = ([5] : List ℕ) := by
  dsimp only; obtain ⟨_, _, hm', hgam⟩ := example_phiDen_init
  have hw2 : [3, 2, 2, 4, 1, 5, 5, 4, 3, 1, 2, 1] ∈
      multiPerms (Fin.snoc (![3, 3, 2, 2] : Fin 4 → ℕ) 2) :=
    mem_multiPerms_iff_count.mpr ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  obtain ⟨_, h2S, h2T, h2y, h2c, hsp⟩ := eval_ex_step 4 5 9
    [1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 5, 5] [1, 4, 6, 7] {1, 4, 6, 7}
    [6, 7, 8, 5, 9, 4, 3, 10, 2, 1, 0] hm' hgam h2w h2r hw2 (by rw [sortedWord_def]; decide) rfl
    (by decide) (by decide) (by decide) rfl (fun idx ↦ by fin_cases idx <;> decide)
    (by decide) (by decide) (by decide) (fun i hi ↦ by fin_cases i <;> revert hi <;> decide) rfl
  have hnotS : gDenSpaceOfLabel (![3, 3, 2, 2] : Fin 4 → ℕ) 2 3
      [3, 2, 2, 4, 1, 5, 5, 4, 3, 1, 2, 1] 9 ∉
      gExcpSet 2 3 [3, 2, 2, 4, 1, 5, 5, 4, 3, 1, 2, 1] := by
    rw [hsp, h2S]; decide
  have hjList :
      denPhiNexcpFrom 2 3 [3, 2, 2, 4, 1, 5, 5, 4, 3, 1, 2, 1] 6 = [8, 9, 10, 11, 12] := by
    rw [denPhiNexcpFrom_def, h2S]; decide
  refine ⟨h2T, h2y, h2c, ?_, by rw [phiDenRem_succ, h2r, h2c]; rfl⟩
  rw [phiDenWord_succ, h2w, h2c,
    denPhi_of_notMem_gExcpSet (![3, 3, 2, 2] : Fin 4 → ℕ) 2 3 _ (by decide) hnotS]
  dsimp only; rw [hsp, hjList]; decide

private lemma example_phiDen_step3 {w : List ℕ} {lam : Fin 4 → ℕ}
    (h3w : phiDenWord (![3, 3, 2, 2] : Fin 4 → ℕ) 2 3 3 w lam =
      [3, 2, 2, 4, 5, 5, 5, 1, 4, 3, 1, 2, 1])
    (h3r : phiDenRem (![3, 3, 2, 2] : Fin 4 → ℕ) 2 3 3 w lam = ([5] : List ℕ)) :
    let k' : Fin 4 → ℕ := ![3, 3, 2, 2]
    List.ofFn (gDenLabelTuple k' 2 3 (phiDenWord k' 2 3 3 w lam)) =
        [7, 8, 9, 6, 5, 4, 3, 10, 2, 1, 0] ∧
      phiDenY k' 2 3 3 w lam = 5 ∧ phiDenChosenLabel k' 2 3 3 w lam = 5 ∧
      phiDen k' 2 3 w lam = [3, 2, 2, 4, 5, 5, 5, 1, 5, 4, 3, 1, 2, 1] := by
  dsimp only; obtain ⟨_, _, hm', hgam⟩ := example_phiDen_init
  have hw3 : [3, 2, 2, 4, 5, 5, 5, 1, 4, 3, 1, 2, 1] ∈
      multiPerms (Fin.snoc (![3, 3, 2, 2] : Fin 4 → ℕ) 3) :=
    mem_multiPerms_iff_count.mpr ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  obtain ⟨hlex3, h3S, h3T, h3y, h3c, hsp⟩ := eval_ex_step 5 5 5
    [1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 5, 5, 5] [1, 4, 5, 6, 7] {1, 4, 5, 6, 7}
    [7, 8, 9, 6, 5, 4, 3, 10, 2, 1, 0] hm' hgam h3w h3r hw3 (by rw [sortedWord_def]; decide) rfl
    (by decide) (by decide) (by decide) rfl (fun idx ↦ by fin_cases idx <;> decide)
    (by decide) (by decide) (by decide) (fun i hi ↦ by fin_cases i <;> revert hi <;> decide) rfl
  have hmemS : gDenSpaceOfLabel (![3, 3, 2, 2] : Fin 4 → ℕ) 2 3
      [3, 2, 2, 4, 5, 5, 5, 1, 4, 3, 1, 2, 1] 5 ∈
      gExcpSet 2 3 [3, 2, 2, 4, 5, 5, 5, 1, 4, 3, 1, 2, 1] := by
    rw [hsp, h3S]; decide
  have hiList : denPhiExcpFrom 2 3 [3, 2, 2, 4, 5, 5, 5, 1, 4, 3, 1, 2, 1] 5 = [5, 6, 7] := by
    rw [denPhiExcpFrom_def, h3S]; decide
  have hkIdx : denPhiStopIdx 4 2 3 [3, 2, 2, 4, 5, 5, 5, 1, 4, 3, 1, 2, 1] 5 = 2 := by
    rw [denPhiStopIdx_eq_of_lists hiList hlex3]; decide
  have hp : denPhiSplitPos 2 [3, 2, 2, 4, 5, 5, 5, 1, 4, 3, 1, 2, 1] 5 = 9 := by
    rw [denPhiSplitPos_def, hlex3]; decide
  have hjList :
      denPhiNexcpFrom 2 3 [3, 2, 2, 4, 5, 5, 5, 1, 4, 3, 1, 2, 1] 9 = [9, 10, 11, 12, 13] := by
    rw [denPhiNexcpFrom_def, h3S]; decide
  refine ⟨h3T, h3y, h3c, ?_⟩
  rw [phiDen_def, phiDenWord_succ, h3w, h3c,
    denPhi_of_mem_gExcpSet (![3, 3, 2, 2] : Fin 4 → ℕ) 2 3 _ (by decide) hmemS]
  dsimp only; rw [hsp, hiList, hkIdx]
  change shiftInsertRight 5 [3, 2, 2, 4, 5, 5, 5, 1, 4, 3, 1, 2, 1]
    ([5, 6, 7] ++ denPhiNexcpFrom 2 3 [3, 2, 2, 4, 5, 5, 5, 1, 4, 3, 1, 2, 1]
      (denPhiSplitPos 2 [3, 2, 2, 4, 5, 5, 5, 1, 4, 3, 1, 2, 1] 5)) = _
  rw [hp, hjList]; decide

/-- Worked four-step insertion table of $\Phi^{\mathrm{den}}_{2, 3}$ on
$M = \{1^3, 2^3, 3^2, 4^2, 5^4\}$, $w = 3224143121$, and $\lambda = (9, 9, 5, 4)$, yielding
$y = (7, 6, 5, 5)$, chosen labels $(9, 4, 9, 5)$, and
$\Phi^{\mathrm{den}}_{2, 3}(w, \lambda) = 32245551543121$. -/
theorem example_phiDen_3224143121 :
    let k' : Fin 4 → ℕ := ![3, 3, 2, 2]
    let w : List ℕ := [3, 2, 2, 4, 1, 4, 3, 1, 2, 1]
    let lam : Fin 4 → ℕ := ![9, 9, 5, 4]
    w ∈ multiPerms k' ∧ lam ∈ boundedPartitions 4 (multSum k') ∧
      List.ofFn (gDenLabelTuple k' 2 3 (phiDenWord k' 2 3 0 w lam)) =
        [5, 6, 7, 4, 8, 3, 9, 10, 2, 1, 0] ∧
      phiDenY k' 2 3 0 w lam = 7 ∧ phiDenChosenLabel k' 2 3 0 w lam = 9 ∧
      phiDenWord k' 2 3 1 w lam = [3, 2, 2, 4, 1, 4, 5, 3, 1, 2, 1] ∧
      List.ofFn (gDenLabelTuple k' 2 3 (phiDenWord k' 2 3 1 w lam)) =
        [6, 7, 8, 5, 9, 4, 3, 10, 2, 1, 0] ∧
      phiDenY k' 2 3 1 w lam = 6 ∧ phiDenChosenLabel k' 2 3 1 w lam = 4 ∧
      phiDenWord k' 2 3 2 w lam = [3, 2, 2, 4, 1, 5, 5, 4, 3, 1, 2, 1] ∧
      List.ofFn (gDenLabelTuple k' 2 3 (phiDenWord k' 2 3 2 w lam)) =
        [6, 7, 8, 5, 9, 4, 3, 10, 2, 1, 0] ∧
      phiDenY k' 2 3 2 w lam = 5 ∧ phiDenChosenLabel k' 2 3 2 w lam = 9 ∧
      phiDenWord k' 2 3 3 w lam = [3, 2, 2, 4, 5, 5, 5, 1, 4, 3, 1, 2, 1] ∧
      List.ofFn (gDenLabelTuple k' 2 3 (phiDenWord k' 2 3 3 w lam)) =
        [7, 8, 9, 6, 5, 4, 3, 10, 2, 1, 0] ∧
      phiDenY k' 2 3 3 w lam = 5 ∧ phiDenChosenLabel k' 2 3 3 w lam = 5 ∧
      phiDen k' 2 3 w lam = [3, 2, 2, 4, 5, 5, 5, 1, 5, 4, 3, 1, 2, 1] := by
  dsimp only
  obtain ⟨hw, hlam, _, _⟩ := example_phiDen_init
  obtain ⟨h0T, h0y, h0c, h1w, h1r⟩ := example_phiDen_step0
  obtain ⟨h1T, h1y, h1c, h2w, h2r⟩ := example_phiDen_step1 h1w h1r
  obtain ⟨h2T, h2y, h2c, h3w, h3r⟩ := example_phiDen_step2 h2w h2r
  obtain ⟨h3T, h3y, h3c, h4w⟩ := example_phiDen_step3 h3w h3r
  exact ⟨hw, hlam, h0T, h0y, h0c, h1w, h1T, h1y, h1c, h2w, h2T, h2y, h2c,
    h3w, h3T, h3y, h3c, h4w⟩

end WorkedExample

/-! ### 3. Prefix Label-Set Invariance, Space Monotonicity, and Prefix-`n` Absence -/

section PrefixInvarianceAndMonotonicity

/-- `gDenLabel k' g h w y` depends on `w` solely through `gExcpSet g h w`. -/
theorem gDenLabel_congr_gExcpSet {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) {w₁ w₂ : List ℕ}
    (hS : gExcpSet g h w₁ = gExcpSet g h w₂) (y : ℕ) :
    gDenLabel k' g h w₁ y = gDenLabel k' g h w₂ y := by
  simp only [gDenLabel_def, hS]

/-- Prefix label-set interval formula: for `1 ≤ g`, `w ∈ multiPerms (Fin.snoc k' b)`, and
`1 ≤ y ≤ m' - γ_g`, the first `y` labels `{a_1, ..., a_y}` form the contiguous interval
`[γ_g + 1 + |{i ∈ gExcpSet g h w | y < i}|, γ_g + |{i ∈ gExcpSet g h w | y < i}| + y]`. -/
theorem image_Icc_gDenLabel_of_le_sub_gamma {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h : ℕ}
    (hg : 1 ≤ g) {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) {y : ℕ}
    (hy1 : 1 ≤ y) (hy2 : y ≤ multSum k' - gammaSum (Fin.snoc k' 0) g) :
    (Finset.Icc 1 y).image (gDenLabel k' g h w) =
      Finset.Icc
        (gammaSum (Fin.snoc k' 0) g + 1 + ((gExcpSet g h w).filter (y < ·)).card)
        (gammaSum (Fin.snoc k' 0) g + ((gExcpSet g h w).filter (y < ·)).card + y) := by
  let γ := gammaSum (Fin.snoc k' 0) g
  let S := gExcpSet g h w
  let A := (S.filter (y < ·)).card
  have hsub := gExcpSet_subset_Icc_sub_gamma h hg hw
  refine Finset.eq_of_subset_of_card_le (fun c hc ↦ ?_) ?_
  · obtain ⟨q, hqI, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hq1, hqy⟩ := Finset.mem_Icc.mp hqI
    have hq_le : q ≤ multSum k' - γ := hqy.trans hy2
    have hA_le : A ≤ (S.filter (q < ·)).card :=
      Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hi).1, lt_of_le_of_lt hqy (Finset.mem_filter.mp hi).2⟩
    have hq_sub : S.filter (q < ·) ⊆ S.filter (y < ·) ∪ Finset.Ioc q y := fun i hi ↦ by
      obtain ⟨hiS, hqi⟩ := Finset.mem_filter.mp hi
      by_cases hyi : y < i
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiS, hyi⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨hqi, Nat.le_of_not_lt hyi⟩)
    have hcard_le : (S.filter (q < ·)).card ≤ A + (y - q) := by
      have h1 := (Finset.card_le_card hq_sub).trans (Finset.card_union_le _ _)
      rwa [Nat.card_Ioc] at h1
    by_cases hqS : q ∈ S
    · rw [gDenLabel_of_mem_gExcpSet k' g h w hq_le hqS, Finset.mem_Icc]
      dsimp only [S, γ, A] at *; omega
    · rw [gDenLabel_nonExcp_eq k' g h w hsub hq1 hq_le hqS, Finset.mem_Icc]
      dsimp only [S, γ, A] at *; omega
  · have hinj : Set.InjOn (gDenLabel k' g h w) (Finset.Icc 1 y : Set ℕ) :=
      (injOn_gDenLabel_Icc hg hw).mono fun r hr ↦ by
        obtain ⟨hr1, hry⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hr)
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hr1, by omega⟩)
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.card_Icc]; omega

/-- Maximum-label property on `[1, y]`: when `1 ≤ g`, `w ∈ multiPerms (Fin.snoc k' b)`,
`1 ≤ y ≤ m' + 1`, and `(gExcpSet g h w).card + γ_g < gDenLabel k' g h w y`, the label at `y`
dominates `gDenLabel k' g h w r` for all `r ∈ Finset.Icc 1 y`. -/
theorem gDenLabel_ge_on_Icc_of_gt_card {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h : ℕ}
    (hg : 1 ≤ g) {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) {y : ℕ}
    (hy1 : 1 ≤ y) (hy2 : y ≤ multSum k' + 1)
    (hgt : (gExcpSet g h w).card + gammaSum (Fin.snoc k' 0) g < gDenLabel k' g h w y) :
    ∀ r ∈ Finset.Icc 1 y, gDenLabel k' g h w r ≤ gDenLabel k' g h w y := by
  have hnot := mt (gDenLabel_le_card_add_gamma_iff k' g h w hy1 hy2).mpr (not_le_of_gt hgt)
  push Not at hnot; obtain ⟨hy_le, hy_notS⟩ := hnot
  have hy_eq := gDenLabel_nonExcp_eq k' g h w (gExcpSet_subset_Icc_sub_gamma h hg hw)
    hy1 hy_le hy_notS
  intro r hr
  have hmem : gDenLabel k' g h w r ∈ (Finset.Icc 1 y).image (gDenLabel k' g h w) :=
    Finset.mem_image_of_mem _ hr
  rw [image_Icc_gDenLabel_of_le_sub_gamma hg hw hy1 hy_le, Finset.mem_Icc] at hmem; omega

/-- Prefix label-set invariance under `denPhi`: for `1 ≤ g`, `max (g + 1) h ≤ n₀ + 1`,
`w ∈ multiPerms (Fin.snoc k' b)`, and `1 ≤ y ≤ m' + 1`, applying `denPhi` at
`gDenLabel k' g h w y` preserves the set of labels on `Finset.Icc 1 y`. -/
theorem image_Icc_gDenLabel_denPhi {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h : ℕ}
    (hg : 1 ≤ g) (hn : max (g + 1) h ≤ n₀ + 1)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) {y : ℕ}
    (hy1 : 1 ≤ y) (hy2 : y ≤ multSum k' + 1) :
    (Finset.Icc 1 y).image
        (gDenLabel k' g h (denPhi k' g h w (gDenLabel k' g h w y))) =
      (Finset.Icc 1 y).image (gDenLabel k' g h w) := by
  set c := gDenLabel k' g h w y
  set u := denPhi k' g h w c
  have hc : c ≤ multSum k' :=
    gDenLabel_le_multSum k' g h w (gExcpSet_subset_Icc_sub_gamma h hg hw) hy1
  have hu : u ∈ multiPerms (Fin.snoc k' (b + 1)) := denPhi_mem_multiPerms hg hw hc
  have hS := gExcpSet_denPhi hg hn hw hc
  rw [gDenSpaceOfLabel_gDenLabel hg hw hy1 hy2] at hS
  by_cases hle : c ≤ (gExcpSet g h w).card + gammaSum (Fin.snoc k' 0) g
  · rw [ite_eq_left hle] at hS
    exact Finset.image_congr fun r _ ↦ gDenLabel_congr_gExcpSet k' g h hS r
  · rw [ite_eq_right hle] at hS
    have hnot := mt (gDenLabel_le_card_add_gamma_iff k' g h w hy1 hy2).mpr hle
    push Not at hnot; obtain ⟨hy_le, _⟩ := hnot
    have hflt : (gExcpSet g h u).filter (y < ·) = (gExcpSet g h w).filter (y < ·) := by
      rw [hS]; ext i; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hi, hyi⟩ ↦ ⟨hi.resolve_left (by omega), hyi⟩,
        fun ⟨hi, hyi⟩ ↦ ⟨Or.inr hi, hyi⟩⟩
    rw [image_Icc_gDenLabel_of_le_sub_gamma hg hu hy1 hy_le,
      image_Icc_gDenLabel_of_le_sub_gamma hg hw hy1 hy_le, hflt]

/-- Weak decrease of chosen spaces $y_{b + 1} \le y_b$ across consecutive steps of
$\Phi^{\mathrm{den}}_{g, h}$. -/
theorem phiDenY_succ_le {n₀ a g h : ℕ} {k' : Fin n₀ → ℕ} (hg : 1 ≤ g)
    (hn : max (g + 1) h ≤ n₀ + 1) {w : List ℕ} (hw : w ∈ multiPerms k')
    {lam : Fin a → ℕ} (hlam : lam ∈ boundedPartitions a (multSum k'))
    {b : ℕ} (hb : b + 1 < a) :
    phiDenY k' g h (b + 1) w lam ≤ phiDenY k' g h b w lam := by
  set wb := phiDenWord k' g h b w lam
  set wb1 := phiDenWord k' g h (b + 1) w lam
  set yb := phiDenY k' g h b w lam
  set yb1 := phiDenY k' g h (b + 1) w lam
  have hwb := phiDenWord_mem_multiPerms (h := h) hg hw hlam (by omega : b ≤ a)
  have hwb1 := phiDenWord_mem_multiPerms (h := h) hg hw hlam (by omega : b + 1 ≤ a)
  have hyb := phiDenY_bounds (h := h) hg hw hlam (by omega : b < a)
  have hyb1 := phiDenY_bounds (h := h) hg hw hlam hb
  have hlbl_mem : gDenLabel k' g h wb1 yb1 ∈ phiDenRem k' g h (b + 1) w lam :=
    phiDenChosenLabel_mem_rem hg hw hlam hb
  have hlbl_mem_b : gDenLabel k' g h wb1 yb1 ∈ phiDenRem k' g h b w lam := by
    rw [phiDenRem_succ] at hlbl_mem; exact Multiset.mem_of_mem_erase hlbl_mem
  have himg := image_Icc_gDenLabel_denPhi hg hn hwb hyb.1 hyb.2
  rw [← phiDenChosenLabel_def, ← phiDenWord_succ] at himg
  have hc_img_b : gDenLabel k' g h wb1 yb1 ∈
      (Finset.Icc 1 (multSum k' + 1)).image (gDenLabel k' g h wb) := by
    rw [image_Icc_gDenLabel hg hwb]
    exact phiDenRem_le_of_mem_boundedPartitions hlam g h b w _ hlbl_mem_b
  obtain ⟨r, hrI, hr_eq⟩ := Finset.mem_image.mp hc_img_b
  obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hrI
  have hry : r ≤ yb :=
    phiDenY_ge_of_mem_rem hg hw hlam (by omega : b < a) hr1 hr2 (hr_eq.symm ▸ hlbl_mem_b)
  have hc_in_yb : gDenLabel k' g h wb1 yb1 ∈ (Finset.Icc 1 yb).image (gDenLabel k' g h wb1) := by
    rw [himg]; exact Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, hry⟩, hr_eq⟩
  obtain ⟨r', hr'I, hr'_eq⟩ := Finset.mem_image.mp hc_in_yb
  obtain ⟨hr'1, hr'y⟩ := Finset.mem_Icc.mp hr'I
  have hr'_eq_yb1 : r' = yb1 := injOn_gDenLabel_Icc hg hwb1
    (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hr'1, hr'y.trans hyb.2⟩))
    (Finset.mem_coe.mpr (Finset.mem_Icc.mpr hyb1)) hr'_eq
  omega

/-- For `0 < b ≤ a`, the entry at $1$-indexed position $y_{b - 1}$ in $w^{(b)}$ equals `n₀ + 1`. -/
theorem getElem_phiDenWord_prev_y_eq_top {n₀ a g h : ℕ} {k' : Fin n₀ → ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) {b : ℕ} (hb0 : 0 < b) (hba : b ≤ a) :
    (phiDenWord k' g h b w lam)[phiDenY k' g h (b - 1) w lam - 1]'(by
      have hy := phiDenY_bounds (h := h) hg hw hlam (by omega : b - 1 < a)
      have hm := phiDenWord_mem_multiPerms (h := h) hg hw hlam hba
      have hlen := length_of_mem_multiPerms hm
      rw [multSum_snoc] at hlen; omega) = n₀ + 1 := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hwb' := phiDenWord_mem_multiPerms (h := h) hg hw hlam (by omega : b' ≤ a)
  have hc_le := phiDenChosenLabel_le_multSum (h := h) hg hw hlam (by omega : b' < a)
  have hsp := gDenSpaceOfLabel_phiDenChosenLabel (h := h) hg hw hlam (by omega : b' < a)
  by_cases hc0 : phiDenChosenLabel k' g h b' w lam = 0
  · have hy_last : phiDenY k' g h b' w lam = multSum k' + 1 := by
      rw [← hsp, hc0, gDenSpaceOfLabel_zero hg hwb']
    have hlen_ge : multSum k' ≤ (phiDenWord k' g h b' w lam).length := by
      rw [length_of_mem_multiPerms hwb', multSum_snoc]; omega
    have hstep : phiDenWord k' g h (b' + 1) w lam =
        (phiDenWord k' g h b' w lam).take (multSum k') ++ [n₀ + 1] ++
          (phiDenWord k' g h b' w lam).drop (multSum k') := by
      rw [phiDenWord_succ, hc0, denPhi_zero_eq_take_append_drop k' g h hlen_ge]
    rw [List.getElem_of_eq hstep _,
      List.getElem_append_left (by simp [List.length_take_of_le hlen_ge, hy_last]),
      List.getElem_append_right (by simp [List.length_take_of_le hlen_ge, hy_last])]
    simp [List.length_take_of_le hlen_ge, hy_last]
  · have hpos := getElem_denPhi_space_of_pos (h := h) hg hwb' (Nat.pos_of_ne_zero hc0) hc_le
    have hidx : phiDenY k' g h b' w lam - 1 =
        gDenSpaceOfLabel k' g h (phiDenWord k' g h b' w lam)
          (phiDenChosenLabel k' g h b' w lam) - 1 := congrArg (· - 1) hsp.symm
    exact (List.getElem_of_eq (phiDenWord_succ k' g h b' w lam) _).trans
      ((by congr 1 : (denPhi k' g h (phiDenWord k' g h b' w lam)
          (phiDenChosenLabel k' g h b' w lam))[phiDenY k' g h b' w lam - 1]'_ = _).trans hpos)

/-- Prefix-`n` absence invariant across steps: at `b = 0` no entry of `w` equals `n₀ + 1`, and for
`0 < b ≤ a` no entry strictly left of $y_{b - 1}$ (`j + 1 < y_{b - 1}`) in $w^{(b)}$ equals
`n₀ + 1`. -/
theorem getElem_phiDenWord_ne_top_of_lt_y {n₀ a g h : ℕ} {k' : Fin n₀ → ℕ}
    (hg : 1 ≤ g) (hn : max (g + 1) h ≤ n₀ + 1) {w : List ℕ} (hw : w ∈ multiPerms k')
    {lam : Fin a → ℕ} (hlam : lam ∈ boundedPartitions a (multSum k')) :
    ∀ (b : ℕ) (hba : b ≤ a),
      (b = 0 → ∀ (j : ℕ) (hj : j < (phiDenWord k' g h b w lam).length),
        (phiDenWord k' g h b w lam)[j]'hj ≠ n₀ + 1) ∧
      (∀ (hb0 : 0 < b) (j : ℕ) (hj : j + 1 < phiDenY k' g h (b - 1) w lam),
        (phiDenWord k' g h b w lam)[j]'(by
          have hy := phiDenY_bounds (h := h) hg hw hlam (by omega : b - 1 < a)
          have hm := phiDenWord_mem_multiPerms (h := h) hg hw hlam hba
          have hlen := length_of_mem_multiPerms hm
          rw [multSum_snoc] at hlen; omega) ≠ n₀ + 1) := by
  intro b; induction b with
  | zero =>
    intro _; refine ⟨fun _ j hj htop ↦ ?_, fun h0 ↦ absurd h0 (Nat.not_lt_zero _)⟩
    have hm : (phiDenWord k' g h 0 w lam)[j]'hj ∈ w := List.getElem_mem hj
    have hbnd := (mem_of_mem_multiPerms hw hm).2; omega
  | succ b ih =>
    intro hba; obtain ⟨ih0, ih_pos⟩ := ih (by omega)
    refine ⟨fun hs ↦ absurd hs (Nat.succ_ne_zero b), fun _ j hj ↦ ?_⟩
    have hj' : j + 1 < phiDenY k' g h b w lam := by simpa [Nat.add_sub_cancel] using hj
    have hwb := phiDenWord_mem_multiPerms (h := h) hg hw hlam (by omega : b ≤ a)
    have hsp := gDenSpaceOfLabel_phiDenChosenLabel (h := h) hg hw hlam (by omega : b < a)
    have hpres := getElem_denPhi_of_lt_space (h := h) hg hwb
      (c := phiDenChosenLabel k' g h b w lam) (j := j) (by rw [hsp]; exact hj')
    have hget : (phiDenWord k' g h (b + 1) w lam)[j]'(by
        have hy := phiDenY_bounds (h := h) hg hw hlam (by omega : b < a)
        have hm := phiDenWord_mem_multiPerms (h := h) hg hw hlam hba
        have hlen := length_of_mem_multiPerms hm
        rw [multSum_snoc] at hlen; omega) =
        (phiDenWord k' g h b w lam)[j]'(by
          have hy := phiDenY_bounds (h := h) hg hw hlam (by omega : b < a)
          have hlen := length_of_mem_multiPerms hwb
          rw [multSum_snoc] at hlen; omega) :=
      (List.getElem_of_eq (phiDenWord_succ k' g h b w lam) _).trans hpres
    rw [hget]; rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb_pos
    · exact ih0 rfl j _
    · have hy_le := phiDenY_succ_le (h := h) hg hn hw hlam (b := b - 1) (by omega)
      rw [Nat.sub_add_cancel hb_pos] at hy_le
      exact ih_pos hb_pos j (lt_of_lt_of_le hj' hy_le)

/-- For every step `b < a` and every `0`-indexed position `j` strictly left of $y_b$
(`j + 1 < y_b`), the entry `(phiDenWord k' g h b w lam)[j]` does not equal `n₀ + 1`. -/
theorem getElem_phiDenWord_ne_top_of_lt_phiDenY {n₀ a g h : ℕ} {k' : Fin n₀ → ℕ}
    (hg : 1 ≤ g) (hn : max (g + 1) h ≤ n₀ + 1) {w : List ℕ} (hw : w ∈ multiPerms k')
    {lam : Fin a → ℕ} (hlam : lam ∈ boundedPartitions a (multSum k'))
    {b : ℕ} (hb : b < a) {j : ℕ} (hj : j + 1 < phiDenY k' g h b w lam) :
    (phiDenWord k' g h b w lam)[j]'(by
      have hy := phiDenY_bounds (h := h) hg hw hlam hb
      have hm := phiDenWord_mem_multiPerms (h := h) hg hw hlam hb.le
      have hlen := length_of_mem_multiPerms hm
      rw [multSum_snoc] at hlen; omega) ≠ n₀ + 1 := by
  obtain ⟨h0, hpos⟩ := getElem_phiDenWord_ne_top_of_lt_y hg hn hw hlam b hb.le
  rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb_pos
  · exact h0 rfl j _
  · have hy_le := phiDenY_succ_le (h := h) hg hn hw hlam (b := b - 1) (by omega)
    rw [Nat.sub_add_cancel hb_pos] at hy_le
    exact hpos hb_pos j (lt_of_lt_of_le hj hy_le)

/-- Prefix-`take` form of `getElem_phiDenWord_ne_top_of_lt_phiDenY`: for `b < a`, `n₀ + 1` does
not occur in `(phiDenWord k' g h b w lam).take (phiDenY k' g h b w lam - 1)`. -/
theorem notMem_take_phiDenWord_of_lt_phiDenY {n₀ a g h : ℕ} {k' : Fin n₀ → ℕ}
    (hg : 1 ≤ g) (hn : max (g + 1) h ≤ n₀ + 1) {w : List ℕ} (hw : w ∈ multiPerms k')
    {lam : Fin a → ℕ} (hlam : lam ∈ boundedPartitions a (multSum k'))
    {b : ℕ} (hb : b < a) :
    n₀ + 1 ∉ (phiDenWord k' g h b w lam).take (phiDenY k' g h b w lam - 1) := by
  intro hmem; obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
  rw [List.getElem_take] at hget; rw [List.length_take] at hj
  exact getElem_phiDenWord_ne_top_of_lt_phiDenY hg hn hw hlam hb (by omega) hget

end PrefixInvarianceAndMonotonicity

end Papers.arxiv_2601_20201
