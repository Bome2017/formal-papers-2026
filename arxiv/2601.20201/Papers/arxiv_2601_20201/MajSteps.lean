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

public import Papers.arxiv_2601_20201.MajLabeling

/-!
# Iterative Construction and Step Invariants of $\Phi^{\mathrm{maj}}_{g, \ell}$

Defines the iterative partition-insertion algorithm $\Phi^{\mathrm{maj}}_{g, \ell}$ on
multipermutations in Lean with standard Lean axioms, evaluates the worked four-step insertion
table on $w = 4151652413$ with $\lambda = (9, 9, 6, 3)$, and establishes the step-level
structural invariants of Subsection 2.3:

1. **Iterative insertion map $\Phi^{\mathrm{maj}}_{g, \ell}$ and worked insertion table**:
   `chooseMajPos`, `phiMajStep`, `phiMajState`, `phiMajWord`, `phiMajRem`, `phiMajY`,
   `phiMajChosenLabel`, `phiMaj`, step membership and label-selection bounds, chosen-label
   multiset permutation recovery `perm_map_phiMajChosenLabel_ofFn`, and
   `example_phiMaj_4151652413`.
2. **Insertion-space monotonicity, leftmost-$n$ deletion, and major/descent transitions**:
   `phiMajY_succ_le` ($y_{b + 1} \le y_b$), prefix-$n$ absence `count_take_phiMajWord_lt`,
   leftmost-$n$ deletion `erase_phiMajWord_succ`, single-step and cumulative $g\mathrm{maj}_\ell$
   additivity (`gMaj_phiMajWord_succ`, `gMaj_phiMaj_snoc`), and single-step and cumulative
   $g\mathrm{des}_\ell$ monotonicity (`gDes_phiMajWord_succ`, `gDes_phiMajWord_mono`,
   `gDes_le_gDes_phiMaj_snoc`).

## Main declarations

- `Papers.arxiv_2601_20201.chooseMajPos`, `Papers.arxiv_2601_20201.phiMajStep`,
  `Papers.arxiv_2601_20201.phiMajWord`, `Papers.arxiv_2601_20201.phiMajRem`,
  `Papers.arxiv_2601_20201.phiMajY`, `Papers.arxiv_2601_20201.phiMajChosenLabel`,
  `Papers.arxiv_2601_20201.phiMaj`: iterative construction of $\Phi^{\mathrm{maj}}_{g, \ell}$.
- `Papers.arxiv_2601_20201.perm_map_phiMajChosenLabel_ofFn`,
  `Papers.arxiv_2601_20201.example_phiMaj_4151652413`: multiset permutation between the chosen
  labels and $\lambda$, and the worked four-step evaluation on $w = 4151652413$.
- `Papers.arxiv_2601_20201.phiMajY_succ_le`, `Papers.arxiv_2601_20201.erase_phiMajWord_succ`,
  `Papers.arxiv_2601_20201.gMaj_phiMajWord_succ`, `Papers.arxiv_2601_20201.gMaj_phiMaj_snoc`,
  `Papers.arxiv_2601_20201.gDes_phiMajWord_succ`,
  `Papers.arxiv_2601_20201.gDes_le_gDes_phiMaj_snoc`: weak decrease of insertion spaces,
  leftmost-$n$ deletion recovery, $g\mathrm{maj}_\ell$ weight additivity, and
  $g\mathrm{des}_\ell$ transition and monotonicity.

## Source correspondence

Source: `den1.31.tex` (`arXiv:2601.20201v1`), Subsection 2.3
(lines 1946–2076):
- Lines 1948–2003 (Algorithm $\Phi^{\mathrm{maj}}_{g, \ell}$ and four-step table):
  `chooseMajPos`, `phiMajStep`, `phiMajState`, `phiMajWord`, `phiMajRem`, `phiMajY`,
  `phiMajChosenLabel`, `phiMaj`, `phiMajWord_mem_and_card_rem`,
  `perm_map_phiMajChosenLabel_ofFn`, `example_phiMaj_4151652413`.
- Lines 2028–2039 (Lemma 2.13): `phiMajY_succ_le`.
- Lines 2044–2066 & 2106–2108 (Lemma 2.14, Equation `\label{eq-Phi1}`,
  and leftmost-$n$ recovery): `count_take_phiMajWord_lt`, `erase_phiMajWord_succ`,
  `gMaj_phiMajWord_succ`, `gMaj_phiMaj_snoc`.
- Lines 2075–2081 (descent transition in Lemma 2.15): `gDes_phiMajWord_succ`,
  `gDes_phiMajWord_mono`, `gDes_le_gDes_phiMaj_snoc`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_20201

/-! ### 1. Iterative Construction `\Phi^{\mathrm{maj}}_{g, \ell}` and Worked Insertion Table -/

section PhiMajAlgorithm

/-- Greatest $1$-indexed space `y ∈ Finset.Icc 1 (m' + 1)` whose `gMajLabel n m' g l w y` belongs
to `rem : Multiset ℕ` (defaulting to `0` if `rem` is disjoint from the labels). -/
def chooseMajPos (n m' g l : ℕ) (w : List ℕ) (rem : Multiset ℕ) : ℕ :=
  ((Finset.Icc 1 (m' + 1)).filter fun y ↦ gMajLabel n m' g l w y ∈ rem).sup id

/-- Explicit unfolding of `chooseMajPos`. -/
theorem chooseMajPos_def (n m' g l : ℕ) (w : List ℕ) (rem : Multiset ℕ) :
    chooseMajPos n m' g l w rem =
      ((Finset.Icc 1 (m' + 1)).filter fun y ↦ gMajLabel n m' g l w y ∈ rem).sup id := rfl

/-- Single step `(w, rem) ↦ (insertUnstarred n w y, rem.erase (gMajLabel n m' g l w y))` of
$\Phi^{\mathrm{maj}}_{g, \ell}$. -/
def phiMajStep (n m' g l : ℕ) (st : List ℕ × Multiset ℕ) : List ℕ × Multiset ℕ :=
  let y := chooseMajPos n m' g l st.1 st.2
  (insertUnstarred n st.1 y, st.2.erase (gMajLabel n m' g l st.1 y))

/-- State `(w^{(b)}, \lambda^{(b)})` after `b` iterations starting from `(w, rem)`. -/
def phiMajState (n m' g l b : ℕ) (w : List ℕ) (rem : Multiset ℕ) : List ℕ × Multiset ℕ :=
  (phiMajStep n m' g l)^[b] (w, rem)

/-- Word $w^{(b)}$ at step `b` of $\Phi^{\mathrm{maj}}_{g, \ell}$. -/
def phiMajWord {a : ℕ} (n m' g l b : ℕ) (w : List ℕ) (lam : Fin a → ℕ) : List ℕ :=
  (phiMajState n m' g l b w (List.ofFn lam : Multiset ℕ)).1

/-- Explicit unfolding of `phiMajWord`. -/
theorem phiMajWord_def {a : ℕ} (n m' g l b : ℕ) (w : List ℕ) (lam : Fin a → ℕ) :
    phiMajWord n m' g l b w lam =
      (phiMajState n m' g l b w (List.ofFn lam : Multiset ℕ)).1 := rfl

/-- Remaining label multiset $\lambda^{(b)}$ at step `b` of $\Phi^{\mathrm{maj}}_{g, \ell}$. -/
def phiMajRem {a : ℕ} (n m' g l b : ℕ) (w : List ℕ) (lam : Fin a → ℕ) : Multiset ℕ :=
  (phiMajState n m' g l b w (List.ofFn lam : Multiset ℕ)).2

/-- Explicit unfolding of `phiMajRem`. -/
theorem phiMajRem_def {a : ℕ} (n m' g l b : ℕ) (w : List ℕ) (lam : Fin a → ℕ) :
    phiMajRem n m' g l b w lam =
      (phiMajState n m' g l b w (List.ofFn lam : Multiset ℕ)).2 := rfl

/-- Selected unstarred space index $y_b$ at step `b` of $\Phi^{\mathrm{maj}}_{g, \ell}$. -/
def phiMajY {a : ℕ} (n m' g l b : ℕ) (w : List ℕ) (lam : Fin a → ℕ) : ℕ :=
  chooseMajPos n m' g l (phiMajWord n m' g l b w lam) (phiMajRem n m' g l b w lam)

/-- Explicit unfolding of `phiMajY`. -/
theorem phiMajY_def {a : ℕ} (n m' g l b : ℕ) (w : List ℕ) (lam : Fin a → ℕ) :
    phiMajY n m' g l b w lam =
      chooseMajPos n m' g l (phiMajWord n m' g l b w lam) (phiMajRem n m' g l b w lam) := rfl

/-- Selected label $a^{(b)}_{y_b}$ at step `b` of $\Phi^{\mathrm{maj}}_{g, \ell}$. -/
def phiMajChosenLabel {a : ℕ} (n m' g l b : ℕ) (w : List ℕ) (lam : Fin a → ℕ) : ℕ :=
  gMajLabel n m' g l (phiMajWord n m' g l b w lam) (phiMajY n m' g l b w lam)

/-- Explicit unfolding of `phiMajChosenLabel`. -/
theorem phiMajChosenLabel_def {a : ℕ} (n m' g l b : ℕ) (w : List ℕ) (lam : Fin a → ℕ) :
    phiMajChosenLabel n m' g l b w lam =
      gMajLabel n m' g l (phiMajWord n m' g l b w lam) (phiMajY n m' g l b w lam) := rfl

/-- The forward insertion map $\Phi^{\mathrm{maj}}_{g, \ell}$ for top multiplicity `a`: inserts
`a` copies of `n` into `w` guided by `lam : Fin a → ℕ`. -/
def phiMaj {a : ℕ} (n m' g l : ℕ) (w : List ℕ) (lam : Fin a → ℕ) : List ℕ :=
  phiMajWord n m' g l a w lam

/-- Initial word $w^{(0)} = w$ of $\Phi^{\mathrm{maj}}_{g, \ell}$. -/
theorem phiMajWord_zero {a : ℕ} (n m' g l : ℕ) (w : List ℕ) (lam : Fin a → ℕ) :
    phiMajWord n m' g l 0 w lam = w := rfl

/-- Initial remaining label multiset $\lambda^{(0)}$ of $\Phi^{\mathrm{maj}}_{g, \ell}$. -/
theorem phiMajRem_zero {a : ℕ} (n m' g l : ℕ) (w : List ℕ) (lam : Fin a → ℕ) :
    phiMajRem n m' g l 0 w lam = (List.ofFn lam : Multiset ℕ) := rfl

/-- One-step recurrence for `phiMajState`. -/
theorem phiMajState_succ (n m' g l b : ℕ) (w : List ℕ) (rem : Multiset ℕ) :
    phiMajState n m' g l (b + 1) w rem = phiMajStep n m' g l (phiMajState n m' g l b w rem) :=
  Function.iterate_succ_apply' (phiMajStep n m' g l) b (w, rem)

/-- One-step word recurrence $w^{(b + 1)} = \mathrm{insertUnstarred}(n, w^{(b)}, y_b)$. -/
theorem phiMajWord_succ {a : ℕ} (n m' g l b : ℕ) (w : List ℕ) (lam : Fin a → ℕ) :
    phiMajWord n m' g l (b + 1) w lam =
      insertUnstarred n (phiMajWord n m' g l b w lam) (phiMajY n m' g l b w lam) := by
  simp only [phiMajWord, phiMajY, phiMajRem, phiMajState_succ, phiMajStep]

/-- One-step remainder recurrence $\lambda^{(b + 1)} = \lambda^{(b)} \setminus \{a^{(b)}_{y_b}\}$.
-/
theorem phiMajRem_succ {a : ℕ} (n m' g l b : ℕ) (w : List ℕ) (lam : Fin a → ℕ) :
    phiMajRem n m' g l (b + 1) w lam =
      (phiMajRem n m' g l b w lam).erase (phiMajChosenLabel n m' g l b w lam) := by
  simp only [phiMajRem, phiMajChosenLabel, phiMajY, phiMajWord, phiMajState_succ, phiMajStep]

/-- Explicit unfolding of `phiMaj`. -/
theorem phiMaj_def {a : ℕ} (n m' g l : ℕ) (w : List ℕ) (lam : Fin a → ℕ) :
    phiMaj n m' g l w lam = phiMajWord n m' g l a w lam := rfl

private lemma mem_chooseMajPos_of_sub {n m' g l : ℕ} {w : List ℕ} {rem : Multiset ℕ}
    (hne : rem ≠ 0) (hsub : ∀ x ∈ rem, x ∈ Finset.Iic m')
    (hlen : (unstarredLetterPos n w).length ≤ m') :
    chooseMajPos n m' g l w rem ∈ Finset.Icc 1 (m' + 1) ∧
      gMajLabel n m' g l w (chooseMajPos n m' g l w rem) ∈ rem ∧
      ∀ r ∈ Finset.Icc 1 (m' + 1), gMajLabel n m' g l w r ∈ rem →
        r ≤ chooseMajPos n m' g l w rem := by
  let S := (Finset.Icc 1 (m' + 1)).filter fun y ↦ gMajLabel n m' g l w y ∈ rem
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have hx_img : x ∈ (Finset.Icc 1 (m' + 1)).image (gMajLabel n m' g l w) := by
    rw [image_Icc_gMajLabel hlen]; exact hsub x hx
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hx_img
  have hS_ne : S.Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨hy₀, hx⟩⟩
  obtain ⟨y₁, hy₁, hsup⟩ := Finset.exists_mem_eq_sup S hS_ne id
  have hcho : chooseMajPos n m' g l w rem = y₁ := by rw [chooseMajPos_def]; exact hsup
  obtain ⟨hy₁_Icc, hy₁_mem⟩ := Finset.mem_filter.mp hy₁
  refine ⟨hcho ▸ hy₁_Icc, hcho ▸ hy₁_mem, fun r hr hrm ↦ ?_⟩
  rw [chooseMajPos_def]
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hr, hrm⟩)

private lemma mem_phiMajRem_subset_initial {a n m' g l : ℕ} (b : ℕ) (w : List ℕ)
    (lam : Fin a → ℕ) :
    ∀ x ∈ phiMajRem n m' g l b w lam, x ∈ (List.ofFn lam : Multiset ℕ) := by
  induction b with
  | zero => intro x hx; exact hx
  | succ b ih =>
    intro x hx; rw [phiMajRem_succ] at hx
    exact ih x (Multiset.mem_of_mem_erase hx)

/-- Every entry remaining in `phiMajRem` when `lam ∈ boundedPartitions a m'` lies in
`Finset.Iic m'`. -/
theorem phiMajRem_le_of_mem_boundedPartitions {a m' : ℕ} {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a m') (n g l b : ℕ) (w : List ℕ) :
    ∀ x ∈ phiMajRem n m' g l b w lam, x ∈ Finset.Iic m' := fun x hx ↦ by
  have hx0 := mem_phiMajRem_subset_initial b w lam x hx
  simp only [Multiset.mem_coe, List.mem_ofFn] at hx0
  obtain ⟨i, rfl⟩ := hx0
  exact Finset.mem_Iic.mpr ((mem_boundedPartitions_iff.mp hlam).2 i)

/-- Membership and remainder-cardinality invariant along the iterations of
$\Phi^{\mathrm{maj}}_{g, \ell}$: for `b ≤ a`, `w^{(b)} ∈ multiPerms (Fin.snoc k' b)` and
`|\lambda^{(b)}| = a - b`. -/
theorem phiMajWord_mem_and_card_rem {n₀ a g l : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms k') {lam : Fin a → ℕ} (hlam : lam ∈ boundedPartitions a (multSum k')) :
    ∀ b, b ≤ a →
      phiMajWord (n₀ + 1) (multSum k') g l b w lam ∈ multiPerms (Fin.snoc k' b) ∧
      (phiMajRem (n₀ + 1) (multSum k') g l b w lam).card = a - b := by
  intro b
  induction b with
  | zero =>
    intro _
    refine ⟨?_, by simp [phiMajRem_zero]⟩
    rw [phiMajWord_zero, multiPerms_snoc_zero]; exact hw
  | succ b ih =>
    intro hb
    obtain ⟨hw_b, hcard_b⟩ := ih (by omega)
    have hne : phiMajRem (n₀ + 1) (multSum k') g l b w lam ≠ 0 := by
      intro heq; rw [heq, Multiset.card_zero] at hcard_b; omega
    have hsub := phiMajRem_le_of_mem_boundedPartitions hlam (n₀ + 1) g l b w
    have hlen := (length_unstarredLetterPos_of_mem_multiPerms hw_b).le
    obtain ⟨_, hmem, _⟩ := mem_chooseMajPos_of_sub (g := g) (l := l) hne hsub hlen
    refine ⟨?_, ?_⟩
    · rw [phiMajWord_succ]; exact insertUnstarred_mem_multiPerms hw_b _
    · rw [phiMajRem_succ, phiMajChosenLabel, phiMajY]
      have hcard_er : ((phiMajRem (n₀ + 1) (multSum k') g l b w lam).erase
          (gMajLabel (n₀ + 1) (multSum k') g l (phiMajWord (n₀ + 1) (multSum k') g l b w lam)
            (chooseMajPos (n₀ + 1) (multSum k') g l (phiMajWord (n₀ + 1) (multSum k') g l b w lam)
              (phiMajRem (n₀ + 1) (multSum k') g l b w lam)))).card + 1 =
          (phiMajRem (n₀ + 1) (multSum k') g l b w lam).card := by
        rw [Multiset.card_erase_of_mem hmem, Nat.pred_eq_sub_one]
        exact Nat.sub_add_cancel (Multiset.card_pos_iff_exists_mem.mpr ⟨_, hmem⟩)
      omega

/-- Multipermutation membership of intermediate words $w^{(b)}$ for `b ≤ a`. -/
theorem phiMajWord_mem_multiPerms {n₀ a g l : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms k') {lam : Fin a → ℕ} (hlam : lam ∈ boundedPartitions a (multSum k'))
    {b : ℕ} (hb : b ≤ a) :
    phiMajWord (n₀ + 1) (multSum k') g l b w lam ∈ multiPerms (Fin.snoc k' b) :=
  (phiMajWord_mem_and_card_rem hw hlam b hb).1

/-- Multipermutation membership of the final image $\Phi^{\mathrm{maj}}_{g, \ell}(w, \lambda)$. -/
theorem phiMaj_mem_multiPerms {n₀ a g l : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms k') {lam : Fin a → ℕ} (hlam : lam ∈ boundedPartitions a (multSum k')) :
    phiMaj (n₀ + 1) (multSum k') g l w lam ∈ multiPerms (Fin.snoc k' a) :=
  phiMajWord_mem_multiPerms hw hlam le_rfl

private lemma phiMaj_choose_props {n₀ a g l : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms k') {lam : Fin a → ℕ} (hlam : lam ∈ boundedPartitions a (multSum k'))
    {b : ℕ} (hb : b < a) :
    phiMajY (n₀ + 1) (multSum k') g l b w lam ∈ Finset.Icc 1 (multSum k' + 1) ∧
      phiMajChosenLabel (n₀ + 1) (multSum k') g l b w lam ∈
        phiMajRem (n₀ + 1) (multSum k') g l b w lam ∧
      ∀ r ∈ Finset.Icc 1 (multSum k' + 1),
        gMajLabel (n₀ + 1) (multSum k') g l
          (phiMajWord (n₀ + 1) (multSum k') g l b w lam) r ∈
          phiMajRem (n₀ + 1) (multSum k') g l b w lam →
          r ≤ phiMajY (n₀ + 1) (multSum k') g l b w lam := by
  obtain ⟨hw_b, hcard_b⟩ := phiMajWord_mem_and_card_rem (g := g) (l := l) hw hlam b hb.le
  have hne : phiMajRem (n₀ + 1) (multSum k') g l b w lam ≠ 0 := by
    intro heq; rw [heq, Multiset.card_zero] at hcard_b; omega
  exact mem_chooseMajPos_of_sub hne
    (phiMajRem_le_of_mem_boundedPartitions hlam (n₀ + 1) g l b w)
    (length_unstarredLetterPos_of_mem_multiPerms hw_b).le

/-- Every selected space index $y_b$ (`b < a`) lies in `[1, m' + 1]`. -/
theorem phiMajY_bounds {n₀ a g l : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms k') {lam : Fin a → ℕ} (hlam : lam ∈ boundedPartitions a (multSum k'))
    {b : ℕ} (hb : b < a) :
    1 ≤ phiMajY (n₀ + 1) (multSum k') g l b w lam ∧
      phiMajY (n₀ + 1) (multSum k') g l b w lam ≤ multSum k' + 1 :=
  Finset.mem_Icc.mp (phiMaj_choose_props hw hlam hb).1

/-- At every step `b < a`, the chosen label $a^{(b)}_{y_b}$ belongs to $\lambda^{(b)}$. -/
theorem phiMajChosenLabel_mem_rem {n₀ a g l : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms k') {lam : Fin a → ℕ} (hlam : lam ∈ boundedPartitions a (multSum k'))
    {b : ℕ} (hb : b < a) :
    phiMajChosenLabel (n₀ + 1) (multSum k') g l b w lam ∈
      phiMajRem (n₀ + 1) (multSum k') g l b w lam :=
  (phiMaj_choose_props hw hlam hb).2.1

/-- Maximality of $y_b$: any space `1 ≤ r ≤ m' + 1` whose label belongs to $\lambda^{(b)}$
satisfies `r ≤ y_b`. -/
theorem phiMajY_ge_of_mem_rem {n₀ a g l : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms k') {lam : Fin a → ℕ} (hlam : lam ∈ boundedPartitions a (multSum k'))
    {b : ℕ} (hb : b < a) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ multSum k' + 1)
    (hmem : gMajLabel (n₀ + 1) (multSum k') g l (phiMajWord (n₀ + 1) (multSum k') g l b w lam) r ∈
      phiMajRem (n₀ + 1) (multSum k') g l b w lam) :
    r ≤ phiMajY (n₀ + 1) (multSum k') g l b w lam :=
  (phiMaj_choose_props hw hlam hb).2.2 r (Finset.mem_Icc.mpr ⟨hr1, hr2⟩) hmem

/-- Across all `a` steps, the list of chosen labels
$(a^{(0)}_{y_0}, \dots, a^{(a - 1)}_{y_{a - 1}})$ is a permutation of `List.ofFn lam`. -/
theorem perm_map_phiMajChosenLabel_ofFn {n₀ a g l : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hw : w ∈ multiPerms k') {lam : Fin a → ℕ} (hlam : lam ∈ boundedPartitions a (multSum k')) :
    ((List.finRange a).map fun i : Fin a ↦
      phiMajChosenLabel (n₀ + 1) (multSum k') g l i.1 w lam).Perm (List.ofFn lam) := by
  let n := n₀ + 1
  let m' := multSum k'
  let lbl : ℕ → ℕ := fun b ↦ phiMajChosenLabel n m' g l b w lam
  have hrem : ∀ b, b ≤ a →
      phiMajRem n m' g l b w lam + ((List.finRange b).map fun i : Fin b ↦ lbl i.1 : List ℕ) =
        (List.ofFn lam : Multiset ℕ) := by
    intro b
    induction b with
    | zero => intro _; simp [phiMajRem_zero]
    | succ b ih =>
      intro hb
      have hmem := phiMajChosenLabel_mem_rem (g := g) (l := l) hw hlam (by omega : b < a)
      have hcons : lbl b ::ₘ phiMajRem n m' g l (b + 1) w lam = phiMajRem n m' g l b w lam := by
        change phiMajChosenLabel n m' g l b w lam ::ₘ
          phiMajRem n m' g l (b + 1) w lam = phiMajRem n m' g l b w lam
        rw [phiMajRem_succ]; exact Multiset.cons_erase hmem
      have htail : (((List.finRange (b + 1)).map fun i : Fin (b + 1) ↦ lbl i.1 : List ℕ) :
          Multiset ℕ) = lbl b ::ₘ
            (((List.finRange b).map fun i : Fin b ↦ lbl i.1 : List ℕ) : Multiset ℕ) := by
        rw [List.finRange_succ_last, List.map_append, List.map_singleton]
        simp only [Fin.val_last, Fin.val_castSucc, List.map_map, Function.comp_def,
          ← Multiset.coe_add, Multiset.coe_singleton]
        rw [add_comm, Multiset.singleton_add]
      have hrearr : phiMajRem n m' g l (b + 1) w lam +
          (lbl b ::ₘ (((List.finRange b).map fun i : Fin b ↦ lbl i.1 : List ℕ) : Multiset ℕ)) =
          (lbl b ::ₘ phiMajRem n m' g l (b + 1) w lam) +
            (((List.finRange b).map fun i : Fin b ↦ lbl i.1 : List ℕ) : Multiset ℕ) := by
        rw [Multiset.cons_add, add_comm (phiMajRem n m' g l (b + 1) w lam), Multiset.cons_add]
        exact congrArg _ (add_comm _ _)
      rw [htail, hrearr, hcons]
      exact ih (by omega)
  have hrem_a : phiMajRem n m' g l a w lam = 0 := by
    rw [← Multiset.card_eq_zero]
    exact (phiMajWord_mem_and_card_rem (g := g) (l := l) hw hlam a le_rfl).2 |>.trans
      (Nat.sub_self a)
  rw [← Multiset.coe_eq_coe]
  simpa [hrem_a] using hrem a le_rfl

private lemma chooseMajPos_eq_of_mem_list {n m' g l : ℕ} {w : List ℕ} {L : List ℕ} {y : ℕ}
    (hy1 : 1 ≤ y) (hy2 : y ≤ m' + 1)
    (hmem : gMajLabel n m' g l w y ∈ L)
    (hmax : ∀ r ∈ Finset.Icc 1 (m' + 1), gMajLabel n m' g l w r ∈ L → r ≤ y) :
    chooseMajPos n m' g l w (L : Multiset ℕ) = y := by
  rw [chooseMajPos_def]
  apply le_antisymm
  · refine Finset.sup_le fun r hr ↦ ?_
    obtain ⟨hrI, hrm⟩ := Finset.mem_filter.mp hr
    exact hmax r hrI (Multiset.mem_coe.mp hrm)
  · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hy1, hy2⟩, Multiset.mem_coe.mpr hmem⟩)

private lemma chooseMajPos_of_tuple_eq {n m' g l : ℕ} {w : List ℕ} {T L : List ℕ} {y : ℕ}
    (hT : List.ofFn (gMajLabelTuple n m' g l w) = T)
    (hy1 : 1 ≤ y) (hy2 : y ≤ m' + 1)
    (hmem : T.getD (y - 1) 0 ∈ L)
    (hmax : ∀ i : Fin (m' + 1), T.getD i.1 0 ∈ L → i.1 + 1 ≤ y) :
    chooseMajPos n m' g l w (L : Multiset ℕ) = y := by
  have hget (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ m' + 1) :
      gMajLabel n m' g l w r = T.getD (r - 1) 0 := by
    have hr_lt : r - 1 < (List.ofFn (gMajLabelTuple n m' g l w)).length := by
      rw [List.length_ofFn]; omega
    rw [← hT, List.getD_eq_getElem _ 0 hr_lt, List.getElem_ofFn, gMajLabelTuple_apply]
    congr 1; dsimp; omega
  refine chooseMajPos_eq_of_mem_list hy1 hy2 (hget y hy1 hy2 ▸ hmem) fun r hrI hrm ↦ ?_
  obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hrI
  have hr_lt : r - 1 < m' + 1 := by omega
  have h := hmax ⟨r - 1, hr_lt⟩ (by simpa [hget r hr1 hr2] using hrm)
  dsimp at h; omega

private lemma ofFn_gMajLabelTuple_eq_of_eval {n m' g l : ℕ} {w : List ℕ} {T : List ℕ}
    (hTlen : T.length = m' + 1)
    (heval : ∀ i : Fin (m' + 1), gMajLabel n m' g l w (i.1 + 1) = T[i.1]'(by omega)) :
    List.ofFn (gMajLabelTuple n m' g l w) = T :=
  List.ext_getElem (by rw [List.length_ofFn, hTlen]) fun i hi _ ↦ by
    have hi' : i < m' + 1 := by simpa [List.length_ofFn] using hi
    rw [List.getElem_ofFn, gMajLabelTuple_apply]
    exact heval ⟨i, hi'⟩

private lemma majSpecialSet_eq_of_list (n g l : ℕ) (w L : List ℕ)
    (h : (((List.finRange w.length).filter fun idx : Fin w.length ↦
      decide ((1 ≤ (idx : ℕ) ∧
          w[idx.1] + g ≤ w[idx.1 - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.2) ∧
            l ≤ w[idx.1]) ∨
        (w[idx.1] < l ∨ (n < w[idx.1] + g ∧ w[idx.1] < n)))).map
      fun idx : Fin w.length ↦ (idx : ℕ) + 1) = L) :
    majSpecialSet n g l w = L.toFinset := by
  rw [majSpecialSet_def, h]

private lemma unstarredSpecialSet_filter_eq {n g l : ℕ} {w : List ℕ}
    {S : Finset ℕ} (hS : majSpecialSet n g l w = S)
    (L : List ℕ)
    (hL : (((List.finRange (unstarredLetterPos n w).length).filter fun idx ↦
        decide ((unstarredLetterPos n w)[idx.1] + 1 ∈ S)).map (fun idx ↦ idx.1 + 1)) = L) :
    unstarredSpecialSet n g l w = L.toFinset := by
  ext r
  rw [mem_unstarredSpecialSet_iff, hS, ← hL, List.mem_toFinset, List.mem_map]
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨hr1, hr2, hmem⟩
    refine ⟨⟨r - 1, by omega⟩, ?_, by dsimp; omega⟩
    simpa [Nat.sub_add_cancel hr1] using hmem
  · rintro ⟨idx, hmem, rfl⟩
    exact ⟨Nat.succ_pos _, idx.2, by simpa using hmem⟩

private lemma example_phiMaj_init :
    ([4, 1, 5, 1, 6, 5, 2, 4, 1, 3] : List ℕ) ∈
        multiPerms (![3, 1, 1, 2, 2, 1] : Fin 6 → ℕ) ∧
      (![9, 9, 6, 3] : Fin 4 → ℕ) ∈
        boundedPartitions 4 (multSum (![3, 1, 1, 2, 2, 1] : Fin 6 → ℕ)) := by
  have hw : ([4, 1, 5, 1, 6, 5, 2, 4, 1, 3] : List ℕ) ∈
      multiPerms (![3, 1, 1, 2, 2, 1] : Fin 6 → ℕ) :=
    mem_multiPerms_iff_count.mpr ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hm' : multSum (![3, 1, 1, 2, 2, 1] : Fin 6 → ℕ) = 10 := by
    rw [multSum_def, Fin.sum_univ_def]; decide
  refine ⟨hw, ?_⟩
  rw [mem_boundedPartitions_iff, hm']
  exact ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i ↦ by fin_cases i <;> decide⟩

private lemma example_phiMaj_step0 :
    let w : List ℕ := [4, 1, 5, 1, 6, 5, 2, 4, 1, 3]
    let lam : Fin 4 → ℕ := ![9, 9, 6, 3]
    List.ofFn (gMajLabelTuple 7 10 2 3 (phiMajWord 7 10 2 3 0 w lam)) =
        [6, 5, 7, 4, 3, 8, 2, 9, 1, 10, 0] ∧
      phiMajY 7 10 2 3 0 w lam = 8 ∧
      phiMajChosenLabel 7 10 2 3 0 w lam = 9 ∧
      phiMajWord 7 10 2 3 1 w lam = [4, 1, 5, 1, 6, 5, 2, 7, 4, 1, 3] ∧
      phiMajRem 7 10 2 3 1 w lam = ([9, 6, 3] : List ℕ) := by
  dsimp only
  set w : List ℕ := [4, 1, 5, 1, 6, 5, 2, 4, 1, 3]
  set lam : Fin 4 → ℕ := ![9, 9, 6, 3]
  have h0w : phiMajWord 7 10 2 3 0 w lam = [4, 1, 5, 1, 6, 5, 2, 4, 1, 3] := rfl
  have h0r : phiMajRem 7 10 2 3 0 w lam = ([9, 9, 6, 3] : List ℕ) := by decide
  have h0S : majSpecialSet 7 2 3 [4, 1, 5, 1, 6, 5, 2, 4, 1, 3] =
      ({2, 4, 5, 7, 9} : Finset ℕ) := by
    simpa using majSpecialSet_eq_of_list 7 2 3 [4, 1, 5, 1, 6, 5, 2, 4, 1, 3] [2, 4, 5, 7, 9]
      (by decide)
  have h0U : unstarredSpecialSet 7 2 3 [4, 1, 5, 1, 6, 5, 2, 4, 1, 3] =
      ({2, 4, 5, 7, 9} : Finset ℕ) := by
    simpa using unstarredSpecialSet_filter_eq h0S [2, 4, 5, 7, 9] (by decide)
  have h0T : List.ofFn (gMajLabelTuple 7 10 2 3 [4, 1, 5, 1, 6, 5, 2, 4, 1, 3]) =
      [6, 5, 7, 4, 3, 8, 2, 9, 1, 10, 0] :=
    ofFn_gMajLabelTuple_eq_of_eval rfl fun i ↦ by
      rw [gMajLabel_def, h0U]; fin_cases i <;> decide
  have h0y : phiMajY 7 10 2 3 0 w lam = 8 := by
    rw [phiMajY, h0w, h0r]
    exact chooseMajPos_of_tuple_eq h0T (by decide) (by decide) (by decide) (by decide)
  have h0l : phiMajChosenLabel 7 10 2 3 0 w lam = 9 := by
    rw [phiMajChosenLabel, h0w, h0y, gMajLabel_def, h0U]; decide
  have h1w : phiMajWord 7 10 2 3 1 w lam = [4, 1, 5, 1, 6, 5, 2, 7, 4, 1, 3] := by
    rw [phiMajWord_succ, h0w, h0y]; decide
  have h1r : phiMajRem 7 10 2 3 1 w lam = ([9, 6, 3] : List ℕ) := by
    rw [phiMajRem_succ, h0r, h0l]; rfl
  exact ⟨h0w.symm ▸ h0T, h0y, h0l, h1w, h1r⟩

private lemma example_phiMaj_step1 {w : List ℕ} {lam : Fin 4 → ℕ}
    (h1w : phiMajWord 7 10 2 3 1 w lam = [4, 1, 5, 1, 6, 5, 2, 7, 4, 1, 3])
    (h1r : phiMajRem 7 10 2 3 1 w lam = ([9, 6, 3] : List ℕ)) :
    List.ofFn (gMajLabelTuple 7 10 2 3 (phiMajWord 7 10 2 3 1 w lam)) =
        [7, 6, 8, 5, 4, 9, 3, 2, 1, 10, 0] ∧
      phiMajY 7 10 2 3 1 w lam = 7 ∧
      phiMajChosenLabel 7 10 2 3 1 w lam = 3 ∧
      phiMajWord 7 10 2 3 2 w lam = [4, 1, 5, 1, 6, 5, 7, 2, 7, 4, 1, 3] ∧
      phiMajRem 7 10 2 3 2 w lam = ([9, 6] : List ℕ) := by
  have h1S : majSpecialSet 7 2 3 [4, 1, 5, 1, 6, 5, 2, 7, 4, 1, 3] =
      ({2, 4, 5, 7, 9, 10} : Finset ℕ) := by
    simpa using majSpecialSet_eq_of_list 7 2 3 [4, 1, 5, 1, 6, 5, 2, 7, 4, 1, 3]
      [2, 4, 5, 7, 9, 10] (by decide)
  have h1U : unstarredSpecialSet 7 2 3 [4, 1, 5, 1, 6, 5, 2, 7, 4, 1, 3] =
      ({2, 4, 5, 7, 8, 9} : Finset ℕ) := by
    simpa using unstarredSpecialSet_filter_eq h1S [2, 4, 5, 7, 8, 9] (by decide)
  have h1T : List.ofFn (gMajLabelTuple 7 10 2 3 [4, 1, 5, 1, 6, 5, 2, 7, 4, 1, 3]) =
      [7, 6, 8, 5, 4, 9, 3, 2, 1, 10, 0] :=
    ofFn_gMajLabelTuple_eq_of_eval rfl fun i ↦ by
      rw [gMajLabel_def, h1U]; fin_cases i <;> decide
  have h1y : phiMajY 7 10 2 3 1 w lam = 7 := by
    rw [phiMajY, h1w, h1r]
    exact chooseMajPos_of_tuple_eq h1T (by decide) (by decide) (by decide) (by decide)
  have h1l : phiMajChosenLabel 7 10 2 3 1 w lam = 3 := by
    rw [phiMajChosenLabel, h1w, h1y, gMajLabel_def, h1U]; decide
  have h2w : phiMajWord 7 10 2 3 2 w lam = [4, 1, 5, 1, 6, 5, 7, 2, 7, 4, 1, 3] := by
    rw [phiMajWord_succ, h1w, h1y]; decide
  have h2r : phiMajRem 7 10 2 3 2 w lam = ([9, 6] : List ℕ) := by
    rw [phiMajRem_succ, h1r, h1l]; rfl
  exact ⟨h1w.symm ▸ h1T, h1y, h1l, h2w, h2r⟩

private lemma example_phiMaj_step2 {w : List ℕ} {lam : Fin 4 → ℕ}
    (h2w : phiMajWord 7 10 2 3 2 w lam = [4, 1, 5, 1, 6, 5, 7, 2, 7, 4, 1, 3])
    (h2r : phiMajRem 7 10 2 3 2 w lam = ([9, 6] : List ℕ)) :
    List.ofFn (gMajLabelTuple 7 10 2 3 (phiMajWord 7 10 2 3 2 w lam)) =
        [7, 6, 8, 5, 4, 9, 3, 2, 1, 10, 0] ∧
      phiMajY 7 10 2 3 2 w lam = 6 ∧
      phiMajChosenLabel 7 10 2 3 2 w lam = 9 ∧
      phiMajWord 7 10 2 3 3 w lam = [4, 1, 5, 1, 6, 7, 5, 7, 2, 7, 4, 1, 3] ∧
      phiMajRem 7 10 2 3 3 w lam = ([6] : List ℕ) := by
  have h2S : majSpecialSet 7 2 3 [4, 1, 5, 1, 6, 5, 7, 2, 7, 4, 1, 3] =
      ({2, 4, 5, 8, 10, 11} : Finset ℕ) := by
    simpa using majSpecialSet_eq_of_list 7 2 3 [4, 1, 5, 1, 6, 5, 7, 2, 7, 4, 1, 3]
      [2, 4, 5, 8, 10, 11] (by decide)
  have h2U : unstarredSpecialSet 7 2 3 [4, 1, 5, 1, 6, 5, 7, 2, 7, 4, 1, 3] =
      ({2, 4, 5, 7, 8, 9} : Finset ℕ) := by
    simpa using unstarredSpecialSet_filter_eq h2S [2, 4, 5, 7, 8, 9] (by decide)
  have h2T : List.ofFn (gMajLabelTuple 7 10 2 3 [4, 1, 5, 1, 6, 5, 7, 2, 7, 4, 1, 3]) =
      [7, 6, 8, 5, 4, 9, 3, 2, 1, 10, 0] :=
    ofFn_gMajLabelTuple_eq_of_eval rfl fun i ↦ by
      rw [gMajLabel_def, h2U]; fin_cases i <;> decide
  have h2y : phiMajY 7 10 2 3 2 w lam = 6 := by
    rw [phiMajY, h2w, h2r]
    exact chooseMajPos_of_tuple_eq h2T (by decide) (by decide) (by decide) (by decide)
  have h2l : phiMajChosenLabel 7 10 2 3 2 w lam = 9 := by
    rw [phiMajChosenLabel, h2w, h2y, gMajLabel_def, h2U]; decide
  have h3w : phiMajWord 7 10 2 3 3 w lam = [4, 1, 5, 1, 6, 7, 5, 7, 2, 7, 4, 1, 3] := by
    rw [phiMajWord_succ, h2w, h2y]; decide
  have h3r : phiMajRem 7 10 2 3 3 w lam = ([6] : List ℕ) := by
    rw [phiMajRem_succ, h2r, h2l]; rfl
  exact ⟨h2w.symm ▸ h2T, h2y, h2l, h3w, h3r⟩

private lemma example_phiMaj_step3 {w : List ℕ} {lam : Fin 4 → ℕ}
    (h3w : phiMajWord 7 10 2 3 3 w lam = [4, 1, 5, 1, 6, 7, 5, 7, 2, 7, 4, 1, 3])
    (h3r : phiMajRem 7 10 2 3 3 w lam = ([6] : List ℕ)) :
    List.ofFn (gMajLabelTuple 7 10 2 3 (phiMajWord 7 10 2 3 3 w lam)) =
        [8, 7, 9, 6, 5, 4, 3, 2, 1, 10, 0] ∧
      phiMajY 7 10 2 3 3 w lam = 4 ∧
      phiMajChosenLabel 7 10 2 3 3 w lam = 6 ∧
      phiMaj 7 10 2 3 w lam = [4, 1, 5, 7, 1, 6, 7, 5, 7, 2, 7, 4, 1, 3] := by
  have h3S : majSpecialSet 7 2 3 [4, 1, 5, 1, 6, 7, 5, 7, 2, 7, 4, 1, 3] =
      ({2, 4, 5, 7, 9, 11, 12} : Finset ℕ) := by
    simpa using majSpecialSet_eq_of_list 7 2 3 [4, 1, 5, 1, 6, 7, 5, 7, 2, 7, 4, 1, 3]
      [2, 4, 5, 7, 9, 11, 12] (by decide)
  have h3U : unstarredSpecialSet 7 2 3 [4, 1, 5, 1, 6, 7, 5, 7, 2, 7, 4, 1, 3] =
      ({2, 4, 5, 6, 7, 8, 9} : Finset ℕ) := by
    simpa using unstarredSpecialSet_filter_eq h3S [2, 4, 5, 6, 7, 8, 9] (by decide)
  have h3T : List.ofFn (gMajLabelTuple 7 10 2 3 [4, 1, 5, 1, 6, 7, 5, 7, 2, 7, 4, 1, 3]) =
      [8, 7, 9, 6, 5, 4, 3, 2, 1, 10, 0] :=
    ofFn_gMajLabelTuple_eq_of_eval rfl fun i ↦ by
      rw [gMajLabel_def, h3U]; fin_cases i <;> decide
  have h3y : phiMajY 7 10 2 3 3 w lam = 4 := by
    rw [phiMajY, h3w, h3r]
    exact chooseMajPos_of_tuple_eq h3T (by decide) (by decide) (by decide) (by decide)
  have h3l : phiMajChosenLabel 7 10 2 3 3 w lam = 6 := by
    rw [phiMajChosenLabel, h3w, h3y, gMajLabel_def, h3U]; decide
  have h4w : phiMaj 7 10 2 3 w lam = [4, 1, 5, 7, 1, 6, 7, 5, 7, 2, 7, 4, 1, 3] := by
    rw [phiMaj_def, phiMajWord_succ, h3w, h3y]; decide
  exact ⟨h3w.symm ▸ h3T, h3y, h3l, h4w⟩

/-- Worked four-step insertion table of $\Phi^{\mathrm{maj}}_{2, 3}$ on
$M = \{1^3, 2, 3, 4^2, 5^2, 6, 7^4\}$, $w = 4151652413$, and $\lambda = (9, 9, 6, 3)$, yielding
$y = (8, 7, 6, 4)$, chosen labels $(9, 3, 9, 6)$, and
$\Phi^{\mathrm{maj}}_{2, 3}(w, \lambda) = 41571675727413$. -/
theorem example_phiMaj_4151652413 :
    let k' : Fin 6 → ℕ := ![3, 1, 1, 2, 2, 1]
    let w : List ℕ := [4, 1, 5, 1, 6, 5, 2, 4, 1, 3]
    let lam : Fin 4 → ℕ := ![9, 9, 6, 3]
    w ∈ multiPerms k' ∧
      lam ∈ boundedPartitions 4 (multSum k') ∧
      List.ofFn (gMajLabelTuple 7 10 2 3 (phiMajWord 7 10 2 3 0 w lam)) =
        [6, 5, 7, 4, 3, 8, 2, 9, 1, 10, 0] ∧
      phiMajY 7 10 2 3 0 w lam = 8 ∧
      phiMajChosenLabel 7 10 2 3 0 w lam = 9 ∧
      phiMajWord 7 10 2 3 1 w lam = [4, 1, 5, 1, 6, 5, 2, 7, 4, 1, 3] ∧
      List.ofFn (gMajLabelTuple 7 10 2 3 (phiMajWord 7 10 2 3 1 w lam)) =
        [7, 6, 8, 5, 4, 9, 3, 2, 1, 10, 0] ∧
      phiMajY 7 10 2 3 1 w lam = 7 ∧
      phiMajChosenLabel 7 10 2 3 1 w lam = 3 ∧
      phiMajWord 7 10 2 3 2 w lam = [4, 1, 5, 1, 6, 5, 7, 2, 7, 4, 1, 3] ∧
      List.ofFn (gMajLabelTuple 7 10 2 3 (phiMajWord 7 10 2 3 2 w lam)) =
        [7, 6, 8, 5, 4, 9, 3, 2, 1, 10, 0] ∧
      phiMajY 7 10 2 3 2 w lam = 6 ∧
      phiMajChosenLabel 7 10 2 3 2 w lam = 9 ∧
      phiMajWord 7 10 2 3 3 w lam = [4, 1, 5, 1, 6, 7, 5, 7, 2, 7, 4, 1, 3] ∧
      List.ofFn (gMajLabelTuple 7 10 2 3 (phiMajWord 7 10 2 3 3 w lam)) =
        [8, 7, 9, 6, 5, 4, 3, 2, 1, 10, 0] ∧
      phiMajY 7 10 2 3 3 w lam = 4 ∧
      phiMajChosenLabel 7 10 2 3 3 w lam = 6 ∧
      phiMaj 7 10 2 3 w lam = [4, 1, 5, 7, 1, 6, 7, 5, 7, 2, 7, 4, 1, 3] := by
  dsimp only
  obtain ⟨hw, hlam⟩ := example_phiMaj_init
  obtain ⟨h0T, h0y, h0l, h1w, h1r⟩ := example_phiMaj_step0
  obtain ⟨h1T, h1y, h1l, h2w, h2r⟩ := example_phiMaj_step1 h1w h1r
  obtain ⟨h2T, h2y, h2l, h3w, h3r⟩ := example_phiMaj_step2 h2w h2r
  obtain ⟨h3T, h3y, h3l, h4w⟩ := example_phiMaj_step3 h3w h3r
  exact ⟨hw, hlam, h0T, h0y, h0l, h1w, h1T, h1y, h1l, h2w, h2T, h2y, h2l, h3w, h3T, h3y, h3l, h4w⟩

end PhiMajAlgorithm

/-! ### 2. Insertion-Position Monotonicity, Leftmost Deletion, and Step Invariants -/

section PhiMajStepInvariants

/-- Weak decrease of chosen insertion spaces $y_{b + 1} \le y_b$ across consecutive steps. -/
theorem phiMajY_succ_le {n₀ a g l : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hg : 1 ≤ g) (hgl : g + l ≤ n₀ + 1) (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) {b : ℕ} (hb : b + 1 < a) :
    phiMajY (n₀ + 1) (multSum k') g l (b + 1) w lam ≤
      phiMajY (n₀ + 1) (multSum k') g l b w lam := by
  set n := n₀ + 1; set m' := multSum k'
  set wb := phiMajWord n m' g l b w lam
  set wb1 := phiMajWord n m' g l (b + 1) w lam
  set yb := phiMajY n m' g l b w lam
  set yb1 := phiMajY n m' g l (b + 1) w lam
  have hwb := phiMajWord_mem_multiPerms (g := g) (l := l) hw hlam (by omega : b ≤ a)
  have hyb := phiMajY_bounds (g := g) (l := l) hw hlam (by omega : b < a)
  have hyb1 := phiMajY_bounds (g := g) (l := l) hw hlam hb
  have hlbl_mem : gMajLabel n m' g l wb1 yb1 ∈ phiMajRem n m' g l (b + 1) w lam :=
    phiMajChosenLabel_mem_rem hw hlam hb
  have hlbl_mem_b : gMajLabel n m' g l wb1 yb1 ∈ phiMajRem n m' g l b w lam := by
    rw [phiMajRem_succ] at hlbl_mem; exact Multiset.mem_of_mem_erase hlbl_mem
  have himg := image_Icc_gMajLabel_insertUnstarred (g := g) (l := l) hg hgl hwb hyb.1 hyb.2
  rw [← phiMajWord_succ] at himg
  have hc_img_b : gMajLabel n m' g l wb1 yb1 ∈
      (Finset.Icc 1 (m' + 1)).image (gMajLabel n m' g l wb) := by
    rw [image_Icc_gMajLabel (length_unstarredLetterPos_of_mem_multiPerms hwb).le]
    exact phiMajRem_le_of_mem_boundedPartitions hlam n g l b w _ hlbl_mem_b
  obtain ⟨r, hrI, hr_eq⟩ := Finset.mem_image.mp hc_img_b
  obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hrI
  have hry : r ≤ yb := phiMajY_ge_of_mem_rem hw hlam (by omega : b < a) hr1 hr2
    (hr_eq.symm ▸ hlbl_mem_b)
  have hc_in_yb : gMajLabel n m' g l wb1 yb1 ∈
      (Finset.Icc 1 yb).image (gMajLabel n m' g l wb1) := by
    rw [himg]; exact Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, hry⟩, hr_eq⟩
  obtain ⟨r', hr'I, hr'_eq⟩ := Finset.mem_image.mp hc_in_yb
  obtain ⟨hr'1, hr'y⟩ := Finset.mem_Icc.mp hr'I
  have hr'_eq_yb1 : r' = yb1 := injOn_gMajLabel_Icc n m' g l wb1
    (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hr'1, hr'y.trans hyb.2⟩))
    (Finset.mem_coe.mpr (Finset.mem_Icc.mpr hyb1)) hr'_eq
  omega

private lemma unstarredSpaceIdx_insertUnstarred_lt {n : ℕ} {w : List ℕ} {y r : ℕ}
    (hy1 : 1 ≤ y) (hy2 : y ≤ (unstarredLetterPos n w).length + 1)
    (hr1 : 1 ≤ r) (hr_lt : r < y) :
    unstarredSpaceIdx n (insertUnstarred n w y) r = unstarredSpaceIdx n w r := by
  have hlen : (unstarredLetterPos n (insertUnstarred n w y)).length =
      (unstarredLetterPos n w).length := by
    simp [length_unstarredLetterPos, (perm_insertUnstarred n w y).countP_eq]
  have hr_idx : r - 1 < (unstarredLetterPos n w).length := by omega
  rw [unstarredSpaceIdx_def, dite_eq_left (hlen ▸ hr_idx), unstarredSpaceIdx_def,
    dite_eq_left hr_idx, getElem_unstarredLetterPos_insertUnstarred n w hy1 hy2 (r - 1) hr_idx,
    ite_eq_left (by omega)]

private lemma count_take_unstarredSpaceIdx_insertUnstarred_eq_zero {n : ℕ} {w : List ℕ}
    {y r : ℕ} (hy1 : 1 ≤ y) (hy2 : y ≤ (unstarredLetterPos n w).length + 1)
    (hr1 : 1 ≤ r) (hr_lt : r < y)
    (hz : (w.take (unstarredSpaceIdx n w r)).count n = 0) :
    ((insertUnstarred n w y).take
      (unstarredSpaceIdx n (insertUnstarred n w y) r)).count n = 0 := by
  set p := unstarredSpaceIdx n w y
  set q := unstarredSpaceIdx n w r
  have hq_le_p : q ≤ p := by
    have hq_idx : r - 1 < (unstarredLetterPos n w).length := by omega
    rw [show q = unstarredSpaceIdx n w r from rfl, unstarredSpaceIdx_def, dite_eq_left hq_idx]
    rcases eq_or_lt_of_le hy2 with rfl | hylt
    · rw [show p = unstarredSpaceIdx n w ((unstarredLetterPos n w).length + 1) from rfl,
        unstarredSpaceIdx_def, dite_eq_right (by omega)]
      exact (getElem_unstarredLetterPos_lt n w (r - 1) hq_idx).le
    · have hp_idx : y - 1 < (unstarredLetterPos n w).length := by omega
      rw [show p = unstarredSpaceIdx n w y from rfl, unstarredSpaceIdx_def, dite_eq_left hp_idx]
      exact (strictMono_unstarredLetterPos n w (by omega) hp_idx).le
  have htake : (insertUnstarred n w y).take q = w.take q := by
    have hq_len : q ≤ (w.take p).length := by
      rw [List.length_take, Nat.min_eq_left (unstarredSpaceIdx_le_length n w y)]; exact hq_le_p
    rw [insertUnstarred_eq_take_append_cons_drop n w hy1 hy2, List.take_append_of_le_length hq_len,
      List.take_take, Nat.min_eq_left hq_le_p]
  rw [unstarredSpaceIdx_insertUnstarred_lt hy1 hy2 hr1 hr_lt, htake]; exact hz

/-- Prefix-`n` absence invariant: in $w^{(b)}$, the letter `n₀ + 1` never occurs strictly before
`unstarredSpaceIdx (n₀ + 1) w^{(b)} y_{b - 1}` (for `0 < b`), and never occurs at all at `b = 0`.
-/
theorem count_take_phiMajWord_lt {n₀ a g l : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hg : 1 ≤ g) (hgl : g + l ≤ n₀ + 1) (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) :
    ∀ b, b ≤ a →
      (b = 0 → ∀ r : ℕ, 1 ≤ r → r ≤ multSum k' + 1 →
        ((phiMajWord (n₀ + 1) (multSum k') g l b w lam).take
          (unstarredSpaceIdx (n₀ + 1) (phiMajWord (n₀ + 1) (multSum k') g l b w lam) r)).count
          (n₀ + 1) = 0) ∧
      (∀ _ : 0 < b, ∀ r : ℕ, 1 ≤ r →
        r < phiMajY (n₀ + 1) (multSum k') g l (b - 1) w lam →
        ((phiMajWord (n₀ + 1) (multSum k') g l b w lam).take
          (unstarredSpaceIdx (n₀ + 1) (phiMajWord (n₀ + 1) (multSum k') g l b w lam) r)).count
          (n₀ + 1) = 0) := by
  intro b
  induction b with
  | zero =>
    intro _
    have hw_not : n₀ + 1 ∉ w := fun hmem ↦ by
      have := (mem_of_mem_multiPerms hw hmem).2; omega
    exact ⟨fun _ _ _ _ ↦ List.count_eq_zero.mpr fun hm ↦ hw_not (List.mem_of_mem_take hm),
      fun h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ b ih =>
    intro hba
    obtain ⟨ih0, ih_pos⟩ := ih (by omega)
    have hwb := phiMajWord_mem_multiPerms (g := g) (l := l) hw hlam (by omega : b ≤ a)
    have hlen_b : (unstarredLetterPos (n₀ + 1)
        (phiMajWord (n₀ + 1) (multSum k') g l b w lam)).length = multSum k' :=
      length_unstarredLetterPos_of_mem_multiPerms hwb
    have hyb := phiMajY_bounds (g := g) (l := l) hw hlam (by omega : b < a)
    refine ⟨fun h ↦ absurd h (Nat.succ_ne_zero b), fun _ r hr1 hr_lt ↦ ?_⟩
    have hr_lt' : r < phiMajY (n₀ + 1) (multSum k') g l b w lam := by
      simpa [Nat.add_sub_cancel] using hr_lt
    rw [phiMajWord_succ]
    refine count_take_unstarredSpaceIdx_insertUnstarred_eq_zero hyb.1
      (by rw [hlen_b]; exact hyb.2) hr1 hr_lt' ?_
    rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb_pos
    · exact ih0 rfl r hr1 (hr_lt'.le.trans hyb.2)
    · have hyb_le := phiMajY_succ_le (g := g) (l := l) hg hgl hw hlam (b := b - 1) (by omega)
      rw [Nat.sub_add_cancel hb_pos] at hyb_le
      exact ih_pos hb_pos r hr1 (lt_of_lt_of_le hr_lt' hyb_le)

private lemma unstarredSpaceIdx_insertUnstarred_ge {n : ℕ} {w : List ℕ} {y : ℕ}
    (hy1 : 1 ≤ y) (hy2 : y ≤ (unstarredLetterPos n w).length + 1) :
    unstarredSpaceIdx n (insertUnstarred n w y) y = unstarredSpaceIdx n w y + 1 := by
  have hlen : (unstarredLetterPos n (insertUnstarred n w y)).length =
      (unstarredLetterPos n w).length := by
    simp [length_unstarredLetterPos, (perm_insertUnstarred n w y).countP_eq]
  rcases eq_or_lt_of_le hy2 with rfl | hlt
  · rw [unstarredSpaceIdx_def, dite_eq_right (by omega), unstarredSpaceIdx_def,
      dite_eq_right (by omega), insertUnstarred_eq_take_append_cons_drop n w hy1 le_rfl,
      List.length_append, List.length_cons, List.length_take, List.length_drop]
    have := unstarredSpaceIdx_le_length n w ((unstarredLetterPos n w).length + 1); omega
  · have hy_idx : y - 1 < (unstarredLetterPos n w).length := by omega
    rw [unstarredSpaceIdx_def, dite_eq_left (hlen ▸ hy_idx),
      getElem_unstarredLetterPos_insertUnstarred n w hy1 hy2 (y - 1) hy_idx,
      ite_eq_right (lt_irrefl _), unstarredSpaceIdx_def, dite_eq_left hy_idx]

private lemma phiMajWord_prefix_block {n₀ a g l : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hg : 1 ≤ g) (hgl : g + l ≤ n₀ + 1) (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) :
    ∀ b, b < a →
      ∃ k : ℕ, ∃ u v : List ℕ, n₀ + 1 ∉ u ∧
        phiMajWord (n₀ + 1) (multSum k') g l b w lam = u ++ List.replicate k (n₀ + 1) ++ v ∧
        unstarredSpaceIdx (n₀ + 1) (phiMajWord (n₀ + 1) (multSum k') g l b w lam)
          (phiMajY (n₀ + 1) (multSum k') g l b w lam) = u.length + k := by
  intro b
  induction b with
  | zero =>
    intro _
    let n := n₀ + 1
    let m' := multSum k'
    let y0 := phiMajY n m' g l 0 w lam
    let p := unstarredSpaceIdx n w y0
    have hw_not : n ∉ w := fun hm ↦ by have := (mem_of_mem_multiPerms hw hm).2; omega
    refine ⟨0, w.take p, w.drop p, fun hm ↦ hw_not (List.mem_of_mem_take hm),
      by simp [phiMajWord_zero], ?_⟩
    rw [phiMajWord_zero, List.length_take_of_le (unstarredSpaceIdx_le_length n w y0), add_zero]
  | succ b ih =>
    intro hb1
    have hwb := phiMajWord_mem_multiPerms (g := g) (l := l) hw hlam (by omega : b ≤ a)
    have hlen_b : (unstarredLetterPos (n₀ + 1)
        (phiMajWord (n₀ + 1) (multSum k') g l b w lam)).length = multSum k' :=
      length_unstarredLetterPos_of_mem_multiPerms hwb
    have hyb := phiMajY_bounds (g := g) (l := l) hw hlam (by omega : b < a)
    have hyb1 := phiMajY_bounds (g := g) (l := l) hw hlam hb1
    have hy_le := phiMajY_succ_le (g := g) (l := l) hg hgl hw hlam hb1
    rcases eq_or_lt_of_le hy_le with heq | hlt
    · obtain ⟨k, u, v, hu, hwb_eq, hp⟩ := ih (by omega)
      have hins : phiMajWord (n₀ + 1) (multSum k') g l (b + 1) w lam =
          u ++ List.replicate (k + 1) (n₀ + 1) ++ v := by
        rw [phiMajWord_succ,
          insertUnstarred_eq_take_append_cons_drop (n₀ + 1)
            (phiMajWord (n₀ + 1) (multSum k') g l b w lam) hyb.1 (by rw [hlen_b]; exact hyb.2),
          hp, hwb_eq]
        have hlen_pre : (u ++ List.replicate k (n₀ + 1)).length = u.length + k := by simp
        rw [List.take_left' hlen_pre, List.drop_left' hlen_pre]
        simp [List.replicate_succ', List.append_assoc]
      refine ⟨k + 1, u, v, hu, hins, ?_⟩
      rw [heq, phiMajWord_succ,
        unstarredSpaceIdx_insertUnstarred_ge hyb.1 (by rw [hlen_b]; exact hyb.2), hp]
      omega
    · have hz : ((phiMajWord (n₀ + 1) (multSum k') g l (b + 1) w lam).take
          (unstarredSpaceIdx (n₀ + 1) (phiMajWord (n₀ + 1) (multSum k') g l (b + 1) w lam)
            (phiMajY (n₀ + 1) (multSum k') g l (b + 1) w lam))).count (n₀ + 1) = 0 :=
        (count_take_phiMajWord_lt hg hgl hw hlam (b + 1) (by omega)).2 (Nat.succ_pos _)
          (phiMajY (n₀ + 1) (multSum k') g l (b + 1) w lam) hyb1.1
          (by simpa [Nat.add_sub_cancel] using hlt)
      let wb1 := phiMajWord (n₀ + 1) (multSum k') g l (b + 1) w lam
      let p := unstarredSpaceIdx (n₀ + 1) wb1 (phiMajY (n₀ + 1) (multSum k') g l (b + 1) w lam)
      refine ⟨0, wb1.take p, wb1.drop p, List.count_eq_zero.mp hz, by simp [wb1, p], ?_⟩
      rw [List.length_take_of_le (unstarredSpaceIdx_le_length (n₀ + 1) wb1 _), add_zero]

/-- Leftmost-first deletion (`List.erase (n₀ + 1)`) recovers $w^{(b)}$ from $w^{(b + 1)}$ for
every $0 \le b < a$. -/
theorem erase_phiMajWord_succ {n₀ a g l : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hg : 1 ≤ g) (hgl : g + l ≤ n₀ + 1) (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) {b : ℕ} (hb : b < a) :
    (phiMajWord (n₀ + 1) (multSum k') g l (b + 1) w lam).erase (n₀ + 1) =
      phiMajWord (n₀ + 1) (multSum k') g l b w lam := by
  have hwb := phiMajWord_mem_multiPerms (g := g) (l := l) hw hlam (by omega : b ≤ a)
  have hlen_b : (unstarredLetterPos (n₀ + 1)
      (phiMajWord (n₀ + 1) (multSum k') g l b w lam)).length = multSum k' :=
    length_unstarredLetterPos_of_mem_multiPerms hwb
  have hyb := phiMajY_bounds (g := g) (l := l) hw hlam hb
  obtain ⟨k, u, v, hu, hwb_eq, hp⟩ := phiMajWord_prefix_block hg hgl hw hlam b hb
  have hins : phiMajWord (n₀ + 1) (multSum k') g l (b + 1) w lam =
      u ++ List.replicate (k + 1) (n₀ + 1) ++ v := by
    rw [phiMajWord_succ,
      insertUnstarred_eq_take_append_cons_drop (n₀ + 1)
        (phiMajWord (n₀ + 1) (multSum k') g l b w lam) hyb.1 (by rw [hlen_b]; exact hyb.2),
      hp, hwb_eq]
    have hlen_pre : (u ++ List.replicate k (n₀ + 1)).length = u.length + k := by simp
    rw [List.take_left' hlen_pre, List.drop_left' hlen_pre]
    simp [List.replicate_succ', List.append_assoc]
  rw [hins, List.append_assoc, List.erase_append_right _ hu, List.replicate_succ,
    List.cons_append, List.erase_cons_head, ← List.append_assoc, ← hwb_eq]

/-- Single-step $g\mathrm{maj}_\ell$ increment along $\Phi^{\mathrm{maj}}_{g, \ell}$: for all
$0 \le b < a$, $g\mathrm{maj}_\ell(w^{(b + 1)}) = g\mathrm{maj}_\ell(w^{(b)}) + a^{(b)}_{y_b}$. -/
theorem gMaj_phiMajWord_succ {n₀ a g l : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hg : 1 ≤ g) (hgl : g + l ≤ n₀ + 1) (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) {b : ℕ} (hb : b < a) :
    gMaj g l (phiMajWord (n₀ + 1) (multSum k') g l (b + 1) w lam) =
      gMaj g l (phiMajWord (n₀ + 1) (multSum k') g l b w lam) +
        phiMajChosenLabel (n₀ + 1) (multSum k') g l b w lam := by
  let wb := phiMajWord (n₀ + 1) (multSum k') g l b w lam
  let yb := phiMajY (n₀ + 1) (multSum k') g l b w lam
  have hwb := phiMajWord_mem_multiPerms (g := g) (l := l) hw hlam (by omega : b ≤ a)
  have hyb := phiMajY_bounds (g := g) (l := l) hw hlam hb
  have hstep := gMaj_insertUnstarred (g := g) (l := l) hg hgl hwb hyb.1 hyb.2
  dsimp only at hstep
  rw [phiMajWord_succ, hstep]
  split_ifs with hle
  · rfl
  · have hlt_S : (majSpecialSet (n₀ + 1) g l wb).card <
        gMajLabel (n₀ + 1) (multSum k') g l wb yb := Nat.lt_of_not_le hle
    have hz : (wb.take (unstarredSpaceIdx (n₀ + 1) wb yb)).count (n₀ + 1) = 0 := by
      rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb_pos
      · exact (count_take_phiMajWord_lt hg hgl hw hlam 0 (by omega)).1 rfl yb hyb.1 hyb.2
      · have hy_le := phiMajY_succ_le (g := g) (l := l) hg hgl hw hlam (b := b - 1) (by omega)
        rw [Nat.sub_add_cancel hb_pos] at hy_le
        rcases eq_or_lt_of_le hy_le with heq | hlt
        · exfalso
          have hwb1 := phiMajWord_mem_multiPerms (g := g) (l := l) hw hlam (by omega : b - 1 ≤ a)
          have hy1 := phiMajY_bounds (g := g) (l := l) hw hlam (by omega : b - 1 < a)
          have hwb_eq : wb = insertUnstarred (n₀ + 1)
              (phiMajWord (n₀ + 1) (multSum k') g l (b - 1) w lam)
              (phiMajY (n₀ + 1) (multSum k') g l (b - 1) w lam) := by
            have hb_sub : b = (b - 1) + 1 := by omega
            change phiMajWord (n₀ + 1) (multSum k') g l b w lam = _
            conv_lhs => rw [hb_sub, phiMajWord_succ]
          have hwb_le : ∀ c ∈ wb, c ≤ n₀ + 1 := fun c hc ↦ (mem_of_mem_multiPerms hwb hc).2
          rw [← card_unstarredSpecialSet hg hgl hwb_le, gMajLabel_def,
            card_lt_unstarredSetLabel_iff hyb.1 hyb.2] at hlt_S
          rcases eq_or_lt_of_le hy1.2 with hym_last | hym_lt
          · have hyb_eq : yb = multSum k' + 1 := heq.trans hym_last
            have : yb ≤ multSum k' := hlt_S.1; omega
          · have hU := unstarredSpecialSet_insertUnstarred_of_le (g := g) (l := l) hwb1 hy1.1
              (Nat.le_of_lt_succ hym_lt)
            rw [← hwb_eq] at hU
            exact hlt_S.2 (heq ▸ hU ▸ Finset.mem_insert_self _ _)
        · exact (count_take_phiMajWord_lt hg hgl hw hlam b (by omega)).2 hb_pos yb hyb.1
            (by simpa [Nat.sub_add_cancel hb_pos] using hlt)
    rw [hz, add_zero]; rfl

/-- Weight additivity of $\Phi^{\mathrm{maj}}_{g, \ell}$ on `Fin.snoc k' a`:
$g\mathrm{maj}_\ell(\Phi^{\mathrm{maj}}_{g, \ell}(w, \lambda)) = g\mathrm{maj}_\ell(w) +
|\lambda|$. -/
theorem gMaj_phiMaj_snoc {n₀ a g l : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hg : 1 ≤ g) (hgl : g + l ≤ n₀ + 1) (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) :
    gMaj g l (phiMaj (n₀ + 1) (multSum k') g l w lam) = gMaj g l w + partWeight lam := by
  have hsum_step : ∀ b, b ≤ a →
      gMaj g l (phiMajWord (n₀ + 1) (multSum k') g l b w lam) =
        gMaj g l w + ∑ i : Fin b, phiMajChosenLabel (n₀ + 1) (multSum k') g l i.1 w lam := by
    intro b
    induction b with
    | zero => intro _; simp [phiMajWord_zero]
    | succ b ih =>
      intro hb
      rw [gMaj_phiMajWord_succ hg hgl hw hlam (by omega : b < a), ih (by omega),
        Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]; omega
  have hperm := perm_map_phiMajChosenLabel_ofFn (g := g) (l := l) hw hlam
  have hpart : (∑ i : Fin a, phiMajChosenLabel (n₀ + 1) (multSum k') g l i.1 w lam) =
      partWeight lam := by
    have hsum_eq := hperm.sum_eq
    rw [List.sum_ofFn, ← partWeight_def] at hsum_eq
    simpa [Fin.sum_univ_def] using hsum_eq
  rw [phiMaj_def, hsum_step a le_rfl, hpart]

/-- Single-step descent transition along $\Phi^{\mathrm{maj}}_{g, \ell}$. -/
theorem gDes_phiMajWord_succ {n₀ a g l : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hg : 1 ≤ g) (hgl : g + l ≤ n₀ + 1) (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) {b : ℕ} (hb : b < a) :
    gDes g l (phiMajWord (n₀ + 1) (multSum k') g l (b + 1) w lam) =
      if phiMajChosenLabel (n₀ + 1) (multSum k') g l b w lam ≤
          (majSpecialSet (n₀ + 1) g l (phiMajWord (n₀ + 1) (multSum k') g l b w lam)).card then
        gDes g l (phiMajWord (n₀ + 1) (multSum k') g l b w lam)
      else
        gDes g l (phiMajWord (n₀ + 1) (multSum k') g l b w lam) + 1 := by
  have hwb := phiMajWord_mem_multiPerms (g := g) (l := l) hw hlam hb.le
  have hyb := phiMajY_bounds (g := g) (l := l) hw hlam hb
  rw [phiMajWord_succ]
  exact gDes_insertUnstarred hg hgl hwb hyb.1 hyb.2

/-- Monotonicity of $g\mathrm{des}_\ell(w^{(b)})$ in the step index `b ≤ a`. -/
theorem gDes_phiMajWord_mono {n₀ a g l : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hg : 1 ≤ g) (hgl : g + l ≤ n₀ + 1) (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) {b₁ b₂ : ℕ} (h12 : b₁ ≤ b₂) (hb2 : b₂ ≤ a) :
    gDes g l (phiMajWord (n₀ + 1) (multSum k') g l b₁ w lam) ≤
      gDes g l (phiMajWord (n₀ + 1) (multSum k') g l b₂ w lam) := by
  induction b₂ with
  | zero =>
    have h0 : b₁ = 0 := by omega
    rw [h0]
  | succ b₂ ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hstep : gDes g l (phiMajWord (n₀ + 1) (multSum k') g l b₂ w lam) ≤
          gDes g l (phiMajWord (n₀ + 1) (multSum k') g l (b₂ + 1) w lam) := by
        rw [gDes_phiMajWord_succ hg hgl hw hlam (by omega : b₂ < a)]
        split_ifs <;> omega
      exact (ih (by omega) (by omega)).trans hstep

/-- Cumulative descent monotonicity $g\mathrm{des}_\ell(w) \le
g\mathrm{des}_\ell(\Phi^{\mathrm{maj}}_{g, \ell}(w, \lambda))$. -/
theorem gDes_le_gDes_phiMaj_snoc {n₀ a g l : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hg : 1 ≤ g) (hgl : g + l ≤ n₀ + 1) (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) :
    gDes g l w ≤ gDes g l (phiMaj (n₀ + 1) (multSum k') g l w lam) := by
  simpa [phiMaj_def, phiMajWord_zero] using
    gDes_phiMajWord_mono hg hgl hw hlam (Nat.zero_le a) le_rfl

end PhiMajStepInvariants

end Papers.arxiv_2601_20201
