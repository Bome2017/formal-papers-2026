module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Mogielnicki, Ken Ono, Niels Voss,
   Jujian Zhang, "A bijective proof of a partition theorem of Berkovich and Uncu",
   arXiv:2608.05142, https://arxiv.org/abs/2608.05142. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_05142/README.md.
-/

public import Papers.arxiv_2608_05142.InsertionRevExtract

/-!
# Inverse Map and Bijection Equivalence `PhiEquiv` for CGJL Map 2 (`N = 2`)

This module combines un-insertion (`uninsert`), delta-splitting (`splitExtractDelta`), reverse
iterative extraction (`revIterExtract`), and reverse pre-extraction (`revPreExtract`) to define the
explicit inverse list map `phiCGJLInvList` and partition map `PhiInvFun` for the Chen–Gao–Ji–Li
$N = 2$ bijection, proves mutual invertibility against `phiCGJLList` and `PhiFun`, constructs the
bundled equivalence `PhiEquiv : {α : n.Partition // α ∈ A1 n} ≃ {β : n.Partition // β ∈ A2 n}`,
proves the fiber restriction (`lem:Phi`), and verifies the inverse examples (`ex:Phi1`, `ex:Phi2`).

## Main declarations

- `Papers.arxiv_2608_05142.phiCGJLInvList`,
  `Papers.arxiv_2608_05142.phiCGJLInvList_spec`: list-level inverse CGJL map `Phi⁻¹` and its
  well-definedness and sum-preservation specification.
- `Papers.arxiv_2608_05142.phiCGJLInvList_phiCGJLList`,
  `Papers.arxiv_2608_05142.phiCGJLList_phiCGJLInvList`: mutual invertibility at list level.
- `Papers.arxiv_2608_05142.PhiInvFun`, `Papers.arxiv_2608_05142.PhiEquiv`,
  `Papers.arxiv_2608_05142.card_A1_eq_card_A2`: partition-level inverse, bundled equivalence
  $\Phi : \mathcal{A}_1(n) \simeq \mathcal{A}_2(n)$, and cardinality equality.
- `Papers.arxiv_2608_05142.PhiEquiv_r1`, `Papers.arxiv_2608_05142.PhiEquiv_r3`,
  `Papers.arxiv_2608_05142.PhiEquiv_symm_r1`, `Papers.arxiv_2608_05142.PhiEquiv_symm_r3`,
  `Papers.arxiv_2608_05142.PhiEquiv_fiber`: residue preservation and fiber restriction
  (`lem:Phi`).
- `Papers.arxiv_2608_05142.phiCGJL_inv_examples`: inverse verification on Examples `ex:Phi1` and
  `ex:Phi2`.

## Source correspondence

Source file: `main-5.tex` (`arXiv:2608.05142`, Section 2.3
`\label{sec:map2}`):

- Definition `\label{def:Phi}` (inverse map $\Phi^{-1} : \mathcal{A}_2(n) \to \mathcal{A}_1(n)$):
  `phiCGJLInvList`, `PhiInvFun`, `PhiEquiv`.
- Remark `\label{rem:wd}` (well-definedness of inverse stages): `phiCGJLInvList_spec`,
  `PhiInvFun_mem_A1`.
- Lemma `\label{lem:Phi}` (fiber restriction): `PhiEquiv_r1`, `PhiEquiv_r3`, `PhiEquiv_fiber`.
- Examples `\label{ex:Phi1}`, `\label{ex:Phi2}` (inverse evaluation): `phiCGJL_inv_examples`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_05142

/-! ### List-Level Inverse `phiCGJLInvList` and Round-Trip Theorems -/

/-- Explicit list-level inverse of `phiCGJLList`: un-insert, split `δ` into `(δ₂, δ₁)`, run
`revIterExtract`, and run `revPreExtract`. -/
def phiCGJLInvList (β : List ℕ) : List ℕ :=
  let (αstar, δ) := uninsert β
  let (δ₂, δ₁) := splitExtractDelta αstar δ
  let α₁ := revIterExtract αstar δ₂
  revPreExtract α₁ δ₁

/-- Unfolding equation for `phiCGJLInvList`. -/
theorem phiCGJLInvList_def (β : List ℕ) :
    phiCGJLInvList β =
      let (αstar, δ) := uninsert β
      let (δ₂, δ₁) := splitExtractDelta αstar δ
      let α₁ := revIterExtract αstar δ₂
      revPreExtract α₁ δ₁ := by rfl

/-- Specification of `phiCGJLInvList` on `IsA2List β`: produces an `IsA1List` list with the
same sum as `β` and records the intermediate pre- and iterative-extraction results. -/
theorem phiCGJLInvList_spec {β : List ℕ} (hβ : IsA2List β) :
    IsA1List (phiCGJLInvList β) ∧ (phiCGJLInvList β).sum = β.sum := by
  rw [phiCGJLInvList_def]
  cases hun : uninsert β with
  | mk αstar δ =>
    dsimp only
    cases hsp : splitExtractDelta αstar δ with
    | mk δ₂ δ₁ =>
      dsimp only
      have hu := uninsert_spec hβ hun
      have hs := splitExtractDelta_spec hu.2.1 hu.2.2.1 hu.2.2.2.1 hsp
      have hri := revIterExtract_spec hu.1 hu.2.1 hs.1 hs.2.2.2.1 hs.2.2.2.2.1
      dsimp only at hri
      have hδ₁ : ∀ d ∈ δ₁, 0 < d ∧ 4 ∣ d ∧ d ≤ (revIterExtract αstar δ₂)[0]! + 3 := by
        intro d hd
        have hd0 := hs.2.2.2.2.2 d hd
        exact ⟨hd0.1, hd0.2.1, by omega⟩
      have hrp := revPreExtract_spec hri.1 hri.2.1 hs.2.1 hδ₁
      have hp := preExtract_spec hrp.1 hrp.2
      have hi := iterExtract_spec hri.1 hri.2.1 hri.2.2.1
      have hins := insertDelta_spec hu.1 hu.2.1 hu.2.2.2.1
      have hsum_δ : δ₂.sum + δ₁.sum = δ.sum := by
        have h1 := congrArg List.sum hs.2.2.1
        rw [List.sum_append, List.sum_reverse] at h1
        exact h1
      have hsum_β : β.sum = αstar.sum + δ.sum := by
        rw [← hu.2.2.2.2.1, hins.2.1]
      exact ⟨hrp.1, by omega⟩

/-- Left inverse: `phiCGJLInvList (phiCGJLList l) = l` for every `IsA1List l`. -/
theorem phiCGJLInvList_phiCGJLList {l : List ℕ} (hl : IsA1List l) :
    phiCGJLInvList (phiCGJLList l) = l := by
  rw [phiCGJLList_def, phiCGJLInvList_def]
  cases hpre : preExtract l with
  | mk α₁ δ₁ =>
    cases hiter : iterExtract α₁ with
    | mk αstar δ₂ =>
      have hext1 : (extractPhi l).1 = αstar := by
        rw [extractPhi_def, hpre]; dsimp only; rw [hiter]
      have hext2 : (extractPhi l).2 = δ₂.reverse ++ δ₁ := by
        rw [extractPhi_snd_eq hl, hpre, hiter]
      have hext : extractPhi l = (αstar, δ₂.reverse ++ δ₁) := Prod.ext hext1 hext2
      rw [hext]
      dsimp only
      have hex := extractPhi_spec hl hext
      have hun := uninsert_insertDelta hex.1 hex.2.1 hex.2.2.1 hex.2.2.2.1
      have hsp := splitExtractDelta_extractPhi hl hpre hiter
      rw [hun]
      dsimp only
      rw [hsp]
      dsimp only
      have hp := preExtract_spec hl hpre
      rw [revIterExtract_iterExtract hp.1 hp.2.1 hiter, revPreExtract_preExtract hl hpre]

/-- Right inverse: `phiCGJLList (phiCGJLInvList β) = β` for every `IsA2List β`. -/
theorem phiCGJLList_phiCGJLInvList {β : List ℕ} (hβ : IsA2List β) :
    phiCGJLList (phiCGJLInvList β) = β := by
  rw [phiCGJLInvList_def, phiCGJLList_def]
  cases hun : uninsert β with
  | mk αstar δ =>
    dsimp only
    cases hsp : splitExtractDelta αstar δ with
    | mk δ₂ δ₁ =>
      dsimp only
      have hu := uninsert_spec hβ hun
      have hs := splitExtractDelta_spec hu.2.1 hu.2.2.1 hu.2.2.2.1 hsp
      have hri := revIterExtract_spec hu.1 hu.2.1 hs.1 hs.2.2.2.1 hs.2.2.2.2.1
      dsimp only at hri
      have hδ₁ : ∀ d ∈ δ₁, 0 < d ∧ 4 ∣ d ∧ d ≤ (revIterExtract αstar δ₂)[0]! + 3 := by
        intro d hd
        have hd0 := hs.2.2.2.2.2 d hd
        exact ⟨hd0.1, hd0.2.1, by omega⟩
      have hrp := revPreExtract_spec hri.1 hri.2.1 hs.2.1 hδ₁
      set l := revPreExtract (revIterExtract αstar δ₂) δ₁
      have hext1 : (extractPhi l).1 = αstar := by
        rw [extractPhi_def, hrp.2]; dsimp only; rw [hri.2.2.1]
      have hext2 : (extractPhi l).2 = δ := by
        rw [extractPhi_snd_eq hrp.1, hrp.2]; dsimp only; rw [hri.2.2.1]; exact hs.2.2.1
      rw [hext1, hext2]
      exact hu.2.2.2.2.1

/-! ### Partition-Level Inverse `PhiInvFun`, Equivalence `PhiEquiv`, and `lem:Phi` -/

/-- Partition-level inverse CGJL map `Φ⁻¹ : A₂(n) → A₁(n)`, extended identically outside
`A₂(n)`. -/
def PhiInvFun {n : ℕ} (β : n.Partition) : n.Partition :=
  if h : β ∈ A2 n then
    let hβ := (isA2_iff_isA2List β).mp (mem_A2.mp h)
    let hs := phiCGJLInvList_spec hβ
    ofPosList n (phiCGJLInvList (sortedParts β))
      (fun x hx ↦ ((isA1List_iff _).mp hs.1).2.1 x hx)
      (by rw [hs.2, sum_sortedParts])
  else β

/-- Unfolding equation for `PhiInvFun` on `β ∈ A2 n`. -/
theorem PhiInvFun_def {n : ℕ} {β : n.Partition} (h : β ∈ A2 n) :
    PhiInvFun β =
      ofPosList n (phiCGJLInvList (sortedParts β))
        (fun x hx ↦
          ((isA1List_iff _).mp
            (phiCGJLInvList_spec ((isA2_iff_isA2List β).mp (mem_A2.mp h))).1).2.1 x hx)
        (by
          rw [(phiCGJLInvList_spec ((isA2_iff_isA2List β).mp (mem_A2.mp h))).2,
            sum_sortedParts]) := by
  rw [PhiInvFun]; split_ifs; rfl

/-- On `β ∈ A2 n`, `sortedParts (PhiInvFun β)` equals `phiCGJLInvList (sortedParts β)`. -/
@[simp]
theorem sortedParts_PhiInvFun {n : ℕ} {β : n.Partition} (h : β ∈ A2 n) :
    sortedParts (PhiInvFun β) = phiCGJLInvList (sortedParts β) := by
  rw [PhiInvFun_def h]
  have hs := phiCGJLInvList_spec ((isA2_iff_isA2List β).mp (mem_A2.mp h))
  exact sortedParts_ofPosList ((isA1List_iff _).mp hs.1).1 _ _

/-- Action of `PhiInvFun` on a partition constructed from a sorted positive `A2` list. -/
theorem PhiInvFun_ofPosList {n : ℕ} {l : List ℕ} (hl : l.SortedGE)
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) (ha2 : IsA2List l) :
    sortedParts (PhiInvFun (ofPosList n l hpos hsum)) = phiCGJLInvList l := by
  have hmem : ofPosList n l hpos hsum ∈ A2 n :=
    mem_A2.mpr ((isA2_ofPosList hl hpos hsum).mpr ha2)
  rw [sortedParts_PhiInvFun hmem, sortedParts_ofPosList hl hpos hsum]

/-- Well-definedness: `PhiInvFun` maps `A2 n` into `A1 n`. -/
theorem PhiInvFun_mem_A1 {n : ℕ} {β : n.Partition} (h : β ∈ A2 n) : PhiInvFun β ∈ A1 n := by
  rw [mem_A1, isA1_def, sortedParts_PhiInvFun h]
  exact (phiCGJLInvList_spec ((isA2_iff_isA2List β).mp (mem_A2.mp h))).1

/-- Partition-level left inverse: `PhiInvFun (PhiFun α) = α` for `α ∈ A1 n`. -/
theorem PhiInvFun_PhiFun {n : ℕ} {α : n.Partition} (h : α ∈ A1 n) :
    PhiInvFun (PhiFun α) = α := by
  apply sortedParts_injective
  rw [sortedParts_PhiInvFun (PhiFun_mem_A2 h), sortedParts_PhiFun h]
  exact phiCGJLInvList_phiCGJLList ((isA1_def α).mp (mem_A1.mp h))

/-- Partition-level right inverse: `PhiFun (PhiInvFun β) = β` for `β ∈ A2 n`. -/
theorem PhiFun_PhiInvFun {n : ℕ} {β : n.Partition} (h : β ∈ A2 n) :
    PhiFun (PhiInvFun β) = β := by
  apply sortedParts_injective
  rw [sortedParts_PhiFun (PhiInvFun_mem_A1 h), sortedParts_PhiInvFun h]
  exact phiCGJLList_phiCGJLInvList ((isA2_iff_isA2List β).mp (mem_A2.mp h))

/-- The Chen–Gao–Ji–Li `N = 2` insertion bijection `Φ : A₁(n) ≃ A₂(n)`. -/
def PhiEquiv (n : ℕ) :
    {α : n.Partition // α ∈ A1 n} ≃ {β : n.Partition // β ∈ A2 n} where
  toFun α := ⟨PhiFun α.1, PhiFun_mem_A2 α.2⟩
  invFun β := ⟨PhiInvFun β.1, PhiInvFun_mem_A1 β.2⟩
  left_inv α := Subtype.ext (PhiInvFun_PhiFun α.2)
  right_inv β := Subtype.ext (PhiFun_PhiInvFun β.2)

/-- Underlying partition of `(PhiEquiv n α).1` is `PhiFun α.1`. -/
@[simp]
theorem PhiEquiv_apply (n : ℕ) (α : {α : n.Partition // α ∈ A1 n}) :
    (PhiEquiv n α).1 = PhiFun α.1 := by rfl

/-- Underlying partition of `((PhiEquiv n).symm β).1` is `PhiInvFun β.1`. -/
@[simp]
theorem PhiEquiv_symm_apply (n : ℕ) (β : {β : n.Partition // β ∈ A2 n}) :
    ((PhiEquiv n).symm β).1 = PhiInvFun β.1 := by rfl

/-- Cardinality equality `#(A1 n) = #(A2 n)` witnessed by `PhiEquiv`. -/
theorem card_A1_eq_card_A2 (n : ℕ) : #(A1 n) = #(A2 n) := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (PhiEquiv n)

/-- `PhiEquiv` preserves `r1` (`lem:Phi`). -/
theorem PhiEquiv_r1 (n : ℕ) (α : {α : n.Partition // α ∈ A1 n}) :
    r1 (PhiEquiv n α).1 = r1 α.1 :=
  r1_PhiFun α.2

/-- `PhiEquiv` preserves `r3` (`lem:Phi`). -/
theorem PhiEquiv_r3 (n : ℕ) (α : {α : n.Partition // α ∈ A1 n}) :
    r3 (PhiEquiv n α).1 = r3 α.1 :=
  r3_PhiFun α.2

/-- `(PhiEquiv n).symm` preserves `r1`. -/
theorem PhiEquiv_symm_r1 (n : ℕ) (β : {β : n.Partition // β ∈ A2 n}) :
    r1 ((PhiEquiv n).symm β).1 = r1 β.1 := by
  calc r1 ((PhiEquiv n).symm β).1
      = r1 (PhiEquiv n ((PhiEquiv n).symm β)).1 := (PhiEquiv_r1 n ((PhiEquiv n).symm β)).symm
    _ = r1 β.1 := by rw [(PhiEquiv n).apply_symm_apply]

/-- `(PhiEquiv n).symm` preserves `r3`. -/
theorem PhiEquiv_symm_r3 (n : ℕ) (β : {β : n.Partition // β ∈ A2 n}) :
    r3 ((PhiEquiv n).symm β).1 = r3 β.1 := by
  calc r3 ((PhiEquiv n).symm β).1
      = r3 (PhiEquiv n ((PhiEquiv n).symm β)).1 := (PhiEquiv_r3 n ((PhiEquiv n).symm β)).symm
    _ = r3 β.1 := by rw [(PhiEquiv n).apply_symm_apply]

/-- Fiber restriction of `PhiEquiv` (`lem:Phi`): for all `n, i, j`, `Φ` restricts to a bijection
`{α ∈ A₁(n) : r₁(α) = i, r₃(α) = j} ≃ {β ∈ A₂(n) : r₁(β) = i, r₃(β) = j}`. -/
def PhiEquiv_fiber (n i j : ℕ) :
    {α : n.Partition // α ∈ A1 n ∧ r1 α = i ∧ r3 α = j} ≃
      {β : n.Partition // β ∈ A2 n ∧ r1 β = i ∧ r3 β = j} where
  toFun α :=
    ⟨PhiFun α.1, PhiFun_mem_A2 α.2.1,
      (r1_PhiFun α.2.1).trans α.2.2.1, (r3_PhiFun α.2.1).trans α.2.2.2⟩
  invFun β :=
    let α : {α : n.Partition // α ∈ A1 n} := (PhiEquiv n).symm ⟨β.1, β.2.1⟩
    ⟨α.1, α.2,
      (PhiEquiv_symm_r1 n ⟨β.1, β.2.1⟩).trans β.2.2.1,
      (PhiEquiv_symm_r3 n ⟨β.1, β.2.1⟩).trans β.2.2.2⟩
  left_inv α := Subtype.ext (PhiInvFun_PhiFun α.2.1)
  right_inv β := Subtype.ext (PhiFun_PhiInvFun β.2.1)

/-- Underlying partition of `(PhiEquiv_fiber n i j α).1` is `PhiFun α.1`. -/
@[simp]
theorem PhiEquiv_fiber_apply (n i j : ℕ)
    (α : {α : n.Partition // α ∈ A1 n ∧ r1 α = i ∧ r3 α = j}) :
    (PhiEquiv_fiber n i j α).1 = PhiFun α.1 := by rfl

/-- Underlying partition of `((PhiEquiv_fiber n i j).symm β).1` is `PhiInvFun β.1`. -/
@[simp]
theorem PhiEquiv_fiber_symm_apply (n i j : ℕ)
    (β : {β : n.Partition // β ∈ A2 n ∧ r1 β = i ∧ r3 β = j}) :
    ((PhiEquiv_fiber n i j).symm β).1 = PhiInvFun β.1 := by rfl

/-! ### Inverse Verification of Worked Examples (`ex:Phi1`, `ex:Phi2`) -/

/-- Inverse evaluation on Examples `ex:Phi1` and `ex:Phi2`:
`Φ⁻¹(10, 3, 2, 1) = (6, 4, 3, 2, 1)` and `Φ⁻¹(11, 5) = (7, 4, 4, 1)` (together with explicit
un-insertion and delta splitting on `[10, 3, 2, 1]` and `[11, 5]`). -/
theorem phiCGJL_inv_examples :
    uninsert [10, 3, 2, 1] = ([6, 3, 2, 1], [4]) ∧
      splitExtractDelta [6, 3, 2, 1] [4] = ([], [4]) ∧
      phiCGJLInvList [10, 3, 2, 1] = [6, 4, 3, 2, 1] ∧
      PhiInvFun (ofPosList 16 [10, 3, 2, 1] (by decide) rfl) =
        ofPosList 16 [6, 4, 3, 2, 1] (by decide) rfl ∧
      uninsert [11, 5] = ([3, 1], [8, 4]) ∧
      splitExtractDelta [3, 1] [8, 4] = ([8], [4]) ∧
      phiCGJLInvList [11, 5] = [7, 4, 4, 1] ∧
      PhiInvFun (ofPosList 16 [11, 5] (by decide) rfl) =
        ofPosList 16 [7, 4, 4, 1] (by decide) rfl := by
  have ha1_1 : IsA1List [6, 4, 3, 2, 1] := by rw [isA1List_iff_fin]; decide
  have ha1_1s : IsA1List [6, 3, 2, 1] := by rw [isA1List_iff_fin]; decide
  have ha2_1 : IsA2List [10, 3, 2, 1] := by rw [isA2List_iff]; decide
  have hs_1 : ([6, 4, 3, 2, 1] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
  have hs_1' : ([10, 3, 2, 1] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
  have hphi1 : phiCGJLList [6, 4, 3, 2, 1] = [10, 3, 2, 1] := by
    rw [← PhiFun_ofPosList (n := 16) hs_1 (by decide) rfl ha1_1, phiCGJL_example_1.2,
      sortedParts_ofPosList (n := 16) hs_1' (by decide) rfl]
  have hun1 : uninsert [10, 3, 2, 1] = ([6, 3, 2, 1], [4]) := by
    have hins1 : insertDelta [6, 3, 2, 1] [4] = [10, 3, 2, 1] := by
      have h := phiCGJLList_def [6, 4, 3, 2, 1]
      rw [phiCGJL_example_1.1] at h; dsimp only at h; exact h.symm.trans hphi1
    rw [← hins1]
    exact uninsert_insertDelta ha1_1s (by decide) (List.sortedGE_iff_pairwise.mpr (by decide))
      (by decide)
  have hsp1 : splitExtractDelta [6, 3, 2, 1] [4] = ([], [4]) := by
    have hrem1 : isRemovableAt [6, 4, 3, 2, 1] 1 = true := by
      rw [isRemovableAt_eq_true]; refine ⟨by decide, by decide, Or.inr ⟨by decide, by decide, ?_⟩⟩
      rw [a1Gap_def]; decide
    have hnr0 : isRemovableAt [6, 4, 3, 2, 1] 0 = false := by
      by_contra ht
      have h := (isRemovableAt_eq_true [6, 4, 3, 2, 1] 0).mp (Bool.eq_true_of_not_eq_false ht)
      revert h; decide
    have hs1 : preExtractStep [6, 4, 3, 2, 1] = some ([6, 3, 2, 1], 4) :=
      preExtractStep_eq_some.mpr
        ⟨1, by decide, hrem1, fun k hk ↦ by cases k with | zero => exact hnr0 | succ => omega,
          rfl, rfl⟩
    have hs2 : preExtractStep [6, 3, 2, 1] = none := preExtractStep_eq_none.mpr fun j hj ↦ by
      by_contra ht
      have h := (isRemovableAt_eq_true [6, 3, 2, 1] j).mp (Bool.eq_true_of_not_eq_false ht)
      rcases h with ⟨hj', hd4, -⟩
      simp only [List.length_cons, List.length_nil] at hj'
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        revert hd4 <;> decide
    have hpre1 : preExtract [6, 4, 3, 2, 1] = ([6, 3, 2, 1], [4]) := by
      rw [preExtract_some hs1, preExtract_none hs2]
    have hiter1 : iterExtract [6, 3, 2, 1] = ([6, 3, 2, 1], []) :=
      iterExtract_none (iterExtractStep_eq_none.mpr (by decide))
    simpa using splitExtractDelta_extractPhi ha1_1 hpre1 hiter1
  have hinv_list1 : phiCGJLInvList [10, 3, 2, 1] = [6, 4, 3, 2, 1] := by
    rw [← hphi1, phiCGJLInvList_phiCGJLList ha1_1]
  have hinv_part1 : PhiInvFun (ofPosList 16 [10, 3, 2, 1] (by decide) rfl) =
      ofPosList 16 [6, 4, 3, 2, 1] (by decide) rfl := by
    apply sortedParts_injective
    rw [PhiInvFun_ofPosList (n := 16) hs_1' (by decide) rfl ha2_1, hinv_list1,
      sortedParts_ofPosList (n := 16) hs_1 (by decide) rfl]
  have ha1_2 : IsA1List [7, 4, 4, 1] := by rw [isA1List_iff_fin]; decide
  have ha1_2s : IsA1List [3, 1] := by rw [isA1List_iff_fin]; decide
  have ha2_2 : IsA2List [11, 5] := by rw [isA2List_iff]; decide
  have hs_2 : ([7, 4, 4, 1] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
  have hs_2' : ([11, 5] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
  have hphi2 : phiCGJLList [7, 4, 4, 1] = [11, 5] := by
    rw [← PhiFun_ofPosList (n := 16) hs_2 (by decide) rfl ha1_2, phiCGJL_example_2.2.2,
      sortedParts_ofPosList (n := 16) hs_2' (by decide) rfl]
  have hun2 : uninsert [11, 5] = ([3, 1], [8, 4]) := by
    have hins2 : insertDelta [3, 1] [8, 4] = [11, 5] := by
      have h := phiCGJLList_def [7, 4, 4, 1]
      rw [phiCGJL_example_2.2.1] at h; dsimp only at h; exact h.symm.trans hphi2
    rw [← hins2]
    exact uninsert_insertDelta ha1_2s (by decide) (List.sortedGE_iff_pairwise.mpr (by decide))
      (by decide)
  have hsp2 : splitExtractDelta [3, 1] [8, 4] = ([8], [4]) := by
    have hi1 : iterExtractStep [7, 4, 1] = some ([3, 1], 8) := by
      rw [iterExtractStep_eq_some]
      refine ⟨1, by decide, by decide, by decide, ?_, by decide⟩
      rw [show (List.take 1 [7, 4, 1]).map (· - 4) ++ [7, 4, 1].drop (1 + 1) = [3, 1]
        from by decide, List.mergeSort_eq_self (· ≥ ·) (by decide)]
    have hi2 : iterExtractStep [3, 1] = none := iterExtractStep_eq_none.mpr (by decide)
    have hiter2 : iterExtract [7, 4, 1] = ([3, 1], [8]) := by
      rw [iterExtract_some hi1, iterExtract_none hi2]
    simpa using splitExtractDelta_extractPhi ha1_2 phiCGJL_example_2.1 hiter2
  have hinv_list2 : phiCGJLInvList [11, 5] = [7, 4, 4, 1] := by
    rw [← hphi2, phiCGJLInvList_phiCGJLList ha1_2]
  have hinv_part2 : PhiInvFun (ofPosList 16 [11, 5] (by decide) rfl) =
      ofPosList 16 [7, 4, 4, 1] (by decide) rfl := by
    apply sortedParts_injective
    rw [PhiInvFun_ofPosList (n := 16) hs_2' (by decide) rfl ha2_2, hinv_list2,
      sortedParts_ofPosList (n := 16) hs_2 (by decide) rfl]
  exact ⟨hun1, hsp1, hinv_list1, hinv_part1, hun2, hsp2, hinv_list2, hinv_part2⟩

end Papers.arxiv_2608_05142
