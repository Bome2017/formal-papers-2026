module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Ding, Lingen Ding, "A common
   interleaver for two antichain polynomials on $[k]$$\times$ $P_{n,s}$", arXiv:2609.25717,
   https://arxiv.org/abs/2609.25717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25717.Defs
public import Papers.arxiv_2609_25717.Reflection

import Mathlib.Data.Finset.Sort

/-!
# Bivariate Generating Polynomial and Rank-One Factorization

Formalization of Proposition `prop:bivar` (`\eqref{eq:bivar}`) and Corollary `cor:rankone`
(`\eqref{eq:rankone}`) from Section 2 of Jian Ding and Lingen Ding, *"A common interleaver for
two antichain polynomials on `[k] × P_{n,s}`"* (`arXiv:2609.25717`), enumerating antichains of
`[k] × P_{n,s}` by row sizes `(r, t)` via noncrossing quadruples and factoring `\mathcal{F}^k_{n,s}`
as `H_{n,k}(u) H_{s,k}(v) - \frac{(k+1)(s+1)}{nk} (T H_{n,k})(u) (T H_{s,k})(v)`.

## Main declarations

- `coeff_bivarF`: exact `(u^r v^t)`-coefficient formula for `\mathcal{F}^k_{n,s}(u, v)`.
- `bivarF_eq_sum_chooseZ`: Proposition `prop:bivar` bivariate summation formula.
- `bivarF_eq_rankOne`: Corollary `cor:rankone` rank-one factorization of `\mathcal{F}^k_{n,s}`.

## Source correspondence

- In `arXiv:2609.25717`
  (`A-common-interleaver-for-two-antichain-polynomials-on-__k_____P__n,s_.tex`):
  - Section 2 (`\label{prop:bivar}`, `\eqref{eq:bivar}`): `coeff_bivarF`, `bivarF_eq_sum_chooseZ`.
  - Section 2 (`\label{cor:rankone}`, `\eqref{eq:rankone}`): `bivarF_eq_rankOne`.
-/

@[expose] public section

namespace Papers.arxiv_2609_25717

open Polynomial

/-! ### Row Sizes and Bijection to Noncrossing Quadruples -/

private noncomputable def row1Finset {k n s : ℕ}
    (A : Order.Antichain (FerrersPoset k n s)) : Finset (FerrersPoset k n s) := by
  classical
  exact Finset.univ.filter fun x ↦ x ∈ A ∧ x.1.2.1.1 = 1

private noncomputable def row2Finset {k n s : ℕ}
    (A : Order.Antichain (FerrersPoset k n s)) : Finset (FerrersPoset k n s) := by
  classical
  exact Finset.univ.filter fun x ↦ x ∈ A ∧ x.1.2.1.1 = 2

private lemma mem_row1Finset {k n s : ℕ} {A : Order.Antichain (FerrersPoset k n s)}
    {x : FerrersPoset k n s} : x ∈ row1Finset A ↔ x ∈ A ∧ x.1.2.1.1 = 1 := by
  classical
  simp [row1Finset]

private lemma mem_row2Finset {k n s : ℕ} {A : Order.Antichain (FerrersPoset k n s)}
    {x : FerrersPoset k n s} : x ∈ row2Finset A ↔ x ∈ A ∧ x.1.2.1.1 = 2 := by
  classical
  simp [row2Finset]

private lemma row1Finset_card_eq_ncard {k n s : ℕ}
    (A : Order.Antichain (FerrersPoset k n s)) :
    (row1Finset A).card =
      ({x ∈ (A : Set (FerrersPoset k n s)) | x.1.2.1.1 = 1}).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [mem_row1Finset]

private lemma row2Finset_card_eq_ncard {k n s : ℕ}
    (A : Order.Antichain (FerrersPoset k n s)) :
    (row2Finset A).card =
      ({x ∈ (A : Set (FerrersPoset k n s)) | x.1.2.1.1 = 2}).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [mem_row2Finset]

private lemma injOn_row1Finset_snd {k n s : ℕ}
    (A : Order.Antichain (FerrersPoset k n s)) :
    Set.InjOn (fun x : FerrersPoset k n s ↦ x.1.2.2) (row1Finset A : Set (FerrersPoset k n s)) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, mem_row1Finset] at hx hy
  have h1 : x.1.2.1 = y.1.2.1 := Subtype.ext (hx.2.trans hy.2.symm)
  rcases le_total x.1.1 y.1.1 with hle | hle
  · exact A.eq hx.1 hy.1 (Subtype.mk_le_mk.mpr ⟨hle, h1.le, hxy.le⟩)
  · exact (A.eq hy.1 hx.1 (Subtype.mk_le_mk.mpr ⟨hle, h1.symm.le, hxy.symm.le⟩)).symm

private lemma injOn_row2Finset_snd_val {k n s : ℕ}
    (A : Order.Antichain (FerrersPoset k n s)) :
    Set.InjOn (fun x : FerrersPoset k n s ↦ x.1.2.2.1)
      (row2Finset A : Set (FerrersPoset k n s)) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, mem_row2Finset] at hx hy
  have h1 : x.1.2.1 = y.1.2.1 := Subtype.ext (hx.2.trans hy.2.symm)
  have h2 : x.1.2.2 = y.1.2.2 := Subtype.ext hxy
  rcases le_total x.1.1 y.1.1 with hle | hle
  · exact A.eq hx.1 hy.1 (Subtype.mk_le_mk.mpr ⟨hle, h1.le, h2.le⟩)
  · exact (A.eq hy.1 hx.1 (Subtype.mk_le_mk.mpr ⟨hle, h1.symm.le, h2.symm.le⟩)).symm

private noncomputable def row1ChainSet {k n s : ℕ}
    (A : Order.Antichain (FerrersPoset k n s)) : Finset (Chain n) :=
  (row1Finset A).image fun x ↦ x.1.2.2

private lemma card_row1ChainSet {k n s : ℕ}
    (A : Order.Antichain (FerrersPoset k n s)) :
    (row1ChainSet A).card = (row1Finset A).card :=
  Finset.card_image_of_injOn (injOn_row1Finset_snd A)

private noncomputable def row2ChainSet {k n s : ℕ}
    (A : Order.Antichain (FerrersPoset k n s)) : Finset (Chain s) := by
  classical
  exact Finset.univ.filter fun c : Chain s ↦ ∃ x ∈ row2Finset A, x.1.2.2.1 = c.1

private lemma card_row2ChainSet {k n s : ℕ} (hsn : s ≤ n)
    (A : Order.Antichain (FerrersPoset k n s)) :
    (row2ChainSet A).card = (row2Finset A).card := by
  classical
  symm
  refine Finset.card_bij
    (fun x hx ↦ chainMk x.1.2.2.1 (chain_one_le x.1.2.2) (by
      have hx2 := (mem_row2Finset.mp hx).2
      have hmem := (mem_ferrersIdeal_iff hsn _).mp x.2
      rcases hmem with h1 | ⟨_, hle⟩
      · omega
      · exact hle)) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, rfl⟩
  · intro x hx y hy hxy
    exact injOn_row2Finset_snd_val A hx hy (congrArg (fun z : Chain s ↦ z.1) hxy)
  · intro c hc
    obtain ⟨x, hx, hxc⟩ := (Finset.mem_filter.mp hc).2
    exact ⟨x, hx, Subtype.ext hxc⟩

private noncomputable def row1Y {k n s r : ℕ}
    (A : Order.Antichain (FerrersPoset k n s)) (hr : (row1Finset A).card = r) :
    IncSeq n r :=
  (incSeqEquivPowersetCard n r).symm
    ⟨row1ChainSet A, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (card_row1ChainSet A).trans hr⟩⟩

private noncomputable def row2V {k n s t : ℕ} (hsn : s ≤ n)
    (A : Order.Antichain (FerrersPoset k n s)) (ht : (row2Finset A).card = t) :
    IncSeq s t :=
  (incSeqEquivPowersetCard s t).symm
    ⟨row2ChainSet A, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (card_row2ChainSet hsn A).trans ht⟩⟩

private lemma exists_row1Pt {k n s r : ℕ}
    (A : Order.Antichain (FerrersPoset k n s)) (hr : (row1Finset A).card = r) (h : Fin r) :
    ∃ x ∈ row1Finset A, x.1.2.2 = row1Y A hr h := by
  have hr1 : (row1ChainSet A).card = r := (card_row1ChainSet A).trans hr
  have hmem : row1Y A hr h ∈ row1ChainSet A := Finset.orderEmbOfFin_mem (row1ChainSet A) hr1 h
  exact Finset.mem_image.mp hmem

private noncomputable def row1Pt {k n s r : ℕ}
    (A : Order.Antichain (FerrersPoset k n s)) (hr : (row1Finset A).card = r) (h : Fin r) :
    FerrersPoset k n s :=
  Classical.choose (exists_row1Pt A hr h)

private lemma row1Pt_mem {k n s r : ℕ}
    (A : Order.Antichain (FerrersPoset k n s)) (hr : (row1Finset A).card = r) (h : Fin r) :
    row1Pt A hr h ∈ row1Finset A :=
  (Classical.choose_spec (exists_row1Pt A hr h)).1

private lemma row1Pt_snd {k n s r : ℕ}
    (A : Order.Antichain (FerrersPoset k n s)) (hr : (row1Finset A).card = r) (h : Fin r) :
    (row1Pt A hr h).1.2.2 = row1Y A hr h :=
  (Classical.choose_spec (exists_row1Pt A hr h)).2

private lemma exists_row2Pt {k n s t : ℕ} (hsn : s ≤ n)
    (A : Order.Antichain (FerrersPoset k n s)) (ht : (row2Finset A).card = t) (l : Fin t) :
    ∃ x ∈ row2Finset A, x.1.2.2.1 = (row2V hsn A ht l).1 := by
  have ht2 : (row2ChainSet A).card = t := (card_row2ChainSet hsn A).trans ht
  have hmem : row2V hsn A ht l ∈ row2ChainSet A :=
    Finset.orderEmbOfFin_mem (row2ChainSet A) ht2 l
  exact (Finset.mem_filter.mp hmem).2

private noncomputable def row2Pt {k n s t : ℕ} (hsn : s ≤ n)
    (A : Order.Antichain (FerrersPoset k n s)) (ht : (row2Finset A).card = t) (l : Fin t) :
    FerrersPoset k n s :=
  Classical.choose (exists_row2Pt hsn A ht l)

private lemma row2Pt_mem {k n s t : ℕ} (hsn : s ≤ n)
    (A : Order.Antichain (FerrersPoset k n s)) (ht : (row2Finset A).card = t) (l : Fin t) :
    row2Pt hsn A ht l ∈ row2Finset A :=
  (Classical.choose_spec (exists_row2Pt hsn A ht l)).1

private lemma row2Pt_snd {k n s t : ℕ} (hsn : s ≤ n)
    (A : Order.Antichain (FerrersPoset k n s)) (ht : (row2Finset A).card = t) (l : Fin t) :
    (row2Pt hsn A ht l).1.2.2.1 = (row2V hsn A ht l).1 :=
  (Classical.choose_spec (exists_row2Pt hsn A ht l)).2

private noncomputable def row1X {k n s r : ℕ}
    (A : Order.Antichain (FerrersPoset k n s)) (hr : (row1Finset A).card = r) :
    IncSeq k r where
  toFun h :=
    chainMk (k + 1 - (row1Pt A hr h).1.1.1)
      (by have := chain_le (row1Pt A hr h).1.1; omega)
      (by have := chain_one_le (row1Pt A hr h).1.1; omega)
  strictMono' h₁ h₂ hh := by
    change k + 1 - (row1Pt A hr h₁).1.1.1 < k + 1 - (row1Pt A hr h₂).1.1.1
    have hY_lt : row1Y A hr h₁ < row1Y A hr h₂ := (row1Y A hr).strictMono hh
    have hpt1_lt : (row1Pt A hr h₂).1.1 < (row1Pt A hr h₁).1.1 := by
      by_contra hnot
      have hle1 : (row1Pt A hr h₁).1.1 ≤ (row1Pt A hr h₂).1.1 := le_of_not_gt hnot
      have hrow1 := (mem_row1Finset.mp (row1Pt_mem A hr h₁)).2
      have hrow2 := (mem_row1Finset.mp (row1Pt_mem A hr h₂)).2
      have h12 : (row1Pt A hr h₁).1.2.1 = (row1Pt A hr h₂).1.2.1 :=
        Subtype.ext (hrow1.trans hrow2.symm)
      have hsnd_le : (row1Pt A hr h₁).1.2.2 ≤ (row1Pt A hr h₂).1.2.2 := by
        rw [row1Pt_snd, row1Pt_snd]
        exact hY_lt.le
      have hle : row1Pt A hr h₁ ≤ row1Pt A hr h₂ := Subtype.mk_le_mk.mpr ⟨hle1, h12.le, hsnd_le⟩
      have heq := A.eq (mem_row1Finset.mp (row1Pt_mem A hr h₁)).1
        (mem_row1Finset.mp (row1Pt_mem A hr h₂)).1 hle
      have hsnd := congrArg (fun x : FerrersPoset k n s ↦ x.1.2.2) heq
      rw [row1Pt_snd, row1Pt_snd] at hsnd
      exact hY_lt.ne hsnd
    have h1 := chain_le (row1Pt A hr h₁).1.1
    have h2 : (row1Pt A hr h₂).1.1.1 < (row1Pt A hr h₁).1.1.1 := hpt1_lt
    omega

private noncomputable def row2U {k n s t : ℕ} (hsn : s ≤ n)
    (A : Order.Antichain (FerrersPoset k n s)) (ht : (row2Finset A).card = t) :
    IncSeq k t where
  toFun l :=
    chainMk (k + 1 - (row2Pt hsn A ht l).1.1.1)
      (by have := chain_le (row2Pt hsn A ht l).1.1; omega)
      (by have := chain_one_le (row2Pt hsn A ht l).1.1; omega)
  strictMono' l₁ l₂ hl := by
    change k + 1 - (row2Pt hsn A ht l₁).1.1.1 < k + 1 - (row2Pt hsn A ht l₂).1.1.1
    have hV_lt : row2V hsn A ht l₁ < row2V hsn A ht l₂ := (row2V hsn A ht).strictMono hl
    have hpt2_lt : (row2Pt hsn A ht l₂).1.1 < (row2Pt hsn A ht l₁).1.1 := by
      by_contra hnot
      have hle1 : (row2Pt hsn A ht l₁).1.1 ≤ (row2Pt hsn A ht l₂).1.1 := le_of_not_gt hnot
      have hrow1 := (mem_row2Finset.mp (row2Pt_mem hsn A ht l₁)).2
      have hrow2 := (mem_row2Finset.mp (row2Pt_mem hsn A ht l₂)).2
      have h12 : (row2Pt hsn A ht l₁).1.2.1 = (row2Pt hsn A ht l₂).1.2.1 :=
        Subtype.ext (hrow1.trans hrow2.symm)
      have hsnd_le : (row2Pt hsn A ht l₁).1.2.2 ≤ (row2Pt hsn A ht l₂).1.2.2 := by
        change (row2Pt hsn A ht l₁).1.2.2.1 ≤ (row2Pt hsn A ht l₂).1.2.2.1
        rw [row2Pt_snd, row2Pt_snd]
        exact hV_lt.le
      have hle : row2Pt hsn A ht l₁ ≤ row2Pt hsn A ht l₂ :=
        Subtype.mk_le_mk.mpr ⟨hle1, h12.le, hsnd_le⟩
      have heq := A.eq (mem_row2Finset.mp (row2Pt_mem hsn A ht l₁)).1
        (mem_row2Finset.mp (row2Pt_mem hsn A ht l₂)).1 hle
      have hsnd := congrArg (fun x : FerrersPoset k n s ↦ x.1.2.2.1) heq
      rw [row2Pt_snd, row2Pt_snd] at hsnd
      exact hV_lt.ne (Subtype.ext hsnd)
    have h1 := chain_le (row2Pt hsn A ht l₁).1.1
    have h2 : (row2Pt hsn A ht l₂).1.1.1 < (row2Pt hsn A ht l₁).1.1.1 := hpt2_lt
    omega

private noncomputable def antichainToQuad {k n s r t : ℕ} (hsn : s ≤ n)
    (A : Order.Antichain (FerrersPoset k n s))
    (hr : (row1Finset A).card = r) (ht : (row2Finset A).card = t) :
    IncSeq k r × IncSeq n r × IncSeq k t × IncSeq s t :=
  ⟨row1X A hr, row1Y A hr, row2U hsn A ht, row2V hsn A ht⟩

private lemma not_isCrossingQuad_antichainToQuad {k n s r t : ℕ} (hsn : s ≤ n)
    (A : Order.Antichain (FerrersPoset k n s))
    (hr : (row1Finset A).card = r) (ht : (row2Finset A).card = t) :
    let q := antichainToQuad hsn A hr ht
    ¬ IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  intro q
  dsimp only [q, antichainToQuad]
  rintro ⟨h, l, hUX, hYV⟩
  set pt1 := row1Pt A hr h
  set pt2 := row2Pt hsn A ht l
  have hpt1_le := chain_le pt1.1.1
  have hpt2_le := chain_le pt2.1.1
  have hUX' : k + 1 - pt2.1.1.1 ≤ k + 1 - pt1.1.1.1 := hUX
  have hp12 : pt1.1.1 ≤ pt2.1.1 := by change pt1.1.1.1 ≤ pt2.1.1.1; omega
  have hr12 : pt1.1.2.1 ≤ pt2.1.2.1 := by
    change pt1.1.2.1.1 ≤ pt2.1.2.1.1
    rw [(mem_row1Finset.mp (row1Pt_mem A hr h)).2,
      (mem_row2Finset.mp (row2Pt_mem hsn A ht l)).2]
    decide
  have hc12 : pt1.1.2.2 ≤ pt2.1.2.2 := by
    change pt1.1.2.2.1 ≤ pt2.1.2.2.1
    have hY_eq : (row1Y A hr h).1 = pt1.1.2.2.1 := by
      simpa [pt1] using congrArg Subtype.val (row1Pt_snd A hr h).symm
    have hV_eq : (row2V hsn A ht l).1 = pt2.1.2.2.1 := (row2Pt_snd hsn A ht l).symm
    change (row1Y A hr h).1 ≤ (row2V hsn A ht l).1 at hYV
    omega
  have heq := A.eq (mem_row1Finset.mp (row1Pt_mem A hr h)).1
    (mem_row2Finset.mp (row2Pt_mem hsn A ht l)).1
    (Subtype.mk_le_mk.mpr ⟨hp12, hr12, hc12⟩)
  have hrow := congrArg (fun x : FerrersPoset k n s ↦ x.1.2.1.1) heq
  rw [(mem_row1Finset.mp (row1Pt_mem A hr h)).2,
    (mem_row2Finset.mp (row2Pt_mem hsn A ht l)).2] at hrow
  omega

private def mkFerrersPt1 {k n s r : ℕ} (hsn : s ≤ n)
    (X : IncSeq k r) (Y : IncSeq n r) (h : Fin r) : FerrersPoset k n s :=
  ⟨(chainMk (k + 1 - (X h).1)
      (by have := chain_le (X h); omega)
      (by have := chain_one_le (X h); omega),
    (chainMk 1 (by decide) (by decide), Y h)),
   (mem_ferrersIdeal_iff hsn _).mpr (Or.inl rfl)⟩

private def mkFerrersPt2 {k n s t : ℕ} (hsn : s ≤ n)
    (U : IncSeq k t) (V : IncSeq s t) (l : Fin t) : FerrersPoset k n s :=
  ⟨(chainMk (k + 1 - (U l).1)
      (by have := chain_le (U l); omega)
      (by have := chain_one_le (U l); omega),
    (chainMk 2 (by decide) (by decide),
      chainMk (V l).1 (chain_one_le (V l)) ((chain_le (V l)).trans hsn))),
   (mem_ferrersIdeal_iff hsn _).mpr (Or.inr ⟨rfl, chain_le (V l)⟩)⟩

private lemma mkFerrersPt1_inj {k n s r : ℕ} (hsn : s ≤ n)
    (X : IncSeq k r) (Y : IncSeq n r) : Function.Injective (mkFerrersPt1 hsn X Y) := by
  intro h₁ h₂ heq
  have hY : Y h₁ = Y h₂ := congrArg (fun x : FerrersPoset k n s ↦ x.1.2.2) heq
  exact Y.strictMono.injective hY

private lemma mkFerrersPt2_inj {k n s t : ℕ} (hsn : s ≤ n)
    (U : IncSeq k t) (V : IncSeq s t) : Function.Injective (mkFerrersPt2 hsn U V) := by
  intro l₁ l₂ heq
  have hV : (V l₁).1 = (V l₂).1 := congrArg (fun x : FerrersPoset k n s ↦ x.1.2.2.1) heq
  exact V.strictMono.injective (Subtype.ext hV)

private def quadToAntichain {k n s r t : ℕ} (hsn : s ≤ n)
    (q : IncSeq k r × IncSeq n r × IncSeq k t × IncSeq s t)
    (hq : ¬ IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2) :
    Order.Antichain (FerrersPoset k n s) where
  carrier := Set.range (mkFerrersPt1 hsn q.1 q.2.1) ∪
    Set.range (mkFerrersPt2 hsn q.2.2.1 q.2.2.2)
  isAntichain' := by
    intro x hx y hy hne hle
    have hx' := hx
    have hy' := hy
    rcases hx' with ⟨h₁, rfl⟩ | ⟨l₁, rfl⟩ <;> rcases hy' with ⟨h₂, rfl⟩ | ⟨l₂, rfl⟩
    · have hp : k + 1 - (q.1 h₁).1 ≤ k + 1 - (q.1 h₂).1 := hle.1
      have ha : (q.2.1 h₁).1 ≤ (q.2.1 h₂).1 := hle.2.2
      have hX_le : q.1 h₂ ≤ q.1 h₁ := by
        change (q.1 h₂).1 ≤ (q.1 h₁).1
        have := chain_le (q.1 h₁)
        have := chain_le (q.1 h₂)
        omega
      have hY_le : q.2.1 h₁ ≤ q.2.1 h₂ := ha
      have hh21 : h₂ ≤ h₁ := q.1.strictMono.le_iff_le.mp hX_le
      have hh12 : h₁ ≤ h₂ := q.2.1.strictMono.le_iff_le.mp hY_le
      have heq : h₁ = h₂ := le_antisymm hh12 hh21
      subst heq
      exact hne rfl
    · have hp : k + 1 - (q.1 h₁).1 ≤ k + 1 - (q.2.2.1 l₂).1 := hle.1
      have ha : (q.2.1 h₁).1 ≤ (q.2.2.2 l₂).1 := hle.2.2
      have := chain_le (q.1 h₁)
      have := chain_le (q.2.2.1 l₂)
      exact hq ⟨h₁, l₂, by omega, ha⟩
    · have hrw : (2 : ℕ) ≤ 1 := hle.2.1
      omega
    · have hp : k + 1 - (q.2.2.1 l₁).1 ≤ k + 1 - (q.2.2.1 l₂).1 := hle.1
      have hc : (q.2.2.2 l₁).1 ≤ (q.2.2.2 l₂).1 := hle.2.2
      have hU_le : q.2.2.1 l₂ ≤ q.2.2.1 l₁ := by
        change (q.2.2.1 l₂).1 ≤ (q.2.2.1 l₁).1
        have := chain_le (q.2.2.1 l₁)
        have := chain_le (q.2.2.1 l₂)
        omega
      have hV_le : q.2.2.2 l₁ ≤ q.2.2.2 l₂ := hc
      have hl21 : l₂ ≤ l₁ := q.2.2.1.strictMono.le_iff_le.mp hU_le
      have hl12 : l₁ ≤ l₂ := q.2.2.2.strictMono.le_iff_le.mp hV_le
      have heq : l₁ = l₂ := le_antisymm hl12 hl21
      subst heq
      exact hne rfl

private lemma mem_quadToAntichain_iff {k n s r t : ℕ} (hsn : s ≤ n)
    (q : IncSeq k r × IncSeq n r × IncSeq k t × IncSeq s t)
    (hq : ¬ IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2) (x : FerrersPoset k n s) :
    x ∈ quadToAntichain hsn q hq ↔
      (∃ h, x = mkFerrersPt1 hsn q.1 q.2.1 h) ∨
        (∃ l, x = mkFerrersPt2 hsn q.2.2.1 q.2.2.2 l) := by
  change x ∈ Set.range (mkFerrersPt1 hsn q.1 q.2.1) ∪
    Set.range (mkFerrersPt2 hsn q.2.2.1 q.2.2.2) ↔ _
  simp [Set.mem_range, eq_comm]

private lemma row1Finset_quadToAntichain {k n s r t : ℕ} (hsn : s ≤ n)
    (q : IncSeq k r × IncSeq n r × IncSeq k t × IncSeq s t)
    (hq : ¬ IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2) :
    row1Finset (quadToAntichain hsn q hq) =
      Finset.univ.image (mkFerrersPt1 hsn q.1 q.2.1) := by
  ext x
  rw [mem_row1Finset, mem_quadToAntichain_iff, Finset.mem_image]
  constructor
  · rintro ⟨⟨h, rfl⟩ | ⟨l, rfl⟩, hx1⟩
    · exact ⟨h, Finset.mem_univ _, rfl⟩
    · simp only [mkFerrersPt2, chainMk_val] at hx1
      omega
  · rintro ⟨h, _, rfl⟩
    exact ⟨Or.inl ⟨h, rfl⟩, rfl⟩

private lemma row2Finset_quadToAntichain {k n s r t : ℕ} (hsn : s ≤ n)
    (q : IncSeq k r × IncSeq n r × IncSeq k t × IncSeq s t)
    (hq : ¬ IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2) :
    row2Finset (quadToAntichain hsn q hq) =
      Finset.univ.image (mkFerrersPt2 hsn q.2.2.1 q.2.2.2) := by
  ext x
  rw [mem_row2Finset, mem_quadToAntichain_iff, Finset.mem_image]
  constructor
  · rintro ⟨⟨h, rfl⟩ | ⟨l, rfl⟩, hx2⟩
    · simp only [mkFerrersPt1, chainMk_val] at hx2
      omega
    · exact ⟨l, Finset.mem_univ _, rfl⟩
  · rintro ⟨l, _, rfl⟩
    exact ⟨Or.inr ⟨l, rfl⟩, rfl⟩

private lemma card_row1Finset_quadToAntichain {k n s r t : ℕ} (hsn : s ≤ n)
    (q : IncSeq k r × IncSeq n r × IncSeq k t × IncSeq s t)
    (hq : ¬ IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2) :
    (row1Finset (quadToAntichain hsn q hq)).card = r := by
  rw [row1Finset_quadToAntichain,
    Finset.card_image_of_injective _ (mkFerrersPt1_inj hsn q.1 q.2.1),
    Finset.card_univ, Fintype.card_fin]

private lemma card_row2Finset_quadToAntichain {k n s r t : ℕ} (hsn : s ≤ n)
    (q : IncSeq k r × IncSeq n r × IncSeq k t × IncSeq s t)
    (hq : ¬ IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2) :
    (row2Finset (quadToAntichain hsn q hq)).card = t := by
  rw [row2Finset_quadToAntichain, Finset.card_image_of_injective _ (mkFerrersPt2_inj hsn _ _),
    Finset.card_univ, Fintype.card_fin]

private lemma quadToAntichain_left_inv {k n s r t : ℕ} (hsn : s ≤ n)
    (A : Order.Antichain (FerrersPoset k n s))
    (hr : (row1Finset A).card = r) (ht : (row2Finset A).card = t) :
    quadToAntichain hsn (antichainToQuad hsn A hr ht)
      (not_isCrossingQuad_antichainToQuad hsn A hr ht) = A := by
  refine Order.Antichain.ext fun x ↦ ?_
  rw [mem_quadToAntichain_iff]
  dsimp only [antichainToQuad]
  set hr1 : (row1ChainSet A).card = r := (card_row1ChainSet A).trans hr
  set ht2 : (row2ChainSet A).card = t := (card_row2ChainSet hsn A).trans ht
  constructor
  · rintro (⟨h, rfl⟩ | ⟨l, rfl⟩)
    · have hpt1_eq : mkFerrersPt1 hsn (row1X A hr) (row1Y A hr) h = row1Pt A hr h := by
        apply Subtype.ext
        ext
        · simp only [mkFerrersPt1, row1X, chainMk_val]
          have := chain_one_le (row1Pt A hr h).1.1
          have := chain_le (row1Pt A hr h).1.1
          omega
        · exact (mem_row1Finset.mp (row1Pt_mem A hr h)).2.symm
        · exact congrArg Subtype.val (row1Pt_snd A hr h).symm
      rw [hpt1_eq]
      exact (mem_row1Finset.mp (row1Pt_mem A hr h)).1
    · have hpt2_eq : mkFerrersPt2 hsn (row2U hsn A ht) (row2V hsn A ht) l = row2Pt hsn A ht l := by
        apply Subtype.ext
        ext
        · simp only [mkFerrersPt2, row2U, chainMk_val]
          have := chain_one_le (row2Pt hsn A ht l).1.1
          have := chain_le (row2Pt hsn A ht l).1.1
          omega
        · exact (mem_row2Finset.mp (row2Pt_mem hsn A ht l)).2.symm
        · exact (row2Pt_snd hsn A ht l).symm
      rw [hpt2_eq]
      exact (mem_row2Finset.mp (row2Pt_mem hsn A ht l)).1
  · intro hxA
    rcases chain_two_cases x.1.2.1 with hrow1 | hrow2
    · have hx_row1 : x ∈ row1Finset A := mem_row1Finset.mpr ⟨hxA, hrow1⟩
      have hx_img : x.1.2.2 ∈ row1ChainSet A := Finset.mem_image_of_mem _ hx_row1
      have hrange : Set.range ((row1ChainSet A).orderEmbOfFin hr1) =
          (row1ChainSet A : Set (Chain n)) :=
        Finset.range_orderEmbOfFin (row1ChainSet A) hr1
      have hx_rng : x.1.2.2 ∈ Set.range ((row1ChainSet A).orderEmbOfFin hr1) := by
        rwa [hrange]
      obtain ⟨h, hh⟩ := hx_rng
      have hYh : row1Y A hr h = x.1.2.2 := hh
      have hx_pt1 : x = row1Pt A hr h :=
        injOn_row1Finset_snd A hx_row1 (row1Pt_mem A hr h)
          (hYh.symm.trans (row1Pt_snd A hr h).symm)
      refine Or.inl ⟨h, ?_⟩
      apply Subtype.ext
      ext
      · simp only [mkFerrersPt1, row1X, chainMk_val]
        have := chain_one_le (row1Pt A hr h).1.1
        have := chain_le (row1Pt A hr h).1.1
        rw [hx_pt1]
        omega
      · exact hrow1
      · exact congrArg (fun z : Chain n ↦ z.1) hYh.symm
    · have hx_row2 : x ∈ row2Finset A := mem_row2Finset.mpr ⟨hxA, hrow2⟩
      have hx_le_s : x.1.2.2.1 ≤ s := by
        have hmem := (mem_ferrersIdeal_iff hsn _).mp x.2
        rcases hmem with h1 | ⟨_, hle⟩
        · omega
        · exact hle
      let cx : Chain s := chainMk x.1.2.2.1 (chain_one_le x.1.2.2) hx_le_s
      have hcx_mem : cx ∈ row2ChainSet A := by
        classical
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx_row2, rfl⟩
      have hrange : Set.range ((row2ChainSet A).orderEmbOfFin ht2) =
          (row2ChainSet A : Set (Chain s)) :=
        Finset.range_orderEmbOfFin (row2ChainSet A) ht2
      have hcx_rng : cx ∈ Set.range ((row2ChainSet A).orderEmbOfFin ht2) := by
        rwa [hrange]
      obtain ⟨l, hl⟩ := hcx_rng
      have hVl : row2V hsn A ht l = cx := hl
      have hx_pt2 : x = row2Pt hsn A ht l :=
        injOn_row2Finset_snd_val A hx_row2 (row2Pt_mem hsn A ht l)
          ((congrArg Subtype.val hVl).symm.trans (row2Pt_snd hsn A ht l).symm)
      refine Or.inr ⟨l, ?_⟩
      apply Subtype.ext
      ext
      · simp only [mkFerrersPt2, row2U, chainMk_val]
        have := chain_one_le (row2Pt hsn A ht l).1.1
        have := chain_le (row2Pt hsn A ht l).1.1
        rw [hx_pt2]
        omega
      · exact hrow2
      · exact congrArg (fun z : Chain s ↦ z.1) hVl.symm

private lemma quadToAntichain_right_inv {k n s r t : ℕ} (hsn : s ≤ n)
    (q : IncSeq k r × IncSeq n r × IncSeq k t × IncSeq s t)
    (hq : ¬ IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2) :
    antichainToQuad hsn (quadToAntichain hsn q hq)
      (card_row1Finset_quadToAntichain hsn q hq)
      (card_row2Finset_quadToAntichain hsn q hq) = q := by
  let A := quadToAntichain hsn q hq
  have hr := card_row1Finset_quadToAntichain hsn q hq
  have ht := card_row2Finset_quadToAntichain hsn q hq
  have hr1 : (row1ChainSet A).card = r := (card_row1ChainSet A).trans hr
  have ht2 : (row2ChainSet A).card = t := (card_row2ChainSet hsn A).trans ht
  have hS1 : row1ChainSet A = Finset.univ.image q.2.1 := by
    rw [row1ChainSet, row1Finset_quadToAntichain, Finset.image_image]
    ext a
    simp [mkFerrersPt1]
  have hY'_eq : row1Y A hr = q.2.1 := by
    apply IncSeq.ext
    funext h
    have huniq := Finset.orderEmbOfFin_unique hr1
      (fun m ↦ by
        rw [hS1]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ m))
      q.2.1.strictMono
    exact (congrArg (fun g : Fin r → Chain n ↦ g h) huniq).symm
  have hS2 : row2ChainSet A = Finset.univ.image q.2.2.2 := by
    classical
    ext c
    simp only [row2ChainSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [row2Finset_quadToAntichain]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨l, rfl⟩, hxc⟩
      exact ⟨l, Subtype.ext hxc⟩
    · rintro ⟨l, rfl⟩
      exact ⟨mkFerrersPt2 hsn q.2.2.1 q.2.2.2 l, ⟨l, rfl⟩, rfl⟩
  have hV'_eq : row2V hsn A ht = q.2.2.2 := by
    apply IncSeq.ext
    funext l
    have huniq := Finset.orderEmbOfFin_unique ht2
      (fun m ↦ by
        rw [hS2]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ m))
      q.2.2.2.strictMono
    exact (congrArg (fun g : Fin t → Chain s ↦ g l) huniq).symm
  have hX'_eq : row1X A hr = q.1 := by
    apply IncSeq.ext
    funext h
    have hmk_mem : mkFerrersPt1 hsn q.1 q.2.1 h ∈ row1Finset A := by
      rw [row1Finset_quadToAntichain]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ h)
    have hpt1_eq : row1Pt A hr h = mkFerrersPt1 hsn q.1 q.2.1 h :=
      injOn_row1Finset_snd A (row1Pt_mem A hr h) hmk_mem
        ((row1Pt_snd A hr h).trans (congrArg (fun f ↦ f h) hY'_eq))
    apply Subtype.ext
    simp only [row1X, chainMk_val]
    rw [hpt1_eq]
    simp only [mkFerrersPt1, chainMk_val]
    have h1 := chain_one_le (q.1 h)
    have h2 := chain_le (q.1 h)
    omega
  have hU'_eq : row2U hsn A ht = q.2.2.1 := by
    apply IncSeq.ext
    funext l
    have hmk_mem : mkFerrersPt2 hsn q.2.2.1 q.2.2.2 l ∈ row2Finset A := by
      rw [row2Finset_quadToAntichain]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
    have hpt2_eq : row2Pt hsn A ht l = mkFerrersPt2 hsn q.2.2.1 q.2.2.2 l :=
      injOn_row2Finset_snd_val A (row2Pt_mem hsn A ht l) hmk_mem
        ((row2Pt_snd hsn A ht l).trans (congrArg (fun f ↦ (f l).1) hV'_eq))
    apply Subtype.ext
    simp only [row2U, chainMk_val]
    rw [hpt2_eq]
    simp only [mkFerrersPt2, chainMk_val]
    have h1 := chain_one_le (q.2.2.1 l)
    have h2 := chain_le (q.2.2.1 l)
    omega
  exact Prod.ext hX'_eq (Prod.ext hY'_eq (Prod.ext hU'_eq hV'_eq))

private lemma card_antichains_with_row_sizes {k n s r t : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hsn : s ≤ n) :
    (((antichainFinset (FerrersPoset k n s)).filter
        fun A ↦ (row1Finset A).card = r ∧ (row2Finset A).card = t).card : ℝ) =
      ((n.choose r * k.choose r * s.choose t * k.choose t : ℕ) : ℝ) -
        ((chooseZ (n - 1) ((r : ℤ) - 1) * (k + 1).choose (r + 1) *
          (s + 1).choose (t + 1) * chooseZ (k - 1) ((t : ℤ) - 1) : ℕ) : ℝ) := by
  classical
  have hbij :
      ((antichainFinset (FerrersPoset k n s)).filter
        fun A ↦ (row1Finset A).card = r ∧ (row2Finset A).card = t).card =
        ((Finset.univ : Finset (IncSeq k r × IncSeq n r × IncSeq k t × IncSeq s t)).filter
          fun q : IncSeq k r × IncSeq n r × IncSeq k t × IncSeq s t ↦
            ¬ IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2).card := by
    refine Finset.card_bij
      (fun A hA ↦
        let hrt := (Finset.mem_filter.mp hA).2
        antichainToQuad hsn A hrt.1 hrt.2) ?_ ?_ ?_
    · intro A hA
      have hrt := (Finset.mem_filter.mp hA).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        not_isCrossingQuad_antichainToQuad hsn A hrt.1 hrt.2⟩
    · intro A₁ hA₁ A₂ hA₂ heq
      have hrt₁ := (Finset.mem_filter.mp hA₁).2
      have hrt₂ := (Finset.mem_filter.mp hA₂).2
      have hL₁ := quadToAntichain_left_inv hsn A₁ hrt₁.1 hrt₁.2
      have hL₂ := quadToAntichain_left_inv hsn A₂ hrt₂.1 hrt₂.2
      have hq₁ := not_isCrossingQuad_antichainToQuad hsn A₁ hrt₁.1 hrt₁.2
      have hq₂ := not_isCrossingQuad_antichainToQuad hsn A₂ hrt₂.1 hrt₂.2
      calc A₁ = quadToAntichain hsn (antichainToQuad hsn A₁ hrt₁.1 hrt₁.2) hq₁ := hL₁.symm
        _ = quadToAntichain hsn (antichainToQuad hsn A₂ hrt₂.1 hrt₂.2) hq₂ := by
            congr 1
        _ = A₂ := hL₂
    · intro q hq
      have hnc : ¬ IsCrossingQuad q.1 q.2.1 q.2.2.1 q.2.2.2 := (Finset.mem_filter.mp hq).2
      refine ⟨quadToAntichain hsn q hnc, Finset.mem_filter.mpr ⟨mem_antichainFinset _,
        card_row1Finset_quadToAntichain hsn q hnc,
        card_row2Finset_quadToAntichain hsn q hnc⟩, ?_⟩
      exact quadToAntichain_right_inv hsn q hnc
  rw [hbij, card_noncrossing_quadruples_cast hn hk le_rfl hsn]
  congr 1
  · congr 1
    ring
  · congr 1
    rw [show ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((t : ℤ) + 1) = ((t + 1 : ℕ) : ℤ) by push_cast; ring,
      chooseZ_natCast, chooseZ_natCast]
    ring

/-! ### Bivariate Coefficient Formula and Rank-One Factorization -/

private lemma coeff_X_zero_pow_mul_X_one_pow (r t : ℕ) (m : Fin 2 →₀ ℕ) :
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ r *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ t).coeff m =
      if m 0 = r ∧ m 1 = t then 1 else 0 := by
  have heq :
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ r *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ t =
        MvPolynomial.monomial (Finsupp.single 0 r + Finsupp.single 1 t) (1 : ℝ) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
  rw [heq, MvPolynomial.coeff_monomial]
  have hiff : Finsupp.single 0 r + Finsupp.single 1 t = m ↔ m 0 = r ∧ m 1 = t := by
    constructor
    · intro h
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        add_zero, zero_add] at h0 h1
      exact ⟨h0.symm, h1.symm⟩
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i
      · simp [h0]
      · simp [h1]
  by_cases hm : m 0 = r ∧ m 1 = t
  · simp [hm, hiff.mpr hm]
  · have hne : Finsupp.single 0 r + Finsupp.single 1 t ≠ m := fun h ↦ hm (hiff.mp h)
    simp [hm, hne]

private lemma coeff_bivarF_general {k n s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hsn : s ≤ n)
    (m : Fin 2 →₀ ℕ) :
    (bivarF k n s).coeff m =
      ((n.choose (m 0) * k.choose (m 0) * s.choose (m 1) * k.choose (m 1) : ℕ) : ℝ) -
        ((chooseZ (n - 1) (((m 0 : ℕ) : ℤ) - 1) * (k + 1).choose (m 0 + 1) *
          (s + 1).choose (m 1 + 1) * chooseZ (k - 1) (((m 1 : ℕ) : ℤ) - 1) : ℕ) : ℝ) := by
  classical
  rw [bivarF_def, MvPolynomial.coeff_sum]
  have hsum :
      (∑ A ∈ antichainFinset (FerrersPoset k n s),
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^
            ({x ∈ (A : Set (FerrersPoset k n s)) | x.1.2.1.1 = 1}).ncard *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^
            ({x ∈ (A : Set (FerrersPoset k n s)) | x.1.2.1.1 = 2}).ncard).coeff m) =
        (((antichainFinset (FerrersPoset k n s)).filter
          fun A ↦ (row1Finset A).card = m 0 ∧ (row2Finset A).card = m 1).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [← row1Finset_card_eq_ncard A, ← row2Finset_card_eq_ncard A,
      coeff_X_zero_pow_mul_X_one_pow]
    by_cases h1 : m 0 = (row1Finset A).card <;> by_cases h2 : m 1 = (row2Finset A).card
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h2]
    · simp [h1, h2, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1]
  rw [hsum]
  exact card_antichains_with_row_sizes hn hk hsn

/-- Exact `(u^r v^t)`-coefficient formula for `\mathcal{F}^k_{n,s}(u, v)` when `1 ≤ n`, `1 ≤ k`,
and `s ≤ n`. -/
theorem coeff_bivarF {k n s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hsn : s ≤ n) (r t : ℕ) :
    (bivarF k n s).coeff (Finsupp.single 0 r + Finsupp.single 1 t) =
      ((n.choose r * k.choose r * s.choose t * k.choose t : ℕ) : ℝ) -
        ((chooseZ (n - 1) ((r : ℤ) - 1) * (k + 1).choose (r + 1) *
          (s + 1).choose (t + 1) * chooseZ (k - 1) ((t : ℤ) - 1) : ℕ) : ℝ) := by
  have hm0 : ((Finsupp.single 0 r + Finsupp.single 1 t : Fin 2 →₀ ℕ)) 0 = r := by simp
  have hm1 : ((Finsupp.single 0 r + Finsupp.single 1 t : Fin 2 →₀ ℕ)) 1 = t := by simp
  rw [coeff_bivarF_general hn hk hsn, hm0, hm1]

private lemma bivar_term_eq_zero_of_gt {k n s r t : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hgt : min n k < r ∨ min s k < t) :
    ((n.choose r * k.choose r * s.choose t * k.choose t : ℕ) : ℝ) -
      ((chooseZ (n - 1) ((r : ℤ) - 1) * (k + 1).choose (r + 1) *
        (s + 1).choose (t + 1) * chooseZ (k - 1) ((t : ℤ) - 1) : ℕ) : ℝ) = 0 := by
  rcases hgt with hr | ht
  · rcases min_lt_iff.mp hr with hrn | hrk
    · have hc1 : n.choose r = 0 := Nat.choose_eq_zero_of_lt hrn
      have hc2 : chooseZ (n - 1) ((r : ℤ) - 1) = 0 := by
        rw [chooseZ_of_gt (by omega)]
      simp [hc1, hc2]
    · have hc1 : k.choose r = 0 := Nat.choose_eq_zero_of_lt hrk
      have hc2 : (k + 1).choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc1, hc2]
  · rcases min_lt_iff.mp ht with hts | htk
    · have hc1 : s.choose t = 0 := Nat.choose_eq_zero_of_lt hts
      have hc2 : (s + 1).choose (t + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc1, hc2]
    · have hc1 : k.choose t = 0 := Nat.choose_eq_zero_of_lt htk
      have hc2 : chooseZ (k - 1) ((t : ℤ) - 1) = 0 := by
        rw [chooseZ_of_gt (by omega)]
      simp [hc1, hc2]

/-- Explicit bivariate summation formula for `\mathcal{F}^k_{n,s}(u, v)` in terms of extended
binomial coefficients when `1 ≤ n`, `1 ≤ k`, and `s ≤ n`. -/
theorem bivarF_eq_sum_chooseZ {k n s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hsn : s ≤ n) :
    bivarF k n s =
      ∑ r ∈ Finset.range (min n k + 1), ∑ t ∈ Finset.range (min s k + 1),
        MvPolynomial.C
          (((n.choose r * k.choose r * s.choose t * k.choose t : ℕ) : ℝ) -
            ((chooseZ (n - 1) ((r : ℤ) - 1) * (k + 1).choose (r + 1) *
              (s + 1).choose (t + 1) * chooseZ (k - 1) ((t : ℤ) - 1) : ℕ) : ℝ)) *
          MvPolynomial.X 0 ^ r * MvPolynomial.X 1 ^ t := by
  ext m
  rw [coeff_bivarF_general hn hk hsn, MvPolynomial.coeff_sum]
  have hterm : ∀ (a : ℝ) (r t : ℕ),
      (MvPolynomial.C a * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ r *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ t).coeff m =
        a * if m 0 = r ∧ m 1 = t then 1 else 0 := fun a r t ↦ by
    rw [mul_assoc, MvPolynomial.coeff_C_mul, coeff_X_zero_pow_mul_X_one_pow]
  simp_rw [MvPolynomial.coeff_sum, hterm]
  by_cases hm : m 0 < min n k + 1 ∧ m 1 < min s k + 1
  · rw [Finset.sum_eq_single (m 0)]
    · rw [Finset.sum_eq_single (m 1)]
      · simp
      · intro t _ ht
        simp [ht.symm]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hm.2) hnot
    · intro r _ hr
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp [hr.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hm.1) hnot
  · have hsum0 :
        (∑ r ∈ Finset.range (min n k + 1), ∑ t ∈ Finset.range (min s k + 1),
          (((n.choose r * k.choose r * s.choose t * k.choose t : ℕ) : ℝ) -
            ((chooseZ (n - 1) ((r : ℤ) - 1) * (k + 1).choose (r + 1) *
              (s + 1).choose (t + 1) * chooseZ (k - 1) ((t : ℤ) - 1) : ℕ) : ℝ)) *
            if m 0 = r ∧ m 1 = t then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun t ht ↦ ?_
      have hr' := Finset.mem_range.mp hr
      have ht' := Finset.mem_range.mp ht
      have hne : ¬ (m 0 = r ∧ m 1 = t) := by
        rintro ⟨rfl, rfl⟩
        exact hm ⟨hr', ht'⟩
      simp [hne]
    have hgt : min n k < m 0 ∨ min s k < m 1 := by omega
    rw [bivar_term_eq_zero_of_gt hn hk hgt, hsum0]

private lemma coeff_aeval_X0_mul_aeval_X1 (p q : ℝ[X]) (m : Fin 2 →₀ ℕ) :
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) p *
        Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) q).coeff m =
      p.coeff (m 0) * q.coeff (m 1) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp₁, hp₂]
  | monomial r a =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hq₁, hq₂]
    | monomial t b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hC : ∀ x : ℝ, algebraMap ℝ (MvPolynomial (Fin 2) ℝ) x = MvPolynomial.C x :=
        fun _ ↦ rfl
      rw [hC, hC]
      have hmul :
          (MvPolynomial.C a * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ r) *
            (MvPolynomial.C b * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ t) =
            MvPolynomial.C (a * b) *
              ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ r *
                (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ t) := by
        rw [MvPolynomial.C_mul]
        ring
      rw [hmul, MvPolynomial.coeff_C_mul, coeff_X_zero_pow_mul_X_one_pow]
      by_cases hr : m 0 = r <;> by_cases ht : m 1 = t <;> simp [hr, ht]

private lemma succ_mul_choose_eq (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  by_cases hk : k ≤ n
  · have hk1 : k + 1 ≤ n + 1 := by omega
    have h1 := Nat.choose_mul_factorial_mul_factorial hk
    have h2 := Nat.choose_mul_factorial_mul_factorial hk1
    have hpos : 0 < Nat.factorial k * Nat.factorial (n - k) :=
      Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos _)
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    rw [Nat.factorial_succ, Nat.succ_sub_succ_eq_sub] at h2
    calc ((n + 1) * n.choose k) * (Nat.factorial k * Nat.factorial (n - k))
        = (n + 1) * (n.choose k * Nat.factorial k * Nat.factorial (n - k)) := by ring
      _ = (n + 1) * Nat.factorial n := by rw [h1]
      _ = Nat.factorial (n + 1) := (Nat.factorial_succ n).symm
      _ = (n + 1).choose (k + 1) * ((k + 1) * Nat.factorial k) * Nat.factorial (n - k) := h2.symm
      _ = ((n + 1).choose (k + 1) * (k + 1)) * (Nat.factorial k * Nat.factorial (n - k)) := by
        ring
  · have hlt : n < k := Nat.lt_of_not_ge hk
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma choose_left_ratio {n k r : ℕ} (hn : 1 ≤ n) :
    ((chooseZ (n - 1) ((r : ℤ) - 1) * (k + 1).choose (r + 1) : ℕ) : ℝ) =
      ((k : ℝ) + 1) / (n : ℝ) * ((r : ℝ) / ((r : ℝ) + 1)) *
        ((n.choose r * k.choose r : ℕ) : ℝ) := by
  cases r with
  | zero => simp
  | succ r' =>
    rw [show ((r' + 1 : ℕ) : ℤ) - 1 = (r' : ℤ) by push_cast; ring, chooseZ_natCast]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hr_ne : ((r' : ℝ) + 1) + 1 ≠ 0 := by positivity
    have h1 : n * (n - 1).choose r' = n.choose (r' + 1) * (r' + 1) := by
      have h := succ_mul_choose_eq (n - 1) r'
      rwa [Nat.sub_add_cancel hn] at h
    have h2 : (k + 1) * k.choose (r' + 1) = (k + 1).choose (r' + 2) * (r' + 2) :=
      succ_mul_choose_eq k (r' + 1)
    have hnat :
        n * (r' + 2) * ((n - 1).choose r' * (k + 1).choose (r' + 2)) =
          (k + 1) * (r' + 1) * (n.choose (r' + 1) * k.choose (r' + 1)) := by
      calc n * (r' + 2) * ((n - 1).choose r' * (k + 1).choose (r' + 2))
          = (n * (n - 1).choose r') * ((k + 1).choose (r' + 2) * (r' + 2)) := by ring
        _ = (n.choose (r' + 1) * (r' + 1)) * ((k + 1) * k.choose (r' + 1)) := by rw [h1, h2]
        _ = (k + 1) * (r' + 1) * (n.choose (r' + 1) * k.choose (r' + 1)) := by ring
    have hreal :
        (n : ℝ) * (((r' : ℝ) + 1) + 1) *
            (((n - 1).choose r' : ℝ) * (((k + 1).choose (r' + 1 + 1) : ℕ) : ℝ)) =
          ((k : ℝ) + 1) * ((r' : ℝ) + 1) *
            (((n.choose (r' + 1) : ℕ) : ℝ) * ((k.choose (r' + 1) : ℕ) : ℝ)) := by
      have h' :
          ((n * (r' + 1 + 1) * ((n - 1).choose r' * (k + 1).choose (r' + 1 + 1)) : ℕ) : ℝ) =
            (((k + 1) * (r' + 1) * (n.choose (r' + 1) * k.choose (r' + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at h'
      exact h'
    push_cast
    field_simp [hn_ne, hr_ne]
    linear_combination hreal

private lemma choose_right_ratio {s k t : ℕ} (hk : 1 ≤ k) :
    (((s + 1).choose (t + 1) * chooseZ (k - 1) ((t : ℤ) - 1) : ℕ) : ℝ) =
      ((s : ℝ) + 1) / (k : ℝ) * ((t : ℝ) / ((t : ℝ) + 1)) *
        ((s.choose t * k.choose t : ℕ) : ℝ) := by
  cases t with
  | zero => simp
  | succ t' =>
    rw [show ((t' + 1 : ℕ) : ℤ) - 1 = (t' : ℤ) by push_cast; ring, chooseZ_natCast]
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have ht_ne : ((t' : ℝ) + 1) + 1 ≠ 0 := by positivity
    have h1 : k * (k - 1).choose t' = k.choose (t' + 1) * (t' + 1) := by
      have h := succ_mul_choose_eq (k - 1) t'
      rwa [Nat.sub_add_cancel hk] at h
    have h2 : (s + 1) * s.choose (t' + 1) = (s + 1).choose (t' + 2) * (t' + 2) :=
      succ_mul_choose_eq s (t' + 1)
    have hnat :
        k * (t' + 2) * ((s + 1).choose (t' + 2) * (k - 1).choose t') =
          (s + 1) * (t' + 1) * (s.choose (t' + 1) * k.choose (t' + 1)) := by
      calc k * (t' + 2) * ((s + 1).choose (t' + 2) * (k - 1).choose t')
          = ((s + 1).choose (t' + 2) * (t' + 2)) * (k * (k - 1).choose t') := by ring
        _ = ((s + 1) * s.choose (t' + 1)) * (k.choose (t' + 1) * (t' + 1)) := by rw [h1, h2]
        _ = (s + 1) * (t' + 1) * (s.choose (t' + 1) * k.choose (t' + 1)) := by ring
    have hreal :
        (k : ℝ) * (((t' : ℝ) + 1) + 1) *
            ((((s + 1).choose (t' + 1 + 1) : ℕ) : ℝ) * (((k - 1).choose t' : ℕ) : ℝ)) =
          ((s : ℝ) + 1) * ((t' : ℝ) + 1) *
            (((s.choose (t' + 1) : ℕ) : ℝ) * ((k.choose (t' + 1) : ℕ) : ℝ)) := by
      have h' :
          ((k * (t' + 1 + 1) * ((s + 1).choose (t' + 1 + 1) * (k - 1).choose t') : ℕ) : ℝ) =
            (((s + 1) * (t' + 1) * (s.choose (t' + 1) * k.choose (t' + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at h'
      exact h'
    push_cast
    field_simp [hk_ne, ht_ne]
    linear_combination hreal

/-- Rank-one factorization of `\mathcal{F}^k_{n,s}(u, v)` in terms of `H_{n,k}`, `H_{s,k}`, and
the operator `T` when `1 ≤ n`, `1 ≤ k`, and `s ≤ n`. -/
theorem bivarF_eq_rankOne {k n s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hsn : s ≤ n) :
    bivarF k n s =
      Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) (HPoly n k) *
          Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) (HPoly s k) -
        MvPolynomial.C (((k : ℝ) + 1) * ((s : ℝ) + 1) / ((n : ℝ) * k)) *
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) (TOp (HPoly n k)) *
            Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) (TOp (HPoly s k))) := by
  ext m
  rw [coeff_bivarF_general hn hk hsn, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    MvPolynomial.coeff_C_mul, coeff_aeval_X0_mul_aeval_X1, coeff_aeval_X0_mul_aeval_X1,
    coeff_HPoly, coeff_HPoly, coeff_TOp, coeff_TOp, coeff_HPoly, coeff_HPoly]
  have h1 :
      ((chooseZ (n - 1) (((m 0 : ℕ) : ℤ) - 1) * (k + 1).choose (m 0 + 1) *
          (s + 1).choose (m 1 + 1) * chooseZ (k - 1) (((m 1 : ℕ) : ℤ) - 1) : ℕ) : ℝ) =
        ((chooseZ (n - 1) (((m 0 : ℕ) : ℤ) - 1) * (k + 1).choose (m 0 + 1) : ℕ) : ℝ) *
          (((s + 1).choose (m 1 + 1) * chooseZ (k - 1) (((m 1 : ℕ) : ℤ) - 1) : ℕ) : ℝ) := by
    push_cast
    ring
  have h2 :
      ((n.choose (m 0) * k.choose (m 0) * s.choose (m 1) * k.choose (m 1) : ℕ) : ℝ) =
        ((n.choose (m 0) * k.choose (m 0) : ℕ) : ℝ) *
          ((s.choose (m 1) * k.choose (m 1) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [h2, h1, choose_left_ratio hn, choose_right_ratio hk]
  ring

end Papers.arxiv_2609_25717
