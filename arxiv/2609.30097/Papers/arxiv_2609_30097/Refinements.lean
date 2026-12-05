module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Luc Baril, José L. Ramírez, Samuel
   Ramírez, "Fibonacci Polyominoes: Refined Enumeration and Dyck-Path Bijections",
   arXiv:2609.30097, https://arxiv.org/abs/2609.30097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30097.DyckMotzkin
import Mathlib.Tactic.LinearCombination

/-!
# Refined Enumerations of Fibonacci Polyominoes: Narayana and Motzkin Distributions

Formalization of Section 4 (`lines 1896–2221`) of Jean-Luc Baril, José L. Ramírez, and Samuel
Ramírez, *Fibonacci Polyominoes: Refined Enumeration and Dyck-Path Bijections*
(`arXiv:2609.30097`), under standard Lean axioms. All declarations live in
`Papers.arxiv_2609_30097`.

## Main declarations
- Bridges (`StatisticBridges`): `des_eq_seqAsc_polyToSeqGeTwo`, `lmin_eq_seqRlmin_polyToSeqGeTwo`,
  `lev_eq_seqLev_polyToSeqGeTwo`, `des_eq_seqAsc_polyToSeqEqOne_add_one`,
  `lmin_eq_seqRlmin_polyToSeqEqOne_add_one`, `lev_eq_seqLev_polyToSeqEqOne`.
- Section 4.1 (`DescentsAndMinima`): `card_seqSetA_filter_asc_rlmin`,
  `card_fibPolysOfPerim_filter_des_lmin` (Thm 4.1), `card_fibPolysOfPerim_filter_des`,
  `card_fibPolysOfPerim_one_filter_des` (Cor 4.2), `card_fibPolysOfPerim_filter_lmin`,
  `card_fibPolysOfPerim_one_filter_lmin` (Cor 4.3).
- Section 4.2 (`ThreeStatistics`, `Theorem45AndDiagonal`): `seqThreeStats`, `seqThreeStats_eq`
  (Prop 4.4), `card_fibPolysOfPerim_filter_des_lmin_lev` (Thm 4.5), `seqThreeStats_r_zero`,
  `card_fibPolysOfPerim_diag_filter_des_lmin_lev`,
  `card_fibPolysOfPerim_diag_filter_des_lmin_lev_eq_div` (Cor 4.6),
  `diag_des_lev_range_iff_int`, `dvd_factorial_fibPolysOfPerim_diag_filter_des_lev`,
  `card_fibPolysOfPerim_diag_filter_des_lev` (Cor 4.7),
  `card_fibPolysOfPerim_diag_filter_lev`, `card_fibPolysOfPerim_diag_filter_lev_zero` (Cor 4.8).

## Source correspondence
- `main-2.tex`:
  - Section 4.1 (, ,
    , `lines 1896–1991`): Theorem 4.1 and Corollaries 4.2–4.3.
  - Section 4.2 (,
    , ,
    , `lines 2009–2221`, with Corollary 4.6 at `lines 2163–2179`):
    `seqThreeStats`, Proposition 4.4, Theorem 4.5, and diagonal Corollaries 4.6–4.8.

## Formalization Notes
None.
-/

@[expose] public section

open Combinatorics Combinatorics.Grid

namespace Papers.arxiv_2609_30097

section StatisticBridges

private lemma list_getD_eq_getElem_any (d : ℕ) :
    ∀ (l : List ℕ) (k : ℕ) (hk : k < l.length), l.getD k d = l[k]
  | _ :: _, 0, _ => rfl
  | _ :: t, k + 1, hk => list_getD_eq_getElem_any d t k (by simpa using hk)

private lemma length_polyToSeqGeTwo (P : FibonacciPolyomino) :
    (polyToSeqGeTwo P).length = P.numCols := by
  rw [polyToSeqGeTwo_def, List.length_map, List.length_reverse, P.length_heights]

private lemma getD_polyToSeqGeTwo {P : FibonacciPolyomino} {k : ℕ} (hk : k < P.numCols) :
    (polyToSeqGeTwo P).getD k 0 = P.colHeight (P.numCols - 1 - k) - 2 := by
  rw [polyToSeqGeTwo_def, list_getD_eq_getElem_any 0 _ k (by simp [P.length_heights]; omega),
    List.getElem_map, List.getElem_reverse,
    P.getElem_heights (by simp [P.length_heights]; omega), P.length_heights]

private lemma two_le_colHeight_of_last {P : FibonacciPolyomino}
    (hlast : 2 ≤ P.colHeight (P.numCols - 1)) {i : ℕ} (hi : i < P.numCols) : 2 ≤ P.colHeight i :=
  if h : i = P.numCols - 1 then h ▸ hlast else P.two_le_colHeight (by omega)

private lemma length_polyToSeqEqOne (P : FibonacciPolyomino) :
    (polyToSeqEqOne P).length = P.numCols - 1 := by
  rw [polyToSeqEqOne_def]; simp [P.length_heights]

private lemma getD_polyToSeqEqOne {P : FibonacciPolyomino} {k : ℕ} (hk : k < P.numCols - 1) :
    (polyToSeqEqOne P).getD k 0 = P.colHeight (P.numCols - 2 - k) - 2 := by
  rw [polyToSeqEqOne_def, list_getD_eq_getElem_any 0 _ k (by simp [P.length_heights]; omega),
    List.getElem_map, List.getElem_reverse, List.getElem_dropLast,
    P.getElem_heights (by simp [P.length_heights]; omega), List.length_dropLast, P.length_heights]
  congr 2

private lemma card_adj_rev {P : FibonacciPolyomino} (m' : ℕ) (a : List ℕ) (hlen : a.length = m')
    (hget : ∀ k < m', a.getD k 0 = P.colHeight (m' - 1 - k) - 2)
    (hge2 : ∀ i < m', 2 ≤ P.colHeight i) (R : ℕ → ℕ → Prop) [DecidableRel R]
    (hR : ∀ x y, 2 ≤ x → 2 ≤ y → (R (x - 2) (y - 2) ↔ R x y)) :
    ((Finset.range (m' - 1)).filter fun i ↦ R (P.colHeight (i + 1)) (P.colHeight i)).card =
      ((Finset.range (a.length - 1)).filter
        fun j ↦ R (a.getD j 0) (a.getD (j + 1) 0)).card := by
  have hrw : ∀ j < m' - 1, R (a.getD j 0) (a.getD (j + 1) 0) ↔
      R (P.colHeight (m' - 1 - j)) (P.colHeight (m' - 2 - j)) := fun j hj ↦ by
    rw [hget _ (by omega), hget _ (by omega), show m' - 1 - (j + 1) = m' - 2 - j by omega]
    exact hR _ _ (hge2 _ (by omega)) (hge2 _ (by omega))
  rw [hlen]; refine Finset.card_bij (fun i _ ↦ m' - 2 - i) (fun i hi ↦ ?_)
    (fun _ hi₁ _ hi₂ _ ↦ by rw [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂; omega)
    (fun j hj ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_range] at hi ⊢; refine ⟨by omega, (hrw _ (by omega)).mpr ?_⟩
    simpa [show m' - 1 - (m' - 2 - i) = i + 1 by omega, show m' - 2 - (m' - 2 - i) = i by omega]
      using hi.2
  · rw [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨m' - 2 - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    simpa [show m' - 2 - j + 1 = m' - 1 - j by omega] using (hrw j hj.1).mp hj.2

private lemma card_lmin_rev {P : FibonacciPolyomino} (m' : ℕ) (a : List ℕ) (hlen : a.length = m')
    (hget : ∀ k < m', a.getD k 0 = P.colHeight (m' - 1 - k) - 2)
    (hge2 : ∀ i < m', 2 ≤ P.colHeight i) :
    ((Finset.range m').filter fun i ↦ ∀ j < i, P.colHeight i < P.colHeight j).card =
      seqRlmin a := by
  rw [seqRlmin_def, hlen]; refine Finset.card_bij (fun i _ ↦ m' - 1 - i) (fun i hi ↦ ?_)
    (fun _ hi₁ _ hi₂ _ ↦ by rw [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂; omega)
    (fun k hk ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_range] at hi ⊢; refine ⟨by omega, fun r hr _ ↦ ?_⟩
    have := hge2 i hi.1; have := hge2 (m' - 1 - r) (by omega)
    have := hi.2 (m' - 1 - r) (by omega)
    rw [hget _ (by omega), hget r hr, show m' - 1 - (m' - 1 - i) = i by omega]; omega
  · rw [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨m' - 1 - k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j hj ↦ ?_⟩,
      by omega⟩
    have := hge2 (m' - 1 - k) (by omega); have := hge2 j (by omega)
    have hlt := hk.2 (m' - 1 - j) (by omega) (by omega)
    rw [hget k hk.1, hget (m' - 1 - j) (by omega), show m' - 1 - (m' - 1 - j) = j by omega]
      at hlt; omega

/-- Case 1 ($h_m \ge 2$) descent bridge: $\mathrm{des}(P) = \mathrm{asc}(\mathbf{a}(P))$. -/
lemma des_eq_seqAsc_polyToSeqGeTwo {P : FibonacciPolyomino}
    (hlast : 2 ≤ P.colHeight (P.numCols - 1)) : P.des = seqAsc (polyToSeqGeTwo P) :=
  card_adj_rev P.numCols _ (length_polyToSeqGeTwo P) (fun _ ↦ getD_polyToSeqGeTwo)
    (fun _ ↦ two_le_colHeight_of_last hlast) (· < ·) (fun _ _ _ _ ↦ by omega)

/-- Minima bridge for $h_m \ge 2$: $\mathrm{lmin}(P) = \mathrm{rlmin}(\mathbf{a}(P))$. -/
lemma lmin_eq_seqRlmin_polyToSeqGeTwo {P : FibonacciPolyomino}
    (hlast : 2 ≤ P.colHeight (P.numCols - 1)) : P.lmin = seqRlmin (polyToSeqGeTwo P) :=
  card_lmin_rev P.numCols _ (length_polyToSeqGeTwo P) (fun _ ↦ getD_polyToSeqGeTwo)
    (fun _ ↦ two_le_colHeight_of_last hlast)

/-- Case 1 ($h_m \ge 2$) level bridge: $\mathrm{lev}(P) = \mathrm{lev}(\mathbf{a}(P))$. -/
lemma lev_eq_seqLev_polyToSeqGeTwo {P : FibonacciPolyomino}
    (hlast : 2 ≤ P.colHeight (P.numCols - 1)) : P.lev = seqLev (polyToSeqGeTwo P) := by
  simpa [FibonacciPolyomino.lev_def, seqLev_def, eq_comm] using
    card_adj_rev P.numCols _ (length_polyToSeqGeTwo P) (fun _ ↦ getD_polyToSeqGeTwo)
      (fun _ ↦ two_le_colHeight_of_last hlast) (· = ·) (fun _ _ _ _ ↦ by omega)

/-- Descent bridge for $h_m = 1$, $m \ge 2$:
$\mathrm{des}(P) = \mathrm{asc}(\mathbf{a}(P)) + 1$. -/
lemma des_eq_seqAsc_polyToSeqEqOne_add_one {P : FibonacciPolyomino} (hm : 2 ≤ P.numCols)
    (hlast : P.colHeight (P.numCols - 1) = 1) : P.des = seqAsc (polyToSeqEqOne P) + 1 := by
  rw [FibonacciPolyomino.des_def, seqAsc_def]
  have htop : P.colHeight (P.numCols - 2 + 1) < P.colHeight (P.numCols - 2) := by
    have := P.two_le_colHeight (k := P.numCols - 2) (by omega)
    rw [show P.numCols - 2 + 1 = P.numCols - 1 by omega, hlast]; omega
  rw [show P.numCols - 1 = (P.numCols - 2) + 1 by omega, Finset.range_add_one,
    Finset.filter_insert, ite_eq_left_iff.mpr fun h ↦ absurd htop h,
    Finset.card_insert_of_notMem (by simp)]
  congr 1; exact card_adj_rev (P.numCols - 1) _ (length_polyToSeqEqOne P)
    (fun _ ↦ getD_polyToSeqEqOne) (fun _ hi ↦ P.two_le_colHeight (by omega))
    (· < ·) (fun _ _ _ _ ↦ by omega)

/-- Minima bridge for $h_m = 1$, $m \ge 2$:
$\mathrm{lmin}(P) = \mathrm{rlmin}(\mathbf{a}(P)) + 1$. -/
lemma lmin_eq_seqRlmin_polyToSeqEqOne_add_one {P : FibonacciPolyomino} (hm : 2 ≤ P.numCols)
    (hlast : P.colHeight (P.numCols - 1) = 1) : P.lmin = seqRlmin (polyToSeqEqOne P) + 1 := by
  rw [FibonacciPolyomino.lmin_def]
  have htop : ∀ j < P.numCols - 1, P.colHeight (P.numCols - 1) < P.colHeight j := fun j hj ↦ by
    have := P.two_le_colHeight (k := j) (by omega); omega
  rw [show P.numCols = (P.numCols - 1) + 1 by omega, Finset.range_add_one, Finset.filter_insert,
    ite_eq_left_iff.mpr fun h ↦ absurd htop h, Finset.card_insert_of_notMem (by simp)]
  congr 1; exact card_lmin_rev (P.numCols - 1) _ (length_polyToSeqEqOne P)
    (fun _ ↦ getD_polyToSeqEqOne) fun _ hi ↦ P.two_le_colHeight (by omega)

/-- Level bridge for $h_m = 1$, $m \ge 2$: $\mathrm{lev}(P) = \mathrm{lev}(\mathbf{a}(P))$. -/
lemma lev_eq_seqLev_polyToSeqEqOne {P : FibonacciPolyomino} (hm : 2 ≤ P.numCols)
    (hlast : P.colHeight (P.numCols - 1) = 1) : P.lev = seqLev (polyToSeqEqOne P) := by
  rw [FibonacciPolyomino.lev_def, seqLev_def]
  have hne : P.colHeight (P.numCols - 2) ≠ P.colHeight (P.numCols - 2 + 1) := by
    have := P.two_le_colHeight (k := P.numCols - 2) (by omega)
    rw [show P.numCols - 2 + 1 = P.numCols - 1 by omega, hlast]; omega
  rw [show P.numCols - 1 = (P.numCols - 2) + 1 by omega, Finset.range_add_one,
    Finset.filter_insert, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    show P.numCols - 2 = P.numCols - 1 - 1 by omega]
  simpa [eq_comm] using card_adj_rev (P.numCols - 1) _ (length_polyToSeqEqOne P)
    (fun _ ↦ getD_polyToSeqEqOne) (fun _ hi ↦ P.two_le_colHeight (by omega))
    (· = ·) (fun _ _ _ _ ↦ by omega)

end StatisticBridges

section DescentsAndMinima

private lemma numCols_eq_of_mem_fibPolysOfPerim {m n : ℕ} {P : FibonacciPolyomino}
    (hP : P ∈ fibPolysOfPerim m n) : P.numCols = m :=
  P.xper_eq_numCols.symm.trans (mem_fibPolysOfPerim.mp hP).1

private lemma card_seqSetA_filter_eq_dyckProd {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (r d j : ℕ)
    (P : List ℕ → Prop) [DecidablePred P] (Q : DyckWord → List ℕ → Prop)
    [DecidablePred fun pL : { p : DyckWord // p.semilength = ℓ } × List ℕ ↦ Q pL.1.1 pL.2]
    (hPQ : ∀ a ∈ seqSetA ℓ r, P a ↔ Q (phiFun a).path (phiFun a).labels) :
    ((seqSetA ℓ r).filter fun a ↦ seqAsc a = d ∧ seqRlmin a = j ∧ P a).card =
      ((((Finset.univ : Finset { p : DyckWord // p.semilength = ℓ }).filter
          fun p ↦ dyckPeaks p.1 = d + 1 ∧ dyckReturns p.1 = j) ×ˢ
        weakCompositions ℓ r).filter fun pL ↦ Q pL.1.1 pL.2).card := by
  refine Finset.card_bij (fun a ha ↦ (⟨(phiFun a).path, (semilength_phiFun a).trans
    (mem_seqSetA.mp (Finset.mem_filter.mp ha).1).1⟩, (phiFun a).labels)) (fun a ha ↦ ?_)
    (fun _ _ _ _ heq ↦ by simpa [phiInv_phiFun] using congrArg phiInv (LabeledDyckPath.ext
      (congrArg (fun x : { p : DyckWord // p.semilength = ℓ } × List ℕ ↦ x.1.1) heq)
      (congrArg Prod.snd heq))) (fun ⟨⟨p, hp⟩, L⟩ hmem ↦ ?_)
  · rw [Finset.mem_filter] at ha ⊢; obtain ⟨haA, hasc, hrlmin, hPa⟩ := ha
    obtain ⟨hlen, hexc⟩ := mem_seqSetA.mp haA
    have hne : a ≠ [] := fun h ↦ by simp [h] at hlen; omega
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [dyckPeaks_phiFun, ite_eq_right_iff.mpr fun h ↦ absurd h hne, hasc],
      by rw [← seqRlmin_eq_dyckReturns_phiFun, hrlmin]⟩,
      mem_weakCompositions_iff.mpr ⟨(phiFun a).length_labels.trans ((semilength_phiFun a).trans
        hlen), by change (phiFun a).weight = r; rw [weight_phiFun, hexc]⟩⟩, (hPQ a haA).mp hPa⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      mem_weakCompositions_iff] at hmem; obtain ⟨⟨⟨hpk, hret⟩, hLlen, hLsum⟩, hQ⟩ := hmem
    let dp : LabeledDyckPath := ⟨p, L, hLlen.trans hp.symm⟩; have hphi := phiFun_phiInv dp
    have haA : phiInv dp ∈ seqSetA ℓ r := mem_seqSetA.mpr ⟨by
      have := semilength_phiFun (phiInv dp); rw [hphi] at this; exact this.symm.trans hp,
      by have := weight_phiFun (phiInv dp); rw [hphi] at this; exact this.symm.trans hLsum⟩
    have hne : phiInv dp ≠ [] := fun h ↦ by
      have := (mem_seqSetA.mp haA).1; simp [h] at this; omega
    have hpk' := dyckPeaks_phiFun (phiInv dp)
    rw [hphi, ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hpk'
    refine ⟨phiInv dp, Finset.mem_filter.mpr ⟨haA, by change dyckPeaks p = _ at hpk'; omega,
      by rw [seqRlmin_eq_dyckReturns_phiFun, hphi]; exact hret,
      (hPQ (phiInv dp) haA).mpr (by simpa [hphi, dp] using hQ)⟩,
      Prod.ext (Subtype.ext (by simp [hphi, dp])) (by simp [hphi, dp])⟩

/-- Joint sequence count: for $\ell \ge 1$ and $r, d, j \in \mathbb{N}$, the number of sequences
in $\mathcal{A}_{\ell, r}$ with $d$ ascents and $j$ strict right-to-left minima equals
$R(\ell, d + 1, j) \binom{r + \ell - 1}{\ell - 1}$. -/
theorem card_seqSetA_filter_asc_rlmin {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (r d j : ℕ) :
    ((seqSetA ℓ r).filter fun a ↦ seqAsc a = d ∧ seqRlmin a = j).card =
      dyckJointR ℓ (d + 1) j * (r + ℓ - 1).choose (ℓ - 1) := by
  simpa [card_dyckWord_filter_peaks_returns hℓ, card_weakCompositions hℓ r] using
    card_seqSetA_filter_eq_dyckProd hℓ r d j (fun _ ↦ True) (fun _ _ ↦ True) (by simp)

private lemma card_filter_equiv {α β : Type*} {A : Finset α} {B : Finset β}
    (e : { x // x ∈ A } ≃ { y // y ∈ B }) (P : α → Prop) [DecidablePred P]
    (Q : β → Prop) [DecidablePred Q] (hiff : ∀ x (hx : x ∈ A), P x ↔ Q (e ⟨x, hx⟩).1) :
    (A.filter P).card = (B.filter Q).card :=
  Finset.card_bij (fun x hx ↦ (e ⟨x, (Finset.mem_filter.mp hx).1⟩).1)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨(e ⟨x, (Finset.mem_filter.mp hx).1⟩).2,
      (hiff x (Finset.mem_filter.mp hx).1).mp (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ heq ↦ congrArg Subtype.val (e.injective (Subtype.ext heq)))
    (fun y hy ↦ let hy' := (Finset.mem_filter.mp hy).1; ⟨(e.symm ⟨y, hy'⟩).1,
      Finset.mem_filter.mpr ⟨(e.symm ⟨y, hy'⟩).2, by
        rw [hiff _ (e.symm ⟨y, hy'⟩).2, Subtype.coe_eta, e.apply_symm_apply]
        exact (Finset.mem_filter.mp hy).2⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy'⟩)⟩)

private lemma card_fibPolysOfPerim_filter_split_seq {m n : ℕ} (hm : 2 ≤ m) (d : ℕ)
    (P_poly : FibonacciPolyomino → Prop) [DecidablePred P_poly]
    (P_ge2 P_eq1 : List ℕ → Prop) [DecidablePred P_ge2] [DecidablePred P_eq1]
    (h_des : ∀ P ∈ fibPolysOfPerim m n, P_poly P → P.des = d)
    (h_ge2 : ∀ P, 2 ≤ P.colHeight (P.numCols - 1) → (P_poly P ↔ P_ge2 (polyToSeqGeTwo P)))
    (h_eq1 : ∀ P, d ≠ 0 → 2 ≤ P.numCols → P.colHeight (P.numCols - 1) = 1 →
      (P_poly P ↔ P_eq1 (polyToSeqEqOne P))) :
    ((fibPolysOfPerim m n).filter P_poly).card =
      (if m + 1 ≤ n then ((seqSetA m (n - m - 1)).filter P_ge2).card else 0) +
      (if m ≤ n ∧ d ≠ 0 then ((seqSetA (m - 1) (n - m)).filter P_eq1).card else 0) := by
  let S₁ := (fibPolysOfPerim m n).filter fun P ↦ 2 ≤ P.colHeight (m - 1) ∧ P_poly P
  let S₂ := (fibPolysOfPerim m n).filter fun P ↦ P.colHeight (m - 1) = 1 ∧ P_poly P
  have hunion : (fibPolysOfPerim m n).filter P_poly = S₁ ∪ S₂ := by
    ext P; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun ⟨hP, hQ⟩ ↦ ?_, by rintro (⟨hP, _, hQ⟩ | ⟨hP, _, hQ⟩) <;> exact ⟨hP, hQ⟩⟩
    have hx := numCols_eq_of_mem_fibPolysOfPerim hP
    have := P.one_le_colHeight (k := m - 1) (by omega)
    rcases (show 2 ≤ P.colHeight (m - 1) ∨ P.colHeight (m - 1) = 1 by omega) with h | h
    exacts [Or.inl ⟨hP, h, hQ⟩, Or.inr ⟨hP, h, hQ⟩]
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun P h1 h2 ↦ by
    rw [Finset.mem_filter] at h1 h2; omega)]; congr 1
  · by_cases hmn : m + 1 ≤ n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmn h]; dsimp [S₁]; rw [← Finset.filter_filter]
      exact card_filter_equiv (fibPolysLastGeTwoEquivSeqSetA (by omega) hmn) P_poly P_ge2
        fun P hP ↦ h_ge2 P (by rw [numCols_eq_of_mem_fibPolysOfPerim
          (Finset.mem_filter.mp hP).1]; exact (Finset.mem_filter.mp hP).2)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmn, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]; intro P hP h2
      have hx := numCols_eq_of_mem_fibPolysOfPerim hP
      have := seqExc_polyToSeqGeTwo_add (P := P) (by rw [hx]; exact h2.1)
      have := (mem_fibPolysOfPerim.mp hP).2; omega
  · by_cases hc : m ≤ n ∧ d ≠ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]; dsimp [S₂]; rw [← Finset.filter_filter]
      exact card_filter_equiv (fibPolysLastEqOneEquivSeqSetA hm hc.1) P_poly P_eq1 fun P hP ↦
        have hx := numCols_eq_of_mem_fibPolysOfPerim (Finset.mem_filter.mp hP).1
        h_eq1 P hc.2 (by omega) (by rw [hx]; exact (Finset.mem_filter.mp hP).2)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]; intro P hP h2
      have hx := numCols_eq_of_mem_fibPolysOfPerim hP
      by_cases hmn : m ≤ n
      · have := des_eq_seqAsc_polyToSeqEqOne_add_one (P := P) (by omega) (by rw [hx]; exact h2.1)
        have := h_des P hP h2.2; omega
      · rw [fibPolysOfPerim_eq_empty_of_lt (by omega)] at hP; simp at hP

/-- Joint descent and left-to-right minima distribution: for $m, n \ge 2$, $d \ge 0$, and
$j \ge 1$, the number of Fibonacci polyominoes in $\mathcal{F}_{m, n}$ with $d$ descents and $j$
left-to-right minima equals
$R(m, d + 1, j) \binom{n - 2}{m - 1} + R(m - 1, d, j - 1) \binom{n - 2}{m - 2}$. -/
theorem card_fibPolysOfPerim_filter_des_lmin {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (d : ℕ)
    {j : ℕ} (hj : 1 ≤ j) :
    ((fibPolysOfPerim m n).filter fun P ↦ P.des = d ∧ P.lmin = j).card =
      dyckJointR m (d + 1) j * (n - 2).choose (m - 1) +
        dyckJointR (m - 1) d (j - 1) * (n - 2).choose (m - 2) := by
  rw [card_fibPolysOfPerim_filter_split_seq hm d _ (fun a ↦ seqAsc a = d ∧ seqRlmin a = j)
    (fun a ↦ seqAsc a = d - 1 ∧ seqRlmin a = j - 1) (fun _ _ h ↦ h.1)
    (fun P hl ↦ by rw [des_eq_seqAsc_polyToSeqGeTwo hl, lmin_eq_seqRlmin_polyToSeqGeTwo hl])
    (fun P _ hm' hl ↦ by
      rw [des_eq_seqAsc_polyToSeqEqOne_add_one hm' hl,
        lmin_eq_seqRlmin_polyToSeqEqOne_add_one hm' hl]; omega)]
  congr 1
  · split_ifs with hmn
    · rw [card_seqSetA_filter_asc_rlmin (by omega : 1 ≤ m),
        show n - m - 1 + m - 1 = n - 2 by omega]
    · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
  · split_ifs with hc
    · rw [card_seqSetA_filter_asc_rlmin (by omega : 1 ≤ m - 1), show d - 1 + 1 = d by omega,
        show n - m + (m - 1) - 1 = n - 2 by omega, show m - 1 - 1 = m - 2 by omega]
    · by_cases hmn : m ≤ n
      · rw [show d = 0 by omega, if hj1 : j - 1 = 0 then by rw [hj1, dyckJointR_eq_zero_of_zero]
          else dyckJointR_eq_zero_of_lt_left (Nat.pos_of_ne_zero hj1), zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]

private lemma lmin_le_numCols (P : FibonacciPolyomino) : P.lmin ≤ P.numCols :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range P.numCols)

private lemma des_lt_numCols (P : FibonacciPolyomino) : P.des < P.numCols := by
  have := (Finset.card_filter_le (Finset.range (P.numCols - 1))
    fun i ↦ P.colHeight (i + 1) < P.colHeight i).trans_eq (Finset.card_range _)
  have := P.one_le_numCols; rw [FibonacciPolyomino.des_def] at *; omega

private lemma sum_Icc_two_sub_one (n : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 2 n, f (j - 1) = ∑ k ∈ Finset.Icc 1 (n - 1), f k :=
  Finset.sum_bij (fun j _ ↦ j - 1)
    (fun _ h ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at h; omega))
    (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega), by omega⟩)
    fun _ _ ↦ rfl

private lemma sum_Icc_sub_one {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℕ) (hf : f 0 = 0) :
    ∑ j ∈ Finset.Icc 1 m, f (j - 1) = ∑ k ∈ Finset.Icc 1 (m - 1), f k := by
  rw [show Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) by ext; simp [Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), Nat.sub_self, hf, zero_add, sum_Icc_two_sub_one]

section
open PaperLib

/-- Narayana descent distribution: for $m, n \ge 2$ and $d \ge 0$, the number of Fibonacci
polyominoes in $\mathcal{F}_{m, n}$ with $d$ descents equals
$N(m, d + 1) \binom{n - 2}{m - 1} + N(m - 1, d) \binom{n - 2}{m - 2}$. -/
theorem card_fibPolysOfPerim_filter_des {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (d : ℕ) :
    ((fibPolysOfPerim m n).filter fun P ↦ P.des = d).card =
      Nat.narayanaNumber m (d + 1) * (n - 2).choose (m - 1) +
        Nat.narayanaNumber (m - 1) d * (n - 2).choose (m - 2) := by
  let S := (fibPolysOfPerim m n).filter fun P ↦ P.des = d; change S.card = _
  have hterm : ∀ j ∈ Finset.Icc 1 m, (S.filter fun P ↦ P.lmin = j).card =
      dyckJointR m (d + 1) j * (n - 2).choose (m - 1) +
        dyckJointR (m - 1) d (j - 1) * (n - 2).choose (m - 2) := fun j hj ↦ by
    rw [← card_fibPolysOfPerim_filter_des_lmin hm hn d (Finset.mem_Icc.mp hj).1]
    congr 1; ext P; simp [S, and_assoc]
  rw [Finset.card_eq_sum_card_fiberwise fun P hP ↦ Finset.mem_Icc.mpr ⟨P.lmin_pos,
      (lmin_le_numCols P).trans_eq
        (numCols_eq_of_mem_fibPolysOfPerim (Finset.mem_filter.mp hP).1)⟩,
    Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    sum_dyckJointR_right_eq_narayana (by omega : 1 ≤ m) (d + 1),
    sum_Icc_sub_one (by omega) _ dyckJointR_eq_zero_of_zero,
    sum_dyckJointR_right_eq_narayana (by omega : 1 ≤ m - 1) d]

end

/-- Single-column descent vanishing: every polyomino in $\mathcal{F}_{1, n}$ has `0` descents. -/
theorem des_eq_zero_of_mem_fibPolysOfPerim_one {n : ℕ} {P : FibonacciPolyomino}
    (hP : P ∈ fibPolysOfPerim 1 n) : P.des = 0 := by
  simp [FibonacciPolyomino.des_def, numCols_eq_of_mem_fibPolysOfPerim hP]

/-- Single-column descent count: for $1 \le n$, the number of polyominoes in $\mathcal{F}_{1, n}$
with `d` descents is `1` if `d = 0` and `0` otherwise. -/
theorem card_fibPolysOfPerim_one_filter_des {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    ((fibPolysOfPerim 1 n).filter fun P ↦ P.des = d).card = if d = 0 then 1 else 0 := by
  rw [fibPolysOfPerim_one_left hn, Finset.filter_singleton,
    des_eq_zero_of_mem_fibPolysOfPerim_one (by rw [fibPolysOfPerim_one_left hn]; simp)]
  by_cases hd : d = 0 <;> simp [hd, eq_comm]

/-- Left-to-right minima distribution: for $m, n \ge 2$ and $j \ge 1$, the number of Fibonacci
polyominoes in $\mathcal{F}_{m, n}$ with $j$ left-to-right minima equals
$B(m, j) \binom{n - 2}{m - 1} + B(m - 1, j - 1) \binom{n - 2}{m - 2}$. -/
theorem card_fibPolysOfPerim_filter_lmin {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {j : ℕ} (hj : 1 ≤ j) :
    ((fibPolysOfPerim m n).filter fun P ↦ P.lmin = j).card =
      dyckReturnB m j * (n - 2).choose (m - 1) +
        dyckReturnB (m - 1) (j - 1) * (n - 2).choose (m - 2) := by
  let S := (fibPolysOfPerim m n).filter fun P ↦ P.lmin = j; change S.card = _
  have hterm : ∀ d ∈ Finset.range m, (S.filter fun P ↦ P.des = d).card =
      dyckJointR m (d + 1) j * (n - 2).choose (m - 1) +
        dyckJointR (m - 1) d (j - 1) * (n - 2).choose (m - 2) := fun d _ ↦ by
    rw [← card_fibPolysOfPerim_filter_des_lmin hm hn d hj]; congr 1; ext P; simp [S]; tauto
  rw [Finset.card_eq_sum_card_fiberwise fun P hP ↦ Finset.mem_range.mpr
      ((des_lt_numCols P).trans_eq
        (numCols_eq_of_mem_fibPolysOfPerim (Finset.mem_filter.mp hP).1)),
    Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hsum1 : ∑ d ∈ Finset.range m, dyckJointR m (d + 1) j =
      ∑ k ∈ Finset.Icc 1 m, dyckJointR m k j := Finset.sum_bij (fun d _ ↦ d + 1)
    (fun _ hd ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hd; omega))
    (fun _ _ _ _ h ↦ by omega) (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by
      rw [Finset.mem_Icc] at hk; omega), by rw [Finset.mem_Icc] at hk; omega⟩) fun _ _ ↦ rfl
  have hsum2 : ∑ d ∈ Finset.range m, dyckJointR (m - 1) d (j - 1) =
      ∑ k ∈ Finset.Icc 1 (m - 1), dyckJointR (m - 1) k (j - 1) := by
    rw [show Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) by
        ext x; simp only [Finset.mem_insert, Finset.mem_range, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), if hj1 : j - 1 = 0 then by rw [hj1, dyckJointR_eq_zero_of_zero]
        else dyckJointR_eq_zero_of_lt_left (Nat.pos_of_ne_zero hj1), zero_add]
  rw [hsum1, hsum2, sum_dyckJointR_left_eq_dyckReturnB (by omega : 1 ≤ m) j,
    sum_dyckJointR_left_eq_dyckReturnB (by omega : 1 ≤ m - 1) (j - 1)]

/-- Single-column minima property: every polyomino in $\mathcal{F}_{1, n}$ has `1`
left-to-right minimum. -/
theorem lmin_eq_one_of_mem_fibPolysOfPerim_one {n : ℕ} {P : FibonacciPolyomino}
    (hP : P ∈ fibPolysOfPerim 1 n) : P.lmin = 1 := by
  rw [FibonacciPolyomino.lmin_def, numCols_eq_of_mem_fibPolysOfPerim hP, Finset.range_one,
    Finset.filter_singleton]; simp

/-- Single-column minima count: for $1 \le n$, the number of polyominoes in $\mathcal{F}_{1, n}$
with `j` left-to-right minima is `1` if `j = 1` and `0` otherwise. -/
theorem card_fibPolysOfPerim_one_filter_lmin {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    ((fibPolysOfPerim 1 n).filter fun P ↦ P.lmin = j).card = if j = 1 then 1 else 0 := by
  rw [fibPolysOfPerim_one_left hn, Finset.filter_singleton,
    lmin_eq_one_of_mem_fibPolysOfPerim_one (by rw [fibPolysOfPerim_one_left hn]; simp)]
  by_cases hj : j = 1 <;> simp [hj, eq_comm]

end DescentsAndMinima

section ThreeStatistics

/-- Refined sequence count $S_{\ell, r}(d, j, t)$: number of sequences
$\mathbf{a} \in \mathcal{A}_{\ell, r}$ with $\mathrm{asc}(\mathbf{a}) = d$,
$\mathrm{rlmin}(\mathbf{a}) = j$, and $\mathrm{lev}(\mathbf{a}) = t$, extended by `0` outside
`1 ≤ ℓ`, `0 ≤ r`, `0 ≤ d`, `0 ≤ j`, `0 ≤ t`. -/
def seqThreeStats (ℓ r d j t : ℤ) : ℕ :=
  if 1 ≤ ℓ ∧ 0 ≤ r ∧ 0 ≤ d ∧ 0 ≤ j ∧ 0 ≤ t then
    ((seqSetA ℓ.toNat r.toNat).filter fun a ↦
      (seqAsc a : ℤ) = d ∧ (seqRlmin a : ℤ) = j ∧ (seqLev a : ℤ) = t).card
  else 0

/-- Definitional unfolding of `seqThreeStats`. -/
lemma seqThreeStats_def (ℓ r d j t : ℤ) : seqThreeStats ℓ r d j t =
    if 1 ≤ ℓ ∧ 0 ≤ r ∧ 0 ≤ d ∧ 0 ≤ j ∧ 0 ≤ t then
      ((seqSetA ℓ.toNat r.toNat).filter fun a ↦
        (seqAsc a : ℤ) = d ∧ (seqRlmin a : ℤ) = j ∧ (seqLev a : ℤ) = t).card
    else 0 := rfl

/-- On natural-number inputs with `1 ≤ ℓ`, `seqThreeStats` counts filtered elements of
`seqSetA ℓ r`. -/
lemma seqThreeStats_natCast {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (r d j t : ℕ) :
    seqThreeStats (ℓ : ℤ) (r : ℤ) (d : ℤ) (j : ℤ) (t : ℤ) =
      ((seqSetA ℓ r).filter fun a ↦ seqAsc a = d ∧ seqRlmin a = j ∧ seqLev a = t).card := by
  rw [seqThreeStats_def, ite_eq_left_iff.mpr (by omega)]; congr 2; ext a; simp

/-- `seqThreeStats` vanishes when `ℓ < 1`. -/
lemma seqThreeStats_eq_zero_of_lt_one_left {ℓ : ℤ} (hℓ : ℓ < 1) (r d j t : ℤ) :
    seqThreeStats ℓ r d j t = 0 := by rw [seqThreeStats_def, ite_eq_right_iff.mpr (by omega)]

/-- `seqThreeStats` vanishes when `r < 0`. -/
lemma seqThreeStats_eq_zero_of_neg_r (ℓ : ℤ) {r : ℤ} (hr : r < 0) (d j t : ℤ) :
    seqThreeStats ℓ r d j t = 0 := by rw [seqThreeStats_def, ite_eq_right_iff.mpr (by omega)]

/-- `seqThreeStats` vanishes when `d < 0`. -/
lemma seqThreeStats_eq_zero_of_neg_d (ℓ r : ℤ) {d : ℤ} (hd : d < 0) (j t : ℤ) :
    seqThreeStats ℓ r d j t = 0 := by rw [seqThreeStats_def, ite_eq_right_iff.mpr (by omega)]

/-- `seqThreeStats` vanishes when `j < 0`. -/
lemma seqThreeStats_eq_zero_of_neg_j (ℓ r d : ℤ) {j : ℤ} (hj : j < 0) (t : ℤ) :
    seqThreeStats ℓ r d j t = 0 := by rw [seqThreeStats_def, ite_eq_right_iff.mpr (by omega)]

/-- `seqThreeStats` vanishes when `t < 0`. -/
lemma seqThreeStats_eq_zero_of_neg_t (ℓ r d j : ℤ) {t : ℤ} (ht : t < 0) :
    seqThreeStats ℓ r d j t = 0 := by rw [seqThreeStats_def, ite_eq_right_iff.mpr (by omega)]

private lemma sum_ofFn_fin : ∀ (m : ℕ) (f : Fin m → ℕ), (List.ofFn f).sum = ∑ i : Fin m, f i
  | 0, _ => by simp
  | m + 1, f => by rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, sum_ofFn_fin m]

private lemma list_ofFn_getD {m : ℕ} (f : Fin m → ℕ) (y : Fin m) (d : ℕ) :
    (List.ofFn f).getD y.1 d = f y := by
  rw [list_getD_eq_getElem_any d _ y.1 (by simp), List.getElem_ofFn, Fin.eta]

private lemma sum_eq_sum_fin_getD (L : List ℕ) {ℓ : ℕ} (hL : L.length = ℓ) :
    L.sum = ∑ i : Fin ℓ, L.getD i.1 1 := by
  have hof : L = List.ofFn fun i : Fin ℓ ↦ L.getD i.1 1 :=
    List.ext_getElem (by simp [hL]) fun k hk _ ↦ by
      rw [List.getElem_ofFn, list_getD_eq_getElem_any 1 L k (by omega)]
  conv_lhs => rw [hof]; exact sum_ofFn_fin ℓ _

private lemma card_fin_filter_mem {ℓ : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.range ℓ) :
    (Finset.univ.filter fun x : Fin ℓ ↦ x.1 ∈ T).card = T.card :=
  (Finset.card_bij (fun i hi ↦ ⟨i, Finset.mem_range.mp (hT hi)⟩)
    (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2, rfl⟩)).symm

private lemma sum_fin_split_not {ℓ : ℕ} (S : Finset ℕ) (g : Fin ℓ → ℕ) :
    (∑ i : Fin ℓ, g i) = (∑ i ∈ Finset.univ.filter (fun x : Fin ℓ ↦ x.1 ∈ S), g i) +
      (∑ x : { x : Fin ℓ // x.1 ∉ S }, g x.1) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin ℓ ↦ x.1 ∈ S)]; congr 1
  exact (Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩,
      Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).symm

private lemma card_weakCompositions_filter_card_zero {ℓ r e t : ℕ} (hℓ : 1 ≤ ℓ)
    (I : Finset ℕ) (hI_sub : I ⊆ Finset.range ℓ) (hI_card : I.card = e)
    (hte : t ≤ e) (he : e ≤ ℓ - 1) :
    ((weakCompositions ℓ r).filter fun L ↦ (I.filter fun i ↦ L.getD i 1 = 0).card = t).card =
      e.choose t * (r + ℓ - e - 1).choose (ℓ - t - 1) := by
  classical
  let W := (weakCompositions ℓ r).filter fun L ↦ (I.filter fun i ↦ L.getD i 1 = 0).card = t
  change W.card = _
  rw [Finset.card_eq_sum_card_fiberwise fun L hL ↦
      Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, (Finset.mem_filter.mp hL).2⟩]
  have hfiber : ∀ S ∈ I.powersetCard t,
      (W.filter fun L ↦ (I.filter fun i ↦ L.getD i 1 = 0) = S).card =
        (r + ℓ - e - 1).choose (ℓ - t - 1) := by
    intro S hS; obtain ⟨hSI, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hIS_card : (I \ S).card = e - t := by
      have := Finset.card_sdiff_add_card_inter I S
      rw [Finset.inter_eq_right.mpr hSI] at this; omega
    have hfilt (L : List ℕ) : (I.filter fun i ↦ L.getD i 1 = 0) = S ↔
        (∀ i ∈ S, L.getD i 1 = 0) ∧ (∀ i ∈ I \ S, 1 ≤ L.getD i 1) :=
      ⟨fun h ↦ by subst h; exact ⟨fun _ hi ↦ (Finset.mem_filter.mp hi).2, fun i hi ↦ by
        rw [Finset.mem_sdiff, Finset.mem_filter] at hi
        by_contra h0; exact hi.2 ⟨hi.1, by omega⟩⟩,
       fun ⟨hS0, hIS⟩ ↦ by ext i; simp only [Finset.mem_filter]; exact ⟨fun ⟨hi, h0⟩ ↦ by_contra
        fun hiS ↦ by have := hIS i (Finset.mem_sdiff.mpr ⟨hi, hiS⟩); omega,
        fun hiS ↦ ⟨hSI hiS, hS0 i hiS⟩⟩⟩
    have hcard_sub : Fintype.card { x : Fin ℓ // x.1 ∉ S } = ℓ - t := by
      have h := Finset.card_filter_add_card_filter_not (fun x : Fin ℓ ↦ x.1 ∈ S)
        (s := (Finset.univ : Finset (Fin ℓ)))
      rw [Finset.card_univ, Fintype.card_fin,
        (card_fin_filter_mem (hSI.trans hI_sub)).trans hScard] at h
      rw [Fintype.card_subtype]; omega
    have hIS_fin :
        (Finset.univ.filter fun x : { x : Fin ℓ // x.1 ∉ S } ↦ x.1.1 ∈ I).card = e - t := by
      rw [← hIS_card]; refine Finset.card_bij (fun x _ ↦ x.1.1)
        (fun x hx ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext h)) fun i hi ↦
          let hi' := Finset.mem_sdiff.mp hi
          ⟨⟨⟨i, Finset.mem_range.mp (hI_sub hi'.1)⟩, hi'.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.1⟩, rfl⟩
    have hsum_ind : (∑ x : { x : Fin ℓ // x.1 ∉ S }, if x.1.1 ∈ I then 1 else 0) = e - t := by
      rw [Finset.sum_boole]; exact_mod_cast hIS_fin
    by_cases hrt : r < e - t
    · rw [Finset.filter_eq_empty_iff.mpr fun L hL hLeq ↦ ?_, Finset.card_empty,
          Nat.choose_eq_zero_of_lt (by omega)]
      obtain ⟨hLlen, hLsum⟩ := mem_weakCompositions_iff.mp (Finset.mem_filter.mp hL).1
      have hle : e - t ≤ ∑ x : { x : Fin ℓ // x.1 ∉ S }, L.getD x.1.1 1 :=
        hsum_ind ▸ Finset.sum_le_sum fun x _ ↦ if hxI : x.1.1 ∈ I then
          by simpa [hxI] using ((hfilt L).mp hLeq).2 x.1.1 (Finset.mem_sdiff.mpr ⟨hxI, x.2⟩)
        else by simp [hxI]
      have htot := (sum_eq_sum_fin_getD L hLlen).symm.trans hLsum
      rw [sum_fin_split_not S] at htot; omega
    · have hrt' : e - t ≤ r := Nat.le_of_not_lt hrt
      let ℓ' := ℓ - t; let r' := r - (e - t); have hℓ' : 1 ≤ ℓ' := by dsimp [ℓ']; omega
      let eU : { x : Fin ℓ // x.1 ∉ S } ≃ Fin ℓ' := Fintype.equivFinOfCardEq hcard_sub
      have hbij : (W.filter fun L ↦ (I.filter fun i ↦ L.getD i 1 = 0) = S).card =
          (weakCompositions ℓ' r').card := by
        refine Finset.card_bij (fun L _ ↦ List.ofFn fun y : Fin ℓ' ↦
            L.getD (eU.symm y).1.1 1 - if (eU.symm y).1.1 ∈ I then 1 else 0)
          (fun L hL ↦ ?_) (fun L₁ hL₁ L₂ hL₂ heq ↦ ?_) (fun L' hL' ↦ ?_)
        · rw [Finset.mem_filter, Finset.mem_filter, mem_weakCompositions_iff] at hL
          obtain ⟨⟨⟨hLlen, hLsum⟩, _⟩, hLeq⟩ := hL; obtain ⟨hS0, hIS1⟩ := (hfilt L).mp hLeq
          refine mem_weakCompositions_iff.mpr ⟨by simp, ?_⟩
          rw [sum_ofFn_fin, Fintype.sum_equiv eU.symm _
            (fun x ↦ L.getD x.1.1 1 - if x.1.1 ∈ I then 1 else 0) fun _ ↦ rfl]
          have hadd : (∑ x : { x : Fin ℓ // x.1 ∉ S },
              (L.getD x.1.1 1 - if x.1.1 ∈ I then 1 else 0)) + (e - t) =
              ∑ x : { x : Fin ℓ // x.1 ∉ S }, L.getD x.1.1 1 := by
            rw [← hsum_ind, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by
              split_ifs with hxI <;>
                [have := hIS1 x.1.1 (Finset.mem_sdiff.mpr ⟨hxI, x.2⟩); skip] <;> omega
          have htot := (sum_eq_sum_fin_getD L hLlen).symm.trans hLsum
          rw [sum_fin_split_not S, Finset.sum_eq_zero (fun i hi ↦
            hS0 i.1 (Finset.mem_filter.mp hi).2), zero_add] at htot; dsimp [r']; omega
        · rw [Finset.mem_filter, Finset.mem_filter, mem_weakCompositions_iff] at hL₁ hL₂
          obtain ⟨⟨⟨hL₁len, _⟩, _⟩, hL₁eq⟩ := hL₁; obtain ⟨⟨⟨hL₂len, _⟩, _⟩, hL₂eq⟩ := hL₂
          refine List.ext_getElem (by omega) fun k hk₁ hk₂ ↦ ?_
          rw [← list_getD_eq_getElem_any 1 L₁ k hk₁, ← list_getD_eq_getElem_any 1 L₂ k hk₂]
          by_cases hkS : k ∈ S
          · exact (((hfilt L₁).mp hL₁eq).1 k hkS).trans (((hfilt L₂).mp hL₂eq).1 k hkS).symm
          · have hy := congrArg (fun l : List ℕ ↦ l.getD (eU ⟨⟨k, by omega⟩, hkS⟩).1 1) heq
            rw [list_ofFn_getD, list_ofFn_getD, Equiv.symm_apply_apply] at hy; dsimp only at hy
            split_ifs at hy with hkI
            · have := ((hfilt L₁).mp hL₁eq).2 k (Finset.mem_sdiff.mpr ⟨hkI, hkS⟩)
              have := ((hfilt L₂).mp hL₂eq).2 k (Finset.mem_sdiff.mpr ⟨hkI, hkS⟩); omega
            · exact hy
        · rw [mem_weakCompositions_iff] at hL'; obtain ⟨hL'len, hL'sum⟩ := hL'
          let f : Fin ℓ → ℕ := fun i ↦
            if hi : i.1 ∈ S then 0 else L'.getD (eU ⟨i, hi⟩).1 1 + if i.1 ∈ I then 1 else 0
          let L := List.ofFn f; have hLlen : L.length = ℓ := by simp [L]
          have hLget : ∀ i : Fin ℓ, L.getD i.1 1 = f i := fun i ↦ list_ofFn_getD f i 1
          have hLeq : (I.filter fun i ↦ L.getD i 1 = 0) = S := (hfilt L).mpr
            ⟨fun i hi ↦ by rw [hLget ⟨i, Finset.mem_range.mp (hI_sub (hSI hi))⟩]; simp [f, hi],
             fun i hi ↦ by
               obtain ⟨hiI, hiS⟩ := Finset.mem_sdiff.mp hi
               rw [hLget ⟨i, Finset.mem_range.mp (hI_sub hiI)⟩]; simp [f, hiS, hiI]⟩
          have hLsum : L.sum = r := by
            rw [sum_eq_sum_fin_getD L hLlen, sum_fin_split_not S, Finset.sum_eq_zero (fun i hi ↦
                ((hfilt L).mp hLeq).1 i.1 (Finset.mem_filter.mp hi).2), zero_add,
              Finset.sum_congr rfl (fun x _ ↦ (by rw [hLget x.1]; simp [f, x.2] :
                L.getD x.1.1 1 = L'.getD (eU x).1 1 + if x.1.1 ∈ I then 1 else 0)),
              Finset.sum_add_distrib, hsum_ind, Fintype.sum_equiv eU _ (fun y ↦ L'.getD y.1 1)
                (fun _ ↦ rfl), ← sum_eq_sum_fin_getD L' hL'len, hL'sum]; dsimp [r']; omega
          refine ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_weakCompositions_iff.mpr
            ⟨hLlen, hLsum⟩, by rw [hLeq, hScard]⟩, hLeq⟩, List.ext_getElem (by simp [L, hL'len])
            fun k hk₁ hk₂ ↦ by rw [← list_getD_eq_getElem_any 1 L' k hk₂, List.getElem_ofFn,
              hLget (eU.symm ⟨k, by simpa [L] using hk₁⟩)]; simp [f, (eU.symm _).2]⟩
      rw [hbij, card_weakCompositions hℓ' r']; congr 1; omega
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard, hI_card,
    smul_eq_mul]

/-- Joint sequence-statistic formula: for $\ell \ge 1$ and $r, d, j, t \in \mathbb{N}$,
$S_{\ell, r}(d, j, t) = \sum_{e = t}^{\ell - 1} R(\ell, d + 1, j, e) \binom{e}{t}
\binom{r + \ell - e - 1}{\ell - t - 1}$. -/
theorem seqThreeStats_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (r d j t : ℕ) :
    seqThreeStats ℓ r d j t =
      ∑ e ∈ Finset.Icc t (ℓ - 1),
        dyckRefinedR ℓ (d + 1) j e * e.choose t * (r + ℓ - e - 1).choose (ℓ - t - 1) := by
  classical
  rw [seqThreeStats_natCast hℓ, card_seqSetA_filter_eq_dyckProd hℓ r d j (fun a ↦ seqLev a = t)
    (fun p L ↦ ((dyckPotIdxSet p).filter fun i ↦ L.getD i 1 = 0).card = t)
    fun a _ ↦ by rw [seqLev_eq_lv_phiFun, lv_eq_card_filter_dyckPotIdxSet]]
  let Pdyck := (Finset.univ : Finset { p : DyckWord // p.semilength = ℓ }).filter
    fun p ↦ dyckPeaks p.1 = d + 1 ∧ dyckReturns p.1 = j
  rw [Finset.card_filter, Finset.sum_product]; simp_rw [← Finset.card_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p ↦ dyckPot p.1) (t := Finset.range ℓ)
      fun p _ ↦ Finset.mem_range.mpr ((dyckPot_lt_semilength fun h ↦ by
        have := p.2; simp [h] at this; omega).trans_eq p.2),
    ← Finset.sum_subset (s₁ := Finset.Icc t (ℓ - 1))
      (fun _ he ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at he; omega))
      fun e he hne ↦ Finset.sum_eq_zero fun p hp ↦ by
        rw [Finset.mem_range] at he; rw [Finset.mem_Icc] at hne
        rw [Finset.filter_eq_empty_iff.mpr fun L _ hL ↦ by
          have hle := (Finset.card_filter_le (dyckPotIdxSet p.1)
            fun i ↦ L.getD i 1 = 0).trans_eq (card_dyckPotIdxSet p.1)
          rw [(Finset.mem_filter.mp hp).2] at hle; omega, Finset.card_empty]]
  refine Finset.sum_congr rfl fun e he ↦ ?_; obtain ⟨hte, heℓ⟩ := Finset.mem_Icc.mp he
  rw [Finset.sum_congr rfl fun p hp ↦
      card_weakCompositions_filter_card_zero hℓ (dyckPotIdxSet p.1)
        (fun i hi ↦ Finset.mem_range.mpr ((mem_dyckPotIdxSet_bounds hi).2.trans_eq p.2))
        ((card_dyckPotIdxSet p.1).trans (Finset.mem_filter.mp hp).2) hte heℓ,
    Finset.sum_const, (by
      rw [← card_dyckWord_filter_peaks_returns_pot hℓ (d + 1) j e]; congr 1; ext p
      simp [Pdyck, and_assoc] :
      (Pdyck.filter fun p ↦ dyckPot p.1 = e).card = dyckRefinedR ℓ (d + 1) j e),
    smul_eq_mul, mul_assoc]

end ThreeStatistics

section Theorem45AndDiagonal

/-- For $m \ge 2$, $n, d, t \ge 0$, and $j \ge 1$, the number of Fibonacci polyominoes in
$\mathcal{F}_{m, n}$ with $d$ descents, $j$ left-to-right minima, and $t$ levels equals
$S_{m, n - m - 1}(d, j, t) + S_{m - 1, n - m}(d - 1, j - 1, t)$. -/
theorem card_fibPolysOfPerim_filter_des_lmin_lev {m n : ℕ} (hm : 2 ≤ m) (d : ℕ)
    {j : ℕ} (hj : 1 ≤ j) (t : ℕ) :
    ((fibPolysOfPerim m n).filter fun P ↦ P.des = d ∧ P.lmin = j ∧ P.lev = t).card =
      seqThreeStats m ((n : ℤ) - (m : ℤ) - 1) d j t +
        seqThreeStats ((m - 1 : ℕ) : ℤ) ((n : ℤ) - (m : ℤ)) ((d : ℤ) - 1) ((j : ℤ) - 1) t := by
  rw [card_fibPolysOfPerim_filter_split_seq hm d _
    (fun a ↦ seqAsc a = d ∧ seqRlmin a = j ∧ seqLev a = t)
    (fun a ↦ seqAsc a = d - 1 ∧ seqRlmin a = j - 1 ∧ seqLev a = t) (fun _ _ h ↦ h.1)
    (fun P hl ↦ by rw [des_eq_seqAsc_polyToSeqGeTwo hl, lmin_eq_seqRlmin_polyToSeqGeTwo hl,
      lev_eq_seqLev_polyToSeqGeTwo hl])
    (fun P _ hm' hl ↦ by
      rw [des_eq_seqAsc_polyToSeqEqOne_add_one hm' hl,
        lmin_eq_seqRlmin_polyToSeqEqOne_add_one hm' hl, lev_eq_seqLev_polyToSeqEqOne hm' hl]
      omega)]
  congr 1
  · split_ifs with hmn
    · rw [show (n : ℤ) - m - 1 = ((n - m - 1 : ℕ) : ℤ) by omega,
        seqThreeStats_natCast (by omega : 1 ≤ m)]
    · rw [seqThreeStats_eq_zero_of_neg_r _ (by omega)]
  · split_ifs with hc
    · rw [show (n : ℤ) - m = ((n - m : ℕ) : ℤ) by omega, show (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ)
        by omega, show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega, seqThreeStats_natCast (by omega)]
    · rw [seqThreeStats_def, ite_eq_right_iff.mpr (by omega)]

/-- Specialization of `seqThreeStats_eq` at `r = 0`:
$S_{\ell, 0}(d, j, t) = R(\ell, d + 1, j, t)$ for $\ell \ge 1$. -/
theorem seqThreeStats_r_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (d j t : ℕ) :
    seqThreeStats ℓ 0 d j t = dyckRefinedR ℓ (d + 1) j t := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, seqThreeStats_eq hℓ 0 d j t]
  by_cases ht : t ≤ ℓ - 1
  · rw [Finset.sum_eq_single t (fun e he _ ↦ by
        rw [Finset.mem_Icc] at he
        rw [Nat.choose_eq_zero_of_lt (n := 0 + ℓ - e - 1) (k := ℓ - t - 1) (by omega), mul_zero])
      (fun hmem ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, ht⟩) hmem), Nat.choose_self, mul_one,
      show 0 + ℓ - t - 1 = ℓ - t - 1 by omega, Nat.choose_self, mul_one]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, dyckRefinedR_eq_zero_of_le_e (by omega)]

/-- Diagonal joint descent–minimum–level distribution: for $n \ge 2$, $d \ge 1$, $j \ge 2$, and
$t \ge 0$, the number of diagonal Fibonacci polyominoes in $\mathcal{F}_{n, n}$ with $d$ descents,
$j$ left-to-right minima, and $t$ levels equals $R(n - 1, d, j - 1, t)$. -/
theorem card_fibPolysOfPerim_diag_filter_des_lmin_lev {n : ℕ} (hn : 2 ≤ n)
    {d : ℕ} (hd : 1 ≤ d) {j : ℕ} (hj : 2 ≤ j) (t : ℕ) :
    ((fibPolysOfPerim n n).filter fun P ↦ P.des = d ∧ P.lmin = j ∧ P.lev = t).card =
      dyckRefinedR (n - 1) d (j - 1) t := by
  rw [card_fibPolysOfPerim_filter_des_lmin_lev hn d (by omega : 1 ≤ j) t,
    seqThreeStats_eq_zero_of_neg_r _ (by omega), zero_add, sub_self (n : ℤ),
    show (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) by omega, show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by
      omega, seqThreeStats_r_zero (by omega : 1 ≤ n - 1), show d - 1 + 1 = d by omega]

/-- Exact integer numerator identity for the diagonal joint descent–minimum–level count:
$(n - 1) \cdot |\{P \in \mathcal{F}_{n, n} : \mathrm{des}(P) = d, \mathrm{lmin}(P) = j,
\mathrm{lev}(P) = t\}| = (j - 1) \binom{n - 1}{d} \binom{n - 1 - d}{t}
\binom{d - j}{n - d - t - 2}$. -/
theorem mul_card_fibPolysOfPerim_diag_filter_des_lmin_lev {n : ℕ} (hn : 2 ≤ n)
    {d : ℕ} (hd : 1 ≤ d) {j : ℕ} (hj : 2 ≤ j) (t : ℕ) :
    ((n : ℤ) - 1) *
        (((fibPolysOfPerim n n).filter fun P ↦ P.des = d ∧ P.lmin = j ∧ P.lev = t).card : ℤ) =
      ((j : ℤ) - 1) * ((n - 1).choose d : ℤ) * ((n - 1 - d).choose t : ℤ) *
        intBinom ((d : ℤ) - (j : ℤ)) ((n : ℤ) - (d : ℤ) - (t : ℤ) - 2) := by
  rw [card_fibPolysOfPerim_diag_filter_des_lmin_lev hn hd hj t,
    show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega]
  by_cases hrange : j - 1 ≤ d ∧ d ≤ n - 1
  · rw [mul_dyckRefinedR (by omega : 1 ≤ j - 1) hrange.1 hrange.2,
      show ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 by omega, show (d : ℤ) - ((j : ℤ) - 1) - 1 =
        (d : ℤ) - (j : ℤ) by omega,
      show ((n - 1 : ℕ) : ℤ) - (d : ℤ) - (t : ℤ) - 1 = (n : ℤ) - (d : ℤ) - (t : ℤ) - 2 by omega]
  · rcases not_and_or.mp hrange with hdj | hdn
    · rw [dyckRefinedR_eq_zero_of_k_lt_j (by omega), show intBinom ((d : ℤ) - (j : ℤ))
        ((n : ℤ) - (d : ℤ) - (t : ℤ) - 2) = 0 by rw [intBinom_def]; split_ifs <;> omega]; simp
    · rw [dyckRefinedR_eq_zero_of_ℓ_lt_k (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- Closed-form integer division formula for the diagonal joint descent–minimum–level count:
$|\{P \in \mathcal{F}_{n, n} : \mathrm{des}(P) = d, \mathrm{lmin}(P) = j, \mathrm{lev}(P) = t\}|
= \frac{j - 1}{n - 1} \binom{n - 1}{d} \binom{n - 1 - d}{t} \binom{d - j}{n - d - t - 2}$. -/
theorem card_fibPolysOfPerim_diag_filter_des_lmin_lev_eq_div {n : ℕ} (hn : 2 ≤ n)
    {d : ℕ} (hd : 1 ≤ d) {j : ℕ} (hj : 2 ≤ j) (t : ℕ) :
    ((fibPolysOfPerim n n).filter fun P ↦ P.des = d ∧ P.lmin = j ∧ P.lev = t).card =
      (((j : ℤ) - 1) * ((n - 1).choose d : ℤ) * ((n - 1 - d).choose t : ℤ) *
        intBinom ((d : ℤ) - (j : ℤ)) ((n : ℤ) - (d : ℤ) - (t : ℤ) - 2) /
          ((n - 1 : ℕ) : ℤ)).toNat := by
  have hmul := mul_card_fibPolysOfPerim_diag_filter_des_lmin_lev hn hd hj t
  rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega] at hmul
  rw [← hmul, mul_comm ((n - 1 : ℕ) : ℤ), Int.mul_ediv_cancel _ (by omega), Int.toNat_natCast]

/-- Equivalence between `n - 2 * d ≤ t ∧ t ≤ n - d - 1` and
`(0 : ℤ) ≤ t ∧ (n : ℤ) - 2 * d ≤ t ∧ t ≤ n - d - 1` when `1 ≤ n` and `d ≤ n - 1`. -/
lemma diag_des_lev_range_iff_int {n d : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n - 1) (t : ℕ) :
    (n - 2 * d ≤ t ∧ t ≤ n - d - 1) ↔
      ((0 : ℤ) ≤ (t : ℤ) ∧ (n : ℤ) - 2 * (d : ℤ) ≤ (t : ℤ) ∧
        (t : ℤ) ≤ (n : ℤ) - (d : ℤ) - 1) := by omega

private lemma sum_range_choose (N c : ℕ) :
    ∑ m ∈ Finset.range N, m.choose c = N.choose (c + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private lemma succ_mul_choose_sub_one' {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    b * a.choose b = a * (a - 1).choose (b - 1) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha; obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  simpa [mul_comm] using (Nat.add_one_mul_choose_eq a' b').symm

private lemma sum_Icc_sub_choose_eq (d c : ℕ) :
    ∑ j ∈ Finset.Icc 1 (d - 1), (d - j - 1).choose c = (d - 1).choose (c + 1) := by
  rw [← sum_range_choose (d - 1) c]; exact Finset.sum_bij (fun j _ ↦ d - j - 1)
    (fun _ hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
    (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega) (fun m hm ↦ ⟨d - m - 1,
      Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hm; omega),
      by rw [Finset.mem_range] at hm; omega⟩) fun _ _ ↦ rfl

private lemma sum_Icc_mul_choose_sub {d b : ℕ} (hb : 1 ≤ b) (hbd : b + 1 ≤ d) :
    ∑ j ∈ Finset.Icc 1 (d - 1), j * (d - j - 1).choose (b - 1) = d.choose (b + 1) := by
  have hsum1 : (∑ j ∈ Finset.Icc 1 (d - 1), j * (d - j - 1).choose (b - 1)) +
      b * (∑ j ∈ Finset.Icc 1 (d - 1), (d - j).choose b) =
      d * (∑ j ∈ Finset.Icc 1 (d - 1), (d - j - 1).choose (b - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
    rw [succ_mul_choose_sub_one' (a := d - j) (b := b) (by omega) hb, ← add_mul,
      show j + (d - j) = d by omega]
  have hs1 := sum_Icc_sub_choose_eq d (b - 1); rw [show b - 1 + 1 = b by omega] at hs1
  have hs2 := sum_Icc_sub_choose_eq (d + 1) b
  rw [Nat.add_sub_cancel, show Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) by
      ext x; simp [Finset.mem_Icc]; omega, Finset.sum_insert (by simp; omega),
    show d + 1 - d - 1 = 0 by omega, Nat.choose_eq_zero_of_lt hb, zero_add] at hs2
  simp_rw [show ∀ j, d + 1 - j - 1 = d - j by intro; omega] at hs2
  have hfac := succ_mul_choose_sub_one' (a := d) (b := b + 1) (by omega) (by omega)
  rw [show b + 1 - 1 = b by omega, add_mul, one_mul] at hfac; rw [hs1, hs2] at hsum1; omega

private lemma mem_fibPolysOfPerim_diag_bounds {n : ℕ} (hn : 2 ≤ n) {P : FibonacciPolyomino}
    (hP : P ∈ fibPolysOfPerim n n) : 1 ≤ P.des ∧ P.des ≤ n - 1 ∧ 2 ≤ P.lmin ∧ P.lmin ≤ n := by
  have hx := numCols_eq_of_mem_fibPolysOfPerim hP
  have hlast : P.colHeight (P.numCols - 1) = 1 := by
    by_contra hne; have := P.one_le_colHeight (k := P.numCols - 1) (by omega)
    have := seqExc_polyToSeqGeTwo_add (P := P) (by omega)
    have := (mem_fibPolysOfPerim.mp hP).2; omega
  have := des_eq_seqAsc_polyToSeqEqOne_add_one (by omega) hlast
  have := lmin_eq_seqRlmin_polyToSeqEqOne_add_one (by omega) hlast
  have : 1 ≤ seqRlmin (polyToSeqEqOne P) := by
    rw [seqRlmin_eq_dyckReturns_phiFun]; exact one_le_dyckReturns_of_ne_zero fun h0 ↦ by
      have hlen := semilength_phiFun (polyToSeqEqOne P)
      rw [h0, DyckWord.semilength_zero, length_polyToSeqEqOne] at hlen; omega
  have := des_lt_numCols P; have := lmin_le_numCols P; omega

private lemma dyckRefinedR_eq_zero_of_intBinom_zero {ℓ k j e : ℕ} (hj : 1 ≤ j) (hk : k ≤ ℓ)
    (h0 : intBinom ((k : ℤ) - j - 1) ((ℓ : ℤ) - k - e - 1) = 0) :
    dyckRefinedR ℓ k j e = 0 := by
  by_cases hkj : k < j
  · exact dyckRefinedR_eq_zero_of_k_lt_j hkj
  · have hm := mul_dyckRefinedR hj (by omega) hk (e := e)
    rw [h0, mul_zero] at hm; exact_mod_cast (mul_eq_zero.mp hm).resolve_left (by omega)

private lemma sum_dyckRefinedR_diag {n d t : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n - 1) :
    (∑ j ∈ Finset.Icc 1 (n - 1), dyckRefinedR (n - 1) d j t) *
        ((n - d - t).factorial * (2 * d + t - n).factorial * t.factorial *
          (n - 1 - d - t).factorial) =
      if n - 2 * d ≤ t ∧ t ≤ n - d - 1 then (n - 2).factorial else 0 := by
  let ℓ := n - 1; have hℓ : 1 ≤ ℓ := by omega
  by_cases hrange : n - 2 * d ≤ t ∧ t ≤ n - d - 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrange h]
    by_cases ht_top : t = n - d - 1
    · have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : d - 1 ≤ n - 2)
      rw [show n - 2 - (d - 1) = t by omega, mul_assoc] at hfac
      rw [Finset.sum_eq_single d (fun j hj hjd ↦ by
          rw [Finset.mem_Icc] at hj
          exact dyckRefinedR_eq_zero_of_intBinom_zero hj.1 hdn
            (by rw [intBinom_def]; split_ifs <;> omega))
          (fun hmem ↦ absurd (Finset.mem_Icc.mpr ⟨hd1, hdn⟩) hmem), dyckRefinedR_self hd1 rfl
        (by omega), show ℓ - 1 = n - 2 by omega, show n - d - t = 1 by omega, show 2 * d + t -
        n = d - 1 by omega, show n - 1 - d - t = 0 by omega, Nat.factorial_one,
        Nat.factorial_zero, one_mul, mul_one, hfac]
    · let b := n - 1 - d - t; have ⟨hb, hbd⟩ : 1 ≤ b ∧ b + 1 ≤ d := by omega
      have hsum_eq : ℓ * ∑ j ∈ Finset.Icc 1 ℓ, dyckRefinedR ℓ d j t =
          ℓ.choose d * (ℓ - d).choose t * d.choose (b + 1) := by
        rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega) :
            Finset.Icc 1 (d - 1) ⊆ Finset.Icc 1 ℓ) (fun j hj hjnot ↦ by
              rw [Finset.mem_Icc] at hj hjnot
              exact dyckRefinedR_eq_zero_of_intBinom_zero hj.1 hdn
                (by rw [intBinom_def]; split_ifs <;> omega)), Finset.mul_sum]
        have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 (d - 1)) : ℓ * dyckRefinedR ℓ d j t =
            ℓ.choose d * (ℓ - d).choose t * (j * (d - j - 1).choose (b - 1)) := by
          rw [Finset.mem_Icc] at hj
          have hm := mul_dyckRefinedR (ℓ := ℓ) (k := d) (j := j) (e := t) hj.1 (by omega) hdn
          rw [show (d : ℤ) - j - 1 = ((d - j - 1 : ℕ) : ℤ) by omega,
            show (ℓ : ℤ) - d - t - 1 = ((b - 1 : ℕ) : ℤ) by omega, intBinom_natCast] at hm
          zify; rw [hm]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_Icc_mul_choose_sub hb hbd]
      have hF : (n - d - t).factorial * (2 * d + t - n).factorial * t.factorial * b.factorial =
          (b + 1).factorial * (d - (b + 1)).factorial * t.factorial * (ℓ - d - t).factorial := by
        rw [show n - d - t = b + 1 by omega, show 2 * d + t - n = d - (b + 1) by omega,
          show ℓ - d - t = b by omega]
      apply Nat.eq_of_mul_eq_mul_left hℓ
      rw [hF, ← mul_assoc, hsum_eq, show ℓ * (n - 2).factorial = ℓ.factorial by
        rw [show ℓ = (n - 2) + 1 by omega, Nat.factorial_succ]]
      calc ℓ.choose d * (ℓ - d).choose t * d.choose (b + 1) * ((b + 1).factorial *
            (d - (b + 1)).factorial * t.factorial * (ℓ - d - t).factorial)
          = ℓ.choose d * ((ℓ - d).choose t * t.factorial * (ℓ - d - t).factorial) *
            (d.choose (b + 1) * (b + 1).factorial * (d - (b + 1)).factorial) := by ring
        _ = ℓ.factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial (by omega : t ≤ ℓ - d),
            Nat.choose_mul_factorial_mul_factorial hbd, mul_right_comm,
            Nat.choose_mul_factorial_mul_factorial hdn]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrange, Finset.sum_eq_zero fun j hj ↦ by
      have hj1 := (Finset.mem_Icc.mp hj).1
      exact if ht_hi : n - d - 1 < t then dyckRefinedR_eq_zero_of_sub_lt_e (by omega)
        else dyckRefinedR_eq_zero_of_intBinom_zero hj1 hdn
          (by rw [intBinom_def]; split_ifs <;> omega), zero_mul]

/-- Factorial divisibility for diagonal descent–level counts:
for $n \ge 2$, $1 \le d \le n - 1$, and $n - 2d \le t \le n - d - 1$, the multinomial-like
product $(n - d - t)! \, (2d + t - n)! \, t! \, (n - 1 - d - t)!$ divides $(n - 2)!$. -/
theorem dvd_factorial_fibPolysOfPerim_diag_filter_des_lev {n d t : ℕ}
    (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n - 1) (ht1 : n - 2 * d ≤ t) (ht2 : t ≤ n - d - 1) :
    (n - d - t).factorial * (2 * d + t - n).factorial * t.factorial *
      (n - 1 - d - t).factorial ∣ (n - 2).factorial := by
  have h := sum_dyckRefinedR_diag hn hd1 hdn (t := t)
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨ht1, ht2⟩ hnot] at h
  exact ⟨_, h.symm.trans (mul_comm _ _)⟩

private lemma sum_diag_lmin_fiber {n d t : ℕ} (hn : 2 ≤ n)
    (S : Finset FibonacciPolyomino) (hS : ∀ P ∈ S, P ∈ fibPolysOfPerim n n)
    (hfib : ∀ j, 2 ≤ j → (S.filter fun P ↦ P.lmin = j).card = dyckRefinedR (n - 1) d (j - 1) t) :
    S.card = ∑ j ∈ Finset.Icc 1 (n - 1), dyckRefinedR (n - 1) d j t := by
  rw [Finset.card_eq_sum_card_fiberwise fun P hP ↦ Finset.mem_Icc.mpr
      ⟨(mem_fibPolysOfPerim_diag_bounds hn (hS P hP)).2.2.1,
        (mem_fibPolysOfPerim_diag_bounds hn (hS P hP)).2.2.2⟩,
    Finset.sum_congr rfl fun j hj ↦ hfib j (Finset.mem_Icc.mp hj).1,
    sum_Icc_two_sub_one n fun j ↦ dyckRefinedR (n - 1) d j t]

/-- Diagonal joint descent–level count: for $n \ge 2$, $1 \le d \le n - 1$, and $t \ge 0$, the
number of diagonal Fibonacci polyominoes in $\mathcal{F}_{n, n}$ with $d$ descents and $t$ levels
equals $\frac{(n - 2)!}{(n - d - t)! \, (2d + t - n)! \, t! \, (n - 1 - d - t)!}$ when
$\max\{0, n - 2d\} \le t \le n - d - 1$, and `0` otherwise. -/
theorem card_fibPolysOfPerim_diag_filter_des_lev {n : ℕ} (hn : 2 ≤ n)
    {d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n - 1) (t : ℕ) :
    ((fibPolysOfPerim n n).filter fun P ↦ P.des = d ∧ P.lev = t).card =
      if n - 2 * d ≤ t ∧ t ≤ n - d - 1 then
        (n - 2).factorial /
          ((n - d - t).factorial * (2 * d + t - n).factorial * t.factorial *
            (n - 1 - d - t).factorial)
      else 0 := by
  let S := (fibPolysOfPerim n n).filter fun P ↦ P.des = d ∧ P.lev = t; change S.card = _
  rw [sum_diag_lmin_fiber hn S (fun _ hP ↦ (Finset.mem_filter.mp hP).1) fun j hj2 ↦ by
    rw [← card_fibPolysOfPerim_diag_filter_des_lmin_lev hn hd1 hj2 t]
    congr 1; ext P; simp [S]; tauto]
  have hprod := sum_dyckRefinedR_diag hn hd1 hdn (t := t)
  by_cases hrange : n - 2 * d ≤ t ∧ t ≤ n - d - 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrange h] at hprod ⊢
    exact (Nat.div_eq_of_eq_mul_left (by positivity) hprod.symm).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrange] at hprod ⊢
    exact (Nat.mul_eq_zero.mp hprod).resolve_right (by positivity)

/-- Diagonal level distribution via Motzkin numbers: for $n \ge 2$ and $t \ge 0$, the number of
diagonal Fibonacci polyominoes in $\mathcal{F}_{n, n}$ with $t$ levels equals
$\binom{n - 2}{t} M_{n - 2 - t}$ when $t \le n - 2$, and `0` when $n - 2 < t$. -/
theorem card_fibPolysOfPerim_diag_filter_lev {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    ((fibPolysOfPerim n n).filter fun P ↦ P.lev = t).card =
      if t ≤ n - 2 then (n - 2).choose t * Nat.motzkin (n - 2 - t) else 0 := by
  let S := (fibPolysOfPerim n n).filter fun P ↦ P.lev = t; change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise fun P hP ↦ Finset.mem_Icc.mpr
      ⟨(mem_fibPolysOfPerim_diag_bounds hn (Finset.mem_filter.mp hP).1).1,
        (mem_fibPolysOfPerim_diag_bounds hn (Finset.mem_filter.mp hP).1).2.1⟩,
    Finset.sum_congr rfl fun d hd ↦ sum_diag_lmin_fiber hn (S.filter fun P ↦ P.des = d)
      (fun _ hP ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1) fun j hj2 ↦ by
        rw [← card_fibPolysOfPerim_diag_filter_des_lmin_lev hn (Finset.mem_Icc.mp hd).1 hj2 t]
        congr 1; ext P; simp [S]; tauto]
  by_cases ht : t ≤ n - 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    simpa [show n - 1 - 1 = n - 2 by omega, show n - 1 - t - 1 = n - 2 - t by omega] using
      sum_dyckRefinedR_eq_choose_mul_motzkin (by omega : 1 ≤ n - 1) (by omega : t ≤ (n - 1) - 1)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    exact Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun j _ ↦
      dyckRefinedR_eq_zero_of_le_e (by omega)

/-- Zero-level specialization of the diagonal level distribution: for $n \ge 2$, the number of
diagonal Fibonacci polyominoes in $\mathcal{F}_{n, n}$ with no levels equals the Motzkin number
$M_{n - 2}$. -/
theorem card_fibPolysOfPerim_diag_filter_lev_zero {n : ℕ} (hn : 2 ≤ n) :
    ((fibPolysOfPerim n n).filter fun P ↦ P.lev = 0).card = Nat.motzkin (n - 2) := by
  simp [card_fibPolysOfPerim_diag_filter_lev hn 0]

end Theorem45AndDiagonal

end Papers.arxiv_2609_30097
