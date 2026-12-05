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

public import Papers.arxiv_2608_05142.TwoModular
public import Papers.arxiv_2608_05142.InsertionInverse
public import Papers.arxiv_2608_05142.OddDissolution
public import Papers.arxiv_2608_05142.GlaisherMap

/-!
# The Berkovich–Uncu Bijection $F = G \circ \psi^{-1} \circ \Phi \circ \varphi$

This module assembles the four component bijections `phiEquiv` ($\varphi$), `PhiEquiv` ($\Phi$),
`psiInvEquiv` ($\psi^{-1}$), and `glaisherMapEquiv` ($G$) into the explicit self-bijection
`F_equiv` ($F$) of $\mathcal{D}(n)$, proves statistic transfer (`r1_F`, `r3_F`), proves that $F$
restricts to a bijection `F_fiber_equiv` / `berkovich_uncu_bijection` from
$\mathcal{D}_{i,j}(n)$ to $\mathcal{D}'_{i,j}(n)$ (`thm:main`), deduces the Berkovich–Uncu
partition identity (`thm:BU`), records the equinumerosity of all four Euler classes (`rem:euler`),
verifies the worked example $\lambda = (7, 6, 2, 1)$ (`sec:example`), and verifies all 15 rows
and exhaustiveness of the verification table for $\mathcal{D}_{1,1}(16)$ (`sec:table`). All proofs
use standard Lean axioms only.

## Main declarations

- `Papers.arxiv_2608_05142.F_equiv`, `Papers.arxiv_2608_05142.F`: the four-map bijection
  $F = G \circ \psi^{-1} \circ \Phi \circ \varphi : \mathcal{D}(n) \simeq \mathcal{D}(n)$ and its
  partition-level function.
- `Papers.arxiv_2608_05142.F_equiv_symm_apply`: explicit inverse decomposition
  $F^{-1} = \varphi^{-1} \circ \Phi^{-1} \circ \psi \circ G^{-1}$.
- `Papers.arxiv_2608_05142.r1_F`, `Papers.arxiv_2608_05142.r3_F`: statistic transport
  $r_1(F(\lambda)) = e_1(\lambda)$ and $r_3(F(\lambda)) = e_3(\lambda)$.
- `Papers.arxiv_2608_05142.F_fiber_equiv`,
  `Papers.arxiv_2608_05142.berkovich_uncu_bijection`: fiber restriction `thm:main` from
  $\mathcal{D}_{i,j}(n)$ to $\mathcal{D}'_{i,j}(n)$.
- `Papers.arxiv_2608_05142.berkovich_uncu_card`, `Papers.arxiv_2608_05142.berkovich_uncu`:
  Berkovich–Uncu identity `thm:BU` ($|\mathcal{D}_{i,j}(n)| = |\mathcal{D}'_{i,j}(n)|$).
- `Papers.arxiv_2608_05142.euler_classes_equinumerous`: equinumerosity of $\mathcal{D}(n)$,
  $\mathcal{A}_1(n)$, $\mathcal{A}_2(n)$, and $\mathcal{O}(n)$ (`rem:euler`).
- `Papers.arxiv_2608_05142.worked_example_7_6_2_1`: full four-map trace on $(7, 6, 2, 1)$
  (`sec:example`).
- `Papers.arxiv_2608_05142.verification_table_16`,
  `Papers.arxiv_2608_05142.card_strictFiberE_16_1_1`: exhaustive verification of all 15 rows
  of $\mathcal{D}_{1,1}(16)$ (`sec:table`).

## Source correspondence

Source file: `main-5.tex` (`arXiv:2608.05142`):

- Section 1, Theorem `\label{thm:BU}`: `berkovich_uncu_card`,
  `berkovich_uncu`.
- Section 2.1, Remark `\label{rem:euler}`: `euler_classes_equinumerous`.
- Section 2.6, Theorem `\label{thm:main}` and unnumbered inverse remark:
  `F_equiv`, `F`, `F_equiv_symm_apply`, `r1_F`, `r3_F`, `F_fiber_equiv`,
  `berkovich_uncu_bijection`.
- Section 3.1: `worked_example_7_6_2_1`.
- Section 3.2: `verification_table_16`, `card_strictFiberE_16_1_1`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_05142

/-! ### Equinumerosity of All Four Euler Classes (`rem:euler`) -/

/-- All four partition classes `distincts n`, `A1 n`, `A2 n`, and `odds n` have the same
cardinality (`rem:euler`). -/
theorem euler_classes_equinumerous (n : ℕ) :
    #(Nat.Partition.distincts n) = #(A1 n) ∧
      #(A1 n) = #(A2 n) ∧
      #(A2 n) = #(Nat.Partition.odds n) ∧
      #(Nat.Partition.odds n) = #(Nat.Partition.distincts n) := by
  have h1 : #(Nat.Partition.distincts n) = #(A1 n) := by
    simpa only [Fintype.card_coe] using Fintype.card_congr (phiEquiv n)
  exact ⟨h1, card_A1_eq_card_A2 n, card_A2_eq_card_odds n, card_odds_eq_card_distincts n⟩

/-! ### The Bijection `F = G ∘ ψ⁻¹ ∘ Φ ∘ φ` (`sec:proof`, `thm:main`, `thm:BU`) -/

/-- The four-map bijection `F = G ∘ ψ⁻¹ ∘ Φ ∘ φ : D(n) ≃ D(n)`. -/
def F_equiv (n : ℕ) :
    {p : n.Partition // p ∈ Nat.Partition.distincts n} ≃
      {p : n.Partition // p ∈ Nat.Partition.distincts n} :=
  (((phiEquiv n).trans (PhiEquiv n)).trans (psiInvEquiv n)).trans (glaisherMapEquiv n)

/-- Unfolding equation for `F_equiv`. -/
theorem F_equiv_def (n : ℕ) :
    F_equiv n =
      (((phiEquiv n).trans (PhiEquiv n)).trans (psiInvEquiv n)).trans (glaisherMapEquiv n) := by
  rfl

/-- Application formula for `F_equiv`. -/
@[simp]
theorem F_equiv_apply (n : ℕ) (p : {p : n.Partition // p ∈ Nat.Partition.distincts n}) :
    F_equiv n p =
      glaisherMapEquiv n (psiInvEquiv n (PhiEquiv n (phiEquiv n p))) := by
  rfl

/-- Explicit inverse decomposition `F⁻¹ = φ⁻¹ ∘ Φ⁻¹ ∘ ψ ∘ G⁻¹` (Section 2.6 remark). -/
@[simp]
theorem F_equiv_symm_apply (n : ℕ) (σ : {σ : n.Partition // σ ∈ Nat.Partition.distincts n}) :
    (F_equiv n).symm σ =
      (phiEquiv n).symm ((PhiEquiv n).symm (psiEquiv n ((glaisherMapEquiv n).symm σ))) := by
  rw [F_equiv_def]
  simp only [Equiv.symm_trans_apply]
  rw [← psiEquiv_def]

/-- Partition-level map `F` on `n.Partition`, equal to `F_equiv` on `distincts n` and extended
identically outside `distincts n`. -/
def F {n : ℕ} (p : n.Partition) : n.Partition :=
  if h : p ∈ Nat.Partition.distincts n then (F_equiv n ⟨p, h⟩).1 else p

/-- Unfolding equation for `F` on `p ∈ Nat.Partition.distincts n`. -/
theorem F_apply_of_mem {n : ℕ} {p : n.Partition} (hp : p ∈ Nat.Partition.distincts n) :
    F p = (F_equiv n ⟨p, hp⟩).1 := by
  rw [F]
  simp only [hp, ↓reduceDIte]

/-- `F` maps strict partitions of `n` to strict partitions of `n`. -/
theorem F_mem_distincts {n : ℕ} {p : n.Partition} (hp : p ∈ Nat.Partition.distincts n) :
    F p ∈ Nat.Partition.distincts n := by
  rw [F_apply_of_mem hp]
  exact (F_equiv n ⟨p, hp⟩).2

/-- Explicit four-map formula for `(F p)` when `p ∈ Nat.Partition.distincts n`. -/
theorem F_eq_four_maps {n : ℕ} {p : n.Partition} (hp : p ∈ Nat.Partition.distincts n) :
    F p = (glaisherMapEquiv n (psiInvEquiv n (PhiEquiv n (phiEquiv n ⟨p, hp⟩)))).1 :=
  F_apply_of_mem hp

/-- Statistic transport (`lem:phi`, `lem:Phi`, `lem:psiinv`, `lem:G`): `r1 (F p) = e1 p` for
every strict partition `p`. -/
theorem r1_F {n : ℕ} {p : n.Partition} (hp : p ∈ Nat.Partition.distincts n) :
    r1 (F p) = e1 p := by
  rw [F_apply_of_mem hp, F_equiv_apply]
  set α := phiEquiv n ⟨p, hp⟩
  set β := PhiEquiv n α
  set μ := psiInvEquiv n β
  calc r1 (glaisherMapEquiv n μ).1
      = #(μ.1.parts.toFinset.filter fun m ↦ m % 4 = 1 ∧ Odd (μ.1.parts.count m)) :=
          r1_glaisherMap μ
    _ = r1 β.1 := (r1_eq_card_odd_count_psiInv β).symm
    _ = r1 α.1 := PhiEquiv_r1 n α
    _ = e1 p := r1_phi n ⟨p, hp⟩

/-- Statistic transport (`lem:phi`, `lem:Phi`, `lem:psiinv`, `lem:G`): `r3 (F p) = e3 p` for
every strict partition `p`. -/
theorem r3_F {n : ℕ} {p : n.Partition} (hp : p ∈ Nat.Partition.distincts n) :
    r3 (F p) = e3 p := by
  rw [F_apply_of_mem hp, F_equiv_apply]
  set α := phiEquiv n ⟨p, hp⟩
  set β := PhiEquiv n α
  set μ := psiInvEquiv n β
  calc r3 (glaisherMapEquiv n μ).1
      = #(μ.1.parts.toFinset.filter fun m ↦ m % 4 = 3 ∧ Odd (μ.1.parts.count m)) :=
          r3_glaisherMap μ
    _ = r3 β.1 := (r3_eq_card_odd_count_psiInv β).symm
    _ = r3 α.1 := PhiEquiv_r3 n α
    _ = e3 p := r3_phi n ⟨p, hp⟩

/-- Inverse statistic transport: `e1 ((F_equiv n).symm σ).1 = r1 σ.1`. -/
theorem e1_F_symm {n : ℕ} (σ : {σ : n.Partition // σ ∈ Nat.Partition.distincts n}) :
    e1 ((F_equiv n).symm σ).1 = r1 σ.1 := by
  calc e1 ((F_equiv n).symm σ).1
      = r1 (F ((F_equiv n).symm σ).1) := (r1_F ((F_equiv n).symm σ).2).symm
    _ = r1 (F_equiv n ((F_equiv n).symm σ)).1 := by rw [F_apply_of_mem]
    _ = r1 σ.1 := by rw [(F_equiv n).apply_symm_apply]

/-- Inverse statistic transport: `e3 ((F_equiv n).symm σ).1 = r3 σ.1`. -/
theorem e3_F_symm {n : ℕ} (σ : {σ : n.Partition // σ ∈ Nat.Partition.distincts n}) :
    e3 ((F_equiv n).symm σ).1 = r3 σ.1 := by
  calc e3 ((F_equiv n).symm σ).1
      = r3 (F ((F_equiv n).symm σ).1) := (r3_F ((F_equiv n).symm σ).2).symm
    _ = r3 (F_equiv n ((F_equiv n).symm σ)).1 := by rw [F_apply_of_mem]
    _ = r3 σ.1 := by rw [(F_equiv n).apply_symm_apply]

/-- `F` maps `strictFiberE n i j` into `strictFiberR n i j`. -/
theorem F_mem_strictFiberR {n i j : ℕ} {p : n.Partition} (hp : p ∈ strictFiberE n i j) :
    F p ∈ strictFiberR n i j := by
  rw [mem_strictFiberE] at hp
  rw [mem_strictFiberR]
  exact ⟨F_mem_distincts hp.1, (r1_F hp.1).trans hp.2.1, (r3_F hp.1).trans hp.2.2⟩

/-- Explicit equivalence `F_fiber_equiv : strictFiberE n i j ≃ strictFiberR n i j` (`thm:main`). -/
def F_fiber_equiv (n i j : ℕ) :
    {p : n.Partition // p ∈ strictFiberE n i j} ≃
      {σ : n.Partition // σ ∈ strictFiberR n i j} where
  toFun p := ⟨F p.1, F_mem_strictFiberR p.2⟩
  invFun σ :=
    let hσ := mem_strictFiberR.mp σ.2
    let p := (F_equiv n).symm ⟨σ.1, hσ.1⟩
    ⟨p.1, mem_strictFiberE.mpr
      ⟨p.2, (e1_F_symm ⟨σ.1, hσ.1⟩).trans hσ.2.1, (e3_F_symm ⟨σ.1, hσ.1⟩).trans hσ.2.2⟩⟩
  left_inv p := by
    ext1
    have hp := (mem_strictFiberE.mp p.2).1
    dsimp only
    have hsub :
        (⟨F p.1, (mem_strictFiberR.mp (F_mem_strictFiberR p.2)).1⟩ :
          {σ : n.Partition // σ ∈ Nat.Partition.distincts n}) = F_equiv n ⟨p.1, hp⟩ :=
      Subtype.ext (F_apply_of_mem hp)
    rw [hsub]
    exact congrArg Subtype.val ((F_equiv n).left_inv ⟨p.1, hp⟩)
  right_inv σ := by
    ext1
    have hσ := (mem_strictFiberR.mp σ.2).1
    dsimp only
    rw [F_apply_of_mem ((F_equiv n).symm ⟨σ.1, hσ⟩).2]
    exact congrArg Subtype.val ((F_equiv n).right_inv ⟨σ.1, hσ⟩)

/-- Underlying partition of `(F_fiber_equiv n i j p).1` is `F p.1`. -/
@[simp]
theorem F_fiber_equiv_apply (n i j : ℕ) (p : {p : n.Partition // p ∈ strictFiberE n i j}) :
    (F_fiber_equiv n i j p).1 = F p.1 := by
  rfl

/-- Theorem `thm:main`: for all `n, i, j : ℕ`, `F` restricts to a bijection between
`strictFiberE n i j` (`D_{i,j}(n)`) and `strictFiberR n i j` (`D'_{i,j}(n)`). -/
theorem berkovich_uncu_bijection (n i j : ℕ) :
    Set.BijOn F (strictFiberE n i j : Set n.Partition)
      (strictFiberR n i j : Set n.Partition) := by
  refine ⟨fun p hp ↦ F_mem_strictFiberR (Finset.mem_coe.mp hp), fun p₁ hp₁ p₂ hp₂ heq ↦ ?_,
    fun σ hσ ↦ ?_⟩
  · have h1 : (F_fiber_equiv n i j ⟨p₁, Finset.mem_coe.mp hp₁⟩) =
        (F_fiber_equiv n i j ⟨p₂, Finset.mem_coe.mp hp₂⟩) := by
      ext1; exact heq
    exact congrArg Subtype.val ((F_fiber_equiv n i j).injective h1)
  · refine ⟨((F_fiber_equiv n i j).symm ⟨σ, Finset.mem_coe.mp hσ⟩).1,
      Finset.mem_coe.mpr ((F_fiber_equiv n i j).symm ⟨σ, Finset.mem_coe.mp hσ⟩).2, ?_⟩
    exact congrArg Subtype.val ((F_fiber_equiv n i j).apply_symm_apply ⟨σ, Finset.mem_coe.mp hσ⟩)

/-- Theorem `thm:BU` (fiber-cardinality form): `#(strictFiberE n i j) = #(strictFiberR n i j)`
for all `n, i, j : ℕ`. -/
theorem berkovich_uncu_card (n i j : ℕ) :
    (strictFiberE n i j).card = (strictFiberR n i j).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (F_fiber_equiv n i j)

/-- Theorem `thm:BU` (explicit filter-cardinality form): the number of strict partitions `λ ⊢ n`
with `e1 λ = i` and `e3 λ = j` equals the number of strict partitions `σ ⊢ n` with `r1 σ = i`
and `r3 σ = j`. -/
theorem berkovich_uncu (n i j : ℕ) :
    #{p ∈ Nat.Partition.distincts n | e1 p = i ∧ e3 p = j} =
      #{σ ∈ Nat.Partition.distincts n | r1 σ = i ∧ r3 σ = j} := by
  rw [← strictFiberE_def, ← strictFiberR_def]
  exact berkovich_uncu_card n i j

/-! ### Helpers for Section 3 Concrete Computations (`sec:example`, `sec:table`) -/

private theorem decide_a1Gap_eq (a b : ℕ) :
    decide (a1Gap a b) =
      (decide (a - b ≤ 4) && (decide (!(a % 2 = 0 ∨ b % 2 = 0)) || decide (a - b < 4))) := by
  have he : (a % 2 = 0 ∨ b % 2 = 0) ↔ Even a ∨ Even b := by simp only [Nat.even_iff]
  by_cases h1 : a - b ≤ 4 <;> by_cases h2 : Even a ∨ Even b <;> by_cases h3 : a - b < 4 <;>
    simp [a1Gap_def, h1, h2, h3, he]

private theorem e1List_eq_length (l : List ℕ) :
    e1List l =
      ((List.range l.length).filter fun i ↦
        decide (l[i]! % 2 = 1 ∧ (i + 1) % 2 = 1)).length := by
  rw [e1List_def, Finset.card_def, Finset.filter_val]
  have hr : (Finset.range l.length).val = ((List.range l.length : List ℕ) : Multiset ℕ) := rfl
  rw [hr, Multiset.filter_coe, Multiset.coe_card]

private theorem e3List_eq_length (l : List ℕ) :
    e3List l =
      ((List.range l.length).filter fun i ↦
        decide (l[i]! % 2 = 1 ∧ (i + 1) % 2 = 0)).length := by
  rw [e3List_def, Finset.card_def, Finset.filter_val]
  have hr : (Finset.range l.length).val = ((List.range l.length : List ℕ) : Multiset ℕ) := rfl
  rw [hr, Multiset.filter_coe, Multiset.coe_card]

private theorem phiList_eq_comp (l : List ℕ) :
    phiList l =
      (List.range ((l.head?.getD 0 + 1) / 2)).map (fun c ↦
        2 * (l.filter (2 * (c + 1) ≤ ·)).length + (l.filter (· == 2 * c + 1)).length) := by
  rw [phiList_def, colBound_def]
  exact List.map_congr_left fun c _ ↦ twoModularColSumList_eq l c

private def splitBaseTwo (x : ℕ) : ℕ × ℕ :=
  if x % 2 = 1 then (0, x)
  else if x % 4 = 2 then (1, x / 2)
  else if x % 8 = 4 then (2, x / 4)
  else (3, x / 8)

private theorem splitBase_two_eq (x : ℕ) (hx1 : 1 ≤ x) (hx15 : x ≤ 15) :
    Nat.splitBase 2 x = splitBaseTwo x := by
  rcases (by omega :
      x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨
      x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Nat.splitBase_eq_of_pow_mul (by omega) (by omega) rfl (by decide)

private theorem glaisherExpandParts_of_le15 {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ x ∧ x ≤ 15) :
    Nat.Partition.glaisherExpandParts 2 (l : Multiset ℕ) =
      ((l.flatMap fun x ↦
        let kr := splitBaseTwo x
        List.replicate (2 ^ kr.1) kr.2) : Multiset ℕ) := by
  induction l with
  | nil => simp [Nat.Partition.glaisherExpandParts_zero]
  | cons x xs ih =>
    have hx := hl x List.mem_cons_self
    have hxs := ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
    rw [← Multiset.cons_coe, Nat.Partition.glaisherExpandParts_cons,
      splitBase_two_eq x hx.1 hx.2, hxs, List.flatMap_cons, ← Multiset.coe_add,
      Multiset.coe_replicate]

private theorem phiCGJLList_of_none {a : List ℕ} (hno4 : ∀ x ∈ a, ¬ 4 ∣ x) :
    phiCGJLList a = a := by
  have hpre : preExtract a = (a, []) := preExtract_none (preExtractStep_eq_none.mpr fun j hj ↦ by
    by_contra ht
    have h := (isRemovableAt_eq_true a j).mp (Bool.eq_true_of_not_eq_false ht)
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at h
    exact hno4 a[j] (List.getElem_mem hj) h.2.1)
  have hiter : iterExtract a = (a, []) := iterExtract_none (iterExtractStep_eq_none.mpr hno4)
  rw [phiCGJLList_def, extractPhi_def, hpre]; dsimp only
  rw [hiter]; dsimp only
  simp [insertDelta_nil]

private theorem verify_table_row {l a b m s : List ℕ}
    (hpos_l : ∀ x ∈ l, 0 < x) (hsum_l : l.sum = 16) (hl_gt : l.Pairwise (· > ·))
    (he1_l : ((List.range l.length).filter fun i ↦
      decide (l[i]! % 2 = 1 ∧ (i + 1) % 2 = 1)).length = 1)
    (he3_l : ((List.range l.length).filter fun i ↦
      decide (l[i]! % 2 = 1 ∧ (i + 1) % 2 = 0)).length = 1)
    (hpos_m : ∀ x ∈ m, 0 < x) (hsum_m : m.sum = 16) (hm_ge : m.SortedGE)
    (hm_odd : ∀ x ∈ m, Odd x)
    (hpos_s : ∀ x ∈ s, 0 < x) (hsum_s : s.sum = 16) (hs_ge : s.SortedGE)
    (hs_gt : s.Pairwise (· > ·))
    (hphi : (List.range ((l.head?.getD 0 + 1) / 2)).map (fun c ↦
      2 * (l.filter (2 * (c + 1) ≤ ·)).length + (l.filter (· == 2 * c + 1)).length) = a)
    (hPhi : phiCGJLList a = b)
    (hpsi : (b.flatMap fun x ↦ if x % 2 = 1 then [x] else [x / 2, x / 2]).Perm m)
    (hs_le15 : ∀ x ∈ s, 1 ≤ x ∧ x ≤ 15)
    (hG : (s.flatMap fun x ↦
      let kr := splitBaseTwo x
      List.replicate (2 ^ kr.1) kr.2).Perm m) :
    let p := ofPosList 16 l hpos_l hsum_l
    p ∈ strictFiberE 16 1 1 ∧
      ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16)
        (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = a ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = b ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = m ∧
        sortedParts (F p) = s ∧
        F p ∈ strictFiberR 16 1 1 := by
  intro p
  have hsp : sortedParts p = l :=
    sortedParts_ofPosList ((hl_gt.imp (fun h ↦ Nat.le_of_lt h)).sortedGE) hpos_l hsum_l
  have hp : p ∈ Nat.Partition.distincts 16 := by
    rw [mem_distincts_iff_sortedGT, hsp]; exact hl_gt
  have hpfib : p ∈ strictFiberE 16 1 1 :=
    mem_strictFiberE.mpr ⟨hp,
      by rw [e1_def, hsp, e1List_eq_length, he1_l],
      by rw [e3_def, hsp, e3List_eq_length, he3_l]⟩
  have hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16 := (phiEquiv 16 ⟨p, hp⟩).2
  have hα_sp : sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = a := by
    rw [phiEquiv_sortedParts, hsp, phiList_eq_comp, hphi]
  have hβ : (PhiEquiv 16 ⟨(phiEquiv 16 ⟨p, hp⟩).1, hα⟩).1 ∈ A2 16 :=
    (PhiEquiv 16 ⟨(phiEquiv 16 ⟨p, hp⟩).1, hα⟩).2
  have hβ_sp : sortedParts (PhiEquiv 16 ⟨(phiEquiv 16 ⟨p, hp⟩).1, hα⟩).1 = b := by
    rw [PhiEquiv_apply, sortedParts_PhiFun hα, hα_sp, hPhi]
  have hμ_part : (psiInvEquiv 16 ⟨(PhiEquiv 16 ⟨_, hα⟩).1, hβ⟩).1 =
      ofPosList 16 m hpos_m hsum_m := by
    apply Nat.Partition.ext
    rw [psiInvEquiv_parts, ← coe_sortedParts (PhiEquiv 16 ⟨_, hα⟩).1, hβ_sp,
      psiInvParts_coe, ofPosList_parts, Multiset.coe_eq_coe]
    exact hpsi
  have hμ_sp : sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = m := by
    rw [hμ_part, sortedParts_ofPosList hm_ge hpos_m hsum_m]
  have hμ_odds : ofPosList 16 m hpos_m hsum_m ∈ Nat.Partition.odds 16 :=
    (mem_odds_ofPosList (n := 16) hpos_m hsum_m).mpr hm_odd
  let σ := ofPosList 16 s hpos_s hsum_s
  have hσ_dist : σ ∈ Nat.Partition.distincts 16 := by
    rw [mem_distincts_ofPosList (n := 16) hpos_s hsum_s]
    exact hs_gt.imp fun h ↦ Nat.ne_of_gt h
  have hsymm : (glaisherMapEquiv 16).symm ⟨σ, hσ_dist⟩ =
      ⟨ofPosList 16 m hpos_m hsum_m, hμ_odds⟩ := by
    apply Subtype.ext; apply Nat.Partition.ext
    rw [glaisherMapEquiv_symm_parts, ofPosList_parts, ofPosList_parts,
      glaisherExpandParts_of_le15 hs_le15, Multiset.coe_eq_coe]
    exact hG
  have hG_eq : glaisherMapEquiv 16 ⟨ofPosList 16 m hpos_m hsum_m, hμ_odds⟩ = ⟨σ, hσ_dist⟩ := by
    rw [← hsymm, (glaisherMapEquiv 16).apply_symm_apply]
  have hF_eq : F p = σ := by
    rw [F_apply_of_mem hp, F_equiv_apply]
    change (glaisherMapEquiv 16 (psiInvEquiv 16 ⟨(PhiEquiv 16 ⟨_, hα⟩).1, hβ⟩)).1 = σ
    have hμ_sub : psiInvEquiv 16 ⟨(PhiEquiv 16 ⟨_, hα⟩).1, hβ⟩ =
        ⟨ofPosList 16 m hpos_m hsum_m, hμ_odds⟩ := Subtype.ext hμ_part
    rw [hμ_sub, hG_eq]
  have hF_sp : sortedParts (F p) = s := by
    rw [hF_eq, sortedParts_ofPosList hs_ge hpos_s hsum_s]
  have hF_fib : F p ∈ strictFiberR 16 1 1 := F_mem_strictFiberR hpfib
  exact ⟨hpfib, hp, hα, hβ, hα_sp, hβ_sp, hμ_sp, hF_sp, hF_fib⟩

/-! ### Exhaustive Enumeration of Strict Partitions `strictPartLists` -/

private def strictPartLists : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _ + 1, 0 => []
  | s + 1, m + 1 =>
    strictPartLists (s + 1) m ++
      if m + 1 ≤ s + 1 then (strictPartLists (s - m) m).map ((m + 1) :: ·) else []

private theorem mem_strictPartLists : ∀ m s (l : List ℕ),
    l.Pairwise (· > ·) → (∀ x ∈ l, 0 < x ∧ x ≤ m) → l.sum = s →
    l ∈ strictPartLists s m := by
  intro m
  induction m with
  | zero =>
    intro s l _ hbd hsum
    cases s with
    | zero =>
      cases l with
      | nil => simp [strictPartLists]
      | cons x xs => have := hbd x List.mem_cons_self; omega
    | succ s' =>
      cases l with
      | nil => simp at hsum
      | cons x xs => have := hbd x List.mem_cons_self; omega
  | succ m ih =>
    intro s l hgt hbd hsum
    cases s with
    | zero =>
      cases l with
      | nil => simp [strictPartLists]
      | cons x xs =>
        have := (hbd x List.mem_cons_self).1
        simp only [List.sum_cons] at hsum; omega
    | succ s' =>
      rw [strictPartLists, List.mem_append]
      by_cases hm : m + 1 ∈ l
      · right
        cases l with
        | nil => simp at hm
        | cons x xs =>
          have hpair := List.pairwise_cons.mp hgt
          have hx_le := (hbd x List.mem_cons_self).2
          have hx_eq : x = m + 1 := by
            rcases List.mem_cons.mp hm with rfl | hxs
            · rfl
            · have := hpair.1 (m + 1) hxs; omega
          subst hx_eq
          have hle_sum : m + 1 ≤ s' + 1 := by simp only [List.sum_cons] at hsum; omega
          simp only [hle_sum, ↓reduceIte, List.mem_map]
          refine ⟨xs, ih (s' - m) xs hpair.2 (fun y hy ↦ ?_) ?_, rfl⟩
          · exact ⟨(hbd y (List.mem_cons_of_mem _ hy)).1,
              by have := hpair.1 y hy; omega⟩
          · simp only [List.sum_cons] at hsum; omega
      · left
        refine ih (s' + 1) l hgt (fun y hy ↦ ?_) hsum
        have hy0 := hbd y hy
        have hne : y ≠ m + 1 := fun heq ↦ hm (heq ▸ hy)
        exact ⟨hy0.1, by omega⟩

private def table16Inputs : List (List ℕ) :=
  [[15, 1], [13, 3], [12, 3, 1], [11, 5], [11, 3, 2],
   [10, 5, 1], [9, 7], [9, 5, 2], [9, 4, 2, 1], [8, 7, 1],
   [8, 5, 3], [8, 4, 3, 1], [7, 6, 2, 1], [7, 5, 4], [6, 5, 3, 2]]

private theorem table16Inputs_eq_filter :
    (strictPartLists 16 16).filter (fun l ↦ decide (e1List l = 1 ∧ e3List l = 1)) =
      table16Inputs.reverse := by
  simp only [e1List_eq_length, e3List_eq_length]
  decide

/-! ### Worked Example (`sec:example`) and Verification Table (`sec:table`) -/

/-- Verification of Section 3.1 worked example: traces `λ = (7, 6, 2, 1) ∈ D(16)` through its
`2`-modular diagram, `φ`, `Φ`, `ψ⁻¹`, and `G` to `F(7, 6, 2, 1) = (11, 5)` with
`(r1, r3) = (1, 1)`. -/
theorem worked_example_7_6_2_1 :
    let p := ofPosList 16 [7, 6, 2, 1] (by decide) rfl
    p ∈ strictFiberE 16 1 1 ∧
      twoModularDiagram p = [[2, 2, 2, 1], [2, 2, 2], [2], [1]] ∧
      ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16)
        (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [7, 4, 4, 1] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [11, 5] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [11, 5] ∧
        sortedParts (F p) = [11, 5] ∧
        F p ∈ strictFiberR 16 1 1 := by
  have ha1 : IsA1List [7, 4, 4, 1] := by rw [isA1List_iff_fin]; decide
  have hPhi : phiCGJLList [7, 4, 4, 1] = [11, 5] := by
    rw [← PhiFun_ofPosList (n := 16) (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide) rfl
      ha1, phiCGJL_example_2.2.2,
      sortedParts_ofPosList (n := 16) (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide) rfl]
  have hrow := verify_table_row (l := [7, 6, 2, 1]) (a := [7, 4, 4, 1]) (b := [11, 5])
    (m := [11, 5]) (s := [11, 5]) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) hPhi (by decide) (by decide) (by decide)
  dsimp only at hrow
  have hdiag : twoModularDiagram (ofPosList 16 [7, 6, 2, 1] (by decide) rfl) =
      [[2, 2, 2, 1], [2, 2, 2], [2], [1]] := by
    rw [twoModularDiagram_def,
      sortedParts_ofPosList (n := 16) (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide) rfl]
    simp only [List.map_cons, List.map_nil, twoModularRow_def]; decide
  exact ⟨hrow.1, hdiag, hrow.2⟩

private theorem verification_table_16_part1 :
    (let p := ofPosList 16 [15, 1] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [3, 2, 2, 2, 2, 2, 2, 1] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [3, 2, 2, 2, 2, 2, 2, 1] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ∧
        sortedParts (F p) = [8, 4, 3, 1] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [13, 3] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [4, 3, 2, 2, 2, 2, 1] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [7, 2, 2, 2, 2, 1] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [7, 1, 1, 1, 1, 1, 1, 1, 1, 1] ∧
        sortedParts (F p) = [8, 7, 1] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [12, 3, 1] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [5, 3, 2, 2, 2, 2] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [5, 3, 2, 2, 2, 2] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [5, 3, 1, 1, 1, 1, 1, 1, 1, 1] ∧
        sortedParts (F p) = [8, 5, 3] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [11, 5] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [4, 4, 3, 2, 2, 1] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [11, 2, 2, 1] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [11, 1, 1, 1, 1, 1] ∧
        sortedParts (F p) = [11, 4, 1] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [11, 3, 2] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [6, 3, 2, 2, 2, 1] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [6, 3, 2, 2, 2, 1] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [3, 3, 3, 1, 1, 1, 1, 1, 1, 1] ∧
        sortedParts (F p) = [6, 4, 3, 2, 1] ∧ F p ∈ strictFiberR 16 1 1) := by
  have r1 := verify_table_row (l := [15, 1]) (a := [3, 2, 2, 2, 2, 2, 2, 1])
    (b := [3, 2, 2, 2, 2, 2, 2, 1]) (m := [3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
    (s := [8, 4, 3, 1]) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) (phiCGJLList_of_none (by decide)) (by decide) (by decide) (by decide)
  have hPhi2 : phiCGJLList [4, 3, 2, 2, 2, 2, 1] = [7, 2, 2, 2, 2, 1] := by
    have hp1 : preExtractStep [4, 3, 2, 2, 2, 2, 1] = some ([3, 2, 2, 2, 2, 1], 4) := by
      simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
    have hp2 : preExtractStep [3, 2, 2, 2, 2, 1] = none := by
      simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
    have hi : iterExtractStep [3, 2, 2, 2, 2, 1] = none :=
      iterExtractStep_eq_none.mpr (by decide)
    have hs : ([3, 2, 2, 2, 2, 1] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
    rw [phiCGJLList_def, extractPhi_def, preExtract_some hp1, preExtract_none hp2]
    dsimp only; rw [iterExtract_none hi]; dsimp only
    rw [List.append_nil, List.mergeSort_eq_self (· ≥ ·) (by decide)]
    rw [insertDelta_cons, insertStep_eq_noSort hs, insertDelta_nil]; decide
  have r2 := verify_table_row (l := [13, 3]) (a := [4, 3, 2, 2, 2, 2, 1])
    (b := [7, 2, 2, 2, 2, 1]) (m := [7, 1, 1, 1, 1, 1, 1, 1, 1, 1])
    (s := [8, 7, 1]) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) hPhi2 (by decide) (by decide) (by decide)
  have r3 := verify_table_row (l := [12, 3, 1]) (a := [5, 3, 2, 2, 2, 2])
    (b := [5, 3, 2, 2, 2, 2]) (m := [5, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (s := [8, 5, 3]) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) (phiCGJLList_of_none (by decide)) (by decide) (by decide) (by decide)
  have hPhi4 : phiCGJLList [4, 4, 3, 2, 2, 1] = [11, 2, 2, 1] := by
    have hp1 : preExtractStep [4, 4, 3, 2, 2, 1] = some ([4, 3, 2, 2, 1], 4) := by
      simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
    have hp2 : preExtractStep [4, 3, 2, 2, 1] = some ([3, 2, 2, 1], 4) := by
      simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
    have hp3 : preExtractStep [3, 2, 2, 1] = none := by
      simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
    have hi : iterExtractStep [3, 2, 2, 1] = none := iterExtractStep_eq_none.mpr (by decide)
    have hs1 : ([3, 2, 2, 1] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
    have hs2 : ([7, 2, 2, 1] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
    rw [phiCGJLList_def, extractPhi_def, preExtract_some hp1, preExtract_some hp2,
      preExtract_none hp3]
    dsimp only; rw [iterExtract_none hi]; dsimp only
    rw [List.append_nil, List.mergeSort_eq_self (· ≥ ·) (by decide)]
    rw [insertDelta_cons, insertStep_eq_noSort hs1,
      show (List.take (4 / 4) [3, 2, 2, 1]).map (· + 4) ++ [3, 2, 2, 1].drop (4 / 4) =
        [7, 2, 2, 1] from by decide,
      insertDelta_cons, insertStep_eq_noSort hs2, insertDelta_nil]; decide
  have r4 := verify_table_row (l := [11, 5]) (a := [4, 4, 3, 2, 2, 1])
    (b := [11, 2, 2, 1]) (m := [11, 1, 1, 1, 1, 1])
    (s := [11, 4, 1]) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) hPhi4 (by decide) (by decide) (by decide)
  have r5 := verify_table_row (l := [11, 3, 2]) (a := [6, 3, 2, 2, 2, 1])
    (b := [6, 3, 2, 2, 2, 1]) (m := [3, 3, 3, 1, 1, 1, 1, 1, 1, 1])
    (s := [6, 4, 3, 2, 1]) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) (phiCGJLList_of_none (by decide)) (by decide) (by decide) (by decide)
  exact ⟨r1, r2, r3, r4, r5⟩

private theorem verification_table_16_part2 :
    (let p := ofPosList 16 [10, 5, 1] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [5, 4, 3, 2, 2] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [9, 3, 2, 2] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [9, 3, 1, 1, 1, 1] ∧
        sortedParts (F p) = [9, 4, 3] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [9, 7] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [4, 4, 4, 3, 1] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [15, 1] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [15, 1] ∧
        sortedParts (F p) = [15, 1] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [9, 5, 2] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [6, 4, 3, 2, 1] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [10, 3, 2, 1] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [5, 5, 3, 1, 1, 1] ∧
        sortedParts (F p) = [10, 3, 2, 1] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [9, 4, 2, 1] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [7, 4, 2, 2, 1] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [7, 6, 2, 1] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [7, 3, 3, 1, 1, 1] ∧
        sortedParts (F p) = [7, 6, 2, 1] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [8, 7, 1] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [5, 4, 4, 3] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [13, 3] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [13, 3] ∧
        sortedParts (F p) = [13, 3] ∧ F p ∈ strictFiberR 16 1 1) := by
  have hPhi6 : phiCGJLList [5, 4, 3, 2, 2] = [9, 3, 2, 2] := by
    have hp1 : preExtractStep [5, 4, 3, 2, 2] = some ([5, 3, 2, 2], 4) := by
      simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
    have hp2 : preExtractStep [5, 3, 2, 2] = none := by
      simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
    have hi : iterExtractStep [5, 3, 2, 2] = none := iterExtractStep_eq_none.mpr (by decide)
    have hs : ([5, 3, 2, 2] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
    rw [phiCGJLList_def, extractPhi_def, preExtract_some hp1, preExtract_none hp2]
    dsimp only; rw [iterExtract_none hi]; dsimp only
    rw [List.append_nil, List.mergeSort_eq_self (· ≥ ·) (by decide)]
    rw [insertDelta_cons, insertStep_eq_noSort hs, insertDelta_nil]; decide
  have r6 := verify_table_row (l := [10, 5, 1]) (a := [5, 4, 3, 2, 2])
    (b := [9, 3, 2, 2]) (m := [9, 3, 1, 1, 1, 1])
    (s := [9, 4, 3]) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) hPhi6 (by decide) (by decide) (by decide)
  have hPhi7 : phiCGJLList [4, 4, 4, 3, 1] = [15, 1] := by
    have hp1 : preExtractStep [4, 4, 4, 3, 1] = some ([4, 4, 3, 1], 4) := by
      simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
    have hp2 : preExtractStep [4, 4, 3, 1] = some ([4, 3, 1], 4) := by
      simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
    have hp3 : preExtractStep [4, 3, 1] = some ([3, 1], 4) := by
      simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
    have hp4 : preExtractStep [3, 1] = none := by
      simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
    have hi : iterExtractStep [3, 1] = none := iterExtractStep_eq_none.mpr (by decide)
    have hs1 : ([3, 1] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
    have hs2 : ([7, 1] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
    have hs3 : ([11, 1] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
    rw [phiCGJLList_def, extractPhi_def, preExtract_some hp1, preExtract_some hp2,
      preExtract_some hp3, preExtract_none hp4]
    dsimp only; rw [iterExtract_none hi]; dsimp only
    rw [List.append_nil, List.mergeSort_eq_self (· ≥ ·) (by decide)]
    rw [insertDelta_cons, insertStep_eq_noSort hs1,
      show (List.take (4 / 4) [3, 1]).map (· + 4) ++ [3, 1].drop (4 / 4) = [7, 1] from by decide,
      insertDelta_cons, insertStep_eq_noSort hs2,
      show (List.take (4 / 4) [7, 1]).map (· + 4) ++ [7, 1].drop (4 / 4) = [11, 1]
        from by decide,
      insertDelta_cons, insertStep_eq_noSort hs3, insertDelta_nil]; decide
  have r7 := verify_table_row (l := [9, 7]) (a := [4, 4, 4, 3, 1])
    (b := [15, 1]) (m := [15, 1]) (s := [15, 1])
    (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) hPhi7 (by decide) (by decide) (by decide)
  have hPhi8 : phiCGJLList [6, 4, 3, 2, 1] = [10, 3, 2, 1] := by
    have ha1 : IsA1List [6, 4, 3, 2, 1] := by rw [isA1List_iff_fin]; decide
    rw [← PhiFun_ofPosList (n := 16) (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide) rfl
      ha1, phiCGJL_example_1.2,
      sortedParts_ofPosList (n := 16) (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide) rfl]
  have r8 := verify_table_row (l := [9, 5, 2]) (a := [6, 4, 3, 2, 1])
    (b := [10, 3, 2, 1]) (m := [5, 5, 3, 1, 1, 1]) (s := [10, 3, 2, 1])
    (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) hPhi8 (by decide) (by decide) (by decide)
  have hPhi9 : phiCGJLList [7, 4, 2, 2, 1] = [7, 6, 2, 1] := by
    have hp1 : preExtractStep [7, 4, 2, 2, 1] = none := by
      simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
    have hi1 : iterExtractStep [7, 4, 2, 2, 1] = some ([3, 2, 2, 1], 8) := by
      rw [iterExtractStep_eq_some]
      refine ⟨1, by decide, by decide, by decide, ?_, by decide⟩
      rw [show (List.take 1 [7, 4, 2, 2, 1]).map (· - 4) ++ [7, 4, 2, 2, 1].drop (1 + 1) =
        [3, 2, 2, 1] from by decide, List.mergeSort_eq_self (· ≥ ·) (by decide)]
    have hi2 : iterExtractStep [3, 2, 2, 1] = none := iterExtractStep_eq_none.mpr (by decide)
    have hs : ([3, 2, 2, 1] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
    rw [phiCGJLList_def, extractPhi_def, preExtract_none hp1]
    dsimp only; rw [iterExtract_some hi1, iterExtract_none hi2]; dsimp only
    rw [List.nil_append, List.mergeSort_eq_self (· ≥ ·) (by decide)]
    rw [insertDelta_cons, insertStep_eq_noSort hs, insertDelta_nil]; decide
  have r9 := verify_table_row (l := [9, 4, 2, 1]) (a := [7, 4, 2, 2, 1])
    (b := [7, 6, 2, 1]) (m := [7, 3, 3, 1, 1, 1]) (s := [7, 6, 2, 1])
    (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) hPhi9 (by decide) (by decide) (by decide)
  have hPhi10 : phiCGJLList [5, 4, 4, 3] = [13, 3] := by
    have hp1 : preExtractStep [5, 4, 4, 3] = some ([5, 4, 3], 4) := by
      simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
    have hp2 : preExtractStep [5, 4, 3] = some ([5, 3], 4) := by
      simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
    have hp3 : preExtractStep [5, 3] = none := by
      simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
    have hi : iterExtractStep [5, 3] = none := iterExtractStep_eq_none.mpr (by decide)
    have hs1 : ([5, 3] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
    have hs2 : ([9, 3] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
    rw [phiCGJLList_def, extractPhi_def, preExtract_some hp1, preExtract_some hp2,
      preExtract_none hp3]
    dsimp only; rw [iterExtract_none hi]; dsimp only
    rw [List.append_nil, List.mergeSort_eq_self (· ≥ ·) (by decide)]
    rw [insertDelta_cons, insertStep_eq_noSort hs1,
      show (List.take (4 / 4) [5, 3]).map (· + 4) ++ [5, 3].drop (4 / 4) = [9, 3] from by decide,
      insertDelta_cons, insertStep_eq_noSort hs2, insertDelta_nil]; decide
  have r10 := verify_table_row (l := [8, 7, 1]) (a := [5, 4, 4, 3])
    (b := [13, 3]) (m := [13, 3]) (s := [13, 3])
    (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) hPhi10 (by decide) (by decide) (by decide)
  exact ⟨r6, r7, r8, r9, r10⟩

private theorem verification_table_16_part3 :
    (let p := ofPosList 16 [8, 5, 3] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [6, 5, 3, 2] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [6, 5, 3, 2] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [5, 3, 3, 3, 1, 1] ∧
        sortedParts (F p) = [6, 5, 3, 2] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [8, 4, 3, 1] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [7, 5, 2, 2] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [7, 5, 2, 2] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [7, 5, 1, 1, 1, 1] ∧
        sortedParts (F p) = [7, 5, 4] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [7, 6, 2, 1] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [7, 4, 4, 1] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [11, 5] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [11, 5] ∧
        sortedParts (F p) = [11, 5] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [7, 5, 4] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [6, 6, 3, 1] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [6, 6, 3, 1] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [3, 3, 3, 3, 3, 1] ∧
        sortedParts (F p) = [12, 3, 1] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [6, 5, 3, 2] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [8, 5, 3] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [9, 7] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [9, 7] ∧
        sortedParts (F p) = [9, 7] ∧ F p ∈ strictFiberR 16 1 1) := by
  have r11 := verify_table_row (l := [8, 5, 3]) (a := [6, 5, 3, 2])
    (b := [6, 5, 3, 2]) (m := [5, 3, 3, 3, 1, 1]) (s := [6, 5, 3, 2])
    (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) (phiCGJLList_of_none (by decide)) (by decide) (by decide) (by decide)
  have r12 := verify_table_row (l := [8, 4, 3, 1]) (a := [7, 5, 2, 2])
    (b := [7, 5, 2, 2]) (m := [7, 5, 1, 1, 1, 1]) (s := [7, 5, 4])
    (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) (phiCGJLList_of_none (by decide)) (by decide) (by decide) (by decide)
  have h13 := worked_example_7_6_2_1
  have r14 := verify_table_row (l := [7, 5, 4]) (a := [6, 6, 3, 1])
    (b := [6, 6, 3, 1]) (m := [3, 3, 3, 3, 3, 1]) (s := [12, 3, 1])
    (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) (phiCGJLList_of_none (by decide)) (by decide) (by decide) (by decide)
  have hPhi15 : phiCGJLList [8, 5, 3] = [9, 7] := by
    have hp1 : preExtractStep [8, 5, 3] = some ([5, 3], 8) := by
      simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
    have hp2 : preExtractStep [5, 3] = none := by
      simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
    have hi : iterExtractStep [5, 3] = none := iterExtractStep_eq_none.mpr (by decide)
    have hs : ([5, 3] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
    rw [phiCGJLList_def, extractPhi_def, preExtract_some hp1, preExtract_none hp2]
    dsimp only; rw [iterExtract_none hi]; dsimp only
    rw [List.append_nil, List.mergeSort_eq_self (· ≥ ·) (by decide)]
    rw [insertDelta_cons, insertStep_eq_noSort hs, insertDelta_nil]; decide
  have r15 := verify_table_row (l := [6, 5, 3, 2]) (a := [8, 5, 3])
    (b := [9, 7]) (m := [9, 7]) (s := [9, 7])
    (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) rfl (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide)
    (by decide) hPhi15 (by decide) (by decide) (by decide)
  exact ⟨r11, r12, ⟨h13.1, h13.2.2⟩, r14, r15⟩

/-- Verification of Section 3.2 table (`sec:table`): verifies all 15 rows of `D_{1,1}(16)`
through `φ`, `Φ`, `ψ⁻¹`, and `G = F`, together with membership in `strictFiberE 16 1 1` and
`strictFiberR 16 1 1`. -/
theorem verification_table_16 :
    (let p := ofPosList 16 [15, 1] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [3, 2, 2, 2, 2, 2, 2, 1] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [3, 2, 2, 2, 2, 2, 2, 1] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ∧
        sortedParts (F p) = [8, 4, 3, 1] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [13, 3] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [4, 3, 2, 2, 2, 2, 1] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [7, 2, 2, 2, 2, 1] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [7, 1, 1, 1, 1, 1, 1, 1, 1, 1] ∧
        sortedParts (F p) = [8, 7, 1] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [12, 3, 1] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [5, 3, 2, 2, 2, 2] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [5, 3, 2, 2, 2, 2] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [5, 3, 1, 1, 1, 1, 1, 1, 1, 1] ∧
        sortedParts (F p) = [8, 5, 3] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [11, 5] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [4, 4, 3, 2, 2, 1] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [11, 2, 2, 1] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [11, 1, 1, 1, 1, 1] ∧
        sortedParts (F p) = [11, 4, 1] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [11, 3, 2] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [6, 3, 2, 2, 2, 1] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [6, 3, 2, 2, 2, 1] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [3, 3, 3, 1, 1, 1, 1, 1, 1, 1] ∧
        sortedParts (F p) = [6, 4, 3, 2, 1] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [10, 5, 1] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [5, 4, 3, 2, 2] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [9, 3, 2, 2] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [9, 3, 1, 1, 1, 1] ∧
        sortedParts (F p) = [9, 4, 3] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [9, 7] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [4, 4, 4, 3, 1] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [15, 1] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [15, 1] ∧
        sortedParts (F p) = [15, 1] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [9, 5, 2] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [6, 4, 3, 2, 1] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [10, 3, 2, 1] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [5, 5, 3, 1, 1, 1] ∧
        sortedParts (F p) = [10, 3, 2, 1] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [9, 4, 2, 1] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [7, 4, 2, 2, 1] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [7, 6, 2, 1] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [7, 3, 3, 1, 1, 1] ∧
        sortedParts (F p) = [7, 6, 2, 1] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [8, 7, 1] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [5, 4, 4, 3] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [13, 3] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [13, 3] ∧
        sortedParts (F p) = [13, 3] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [8, 5, 3] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [6, 5, 3, 2] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [6, 5, 3, 2] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [5, 3, 3, 3, 1, 1] ∧
        sortedParts (F p) = [6, 5, 3, 2] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [8, 4, 3, 1] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [7, 5, 2, 2] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [7, 5, 2, 2] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [7, 5, 1, 1, 1, 1] ∧
        sortedParts (F p) = [7, 5, 4] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [7, 6, 2, 1] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [7, 4, 4, 1] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [11, 5] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [11, 5] ∧
        sortedParts (F p) = [11, 5] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [7, 5, 4] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [6, 6, 3, 1] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [6, 6, 3, 1] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [3, 3, 3, 3, 3, 1] ∧
        sortedParts (F p) = [12, 3, 1] ∧ F p ∈ strictFiberR 16 1 1) ∧
    (let p := ofPosList 16 [6, 5, 3, 2] (by decide) rfl;
      p ∈ strictFiberE 16 1 1 ∧ ∃ (hp : p ∈ Nat.Partition.distincts 16)
        (hα : (phiEquiv 16 ⟨p, hp⟩).1 ∈ A1 16) (hβ : (PhiEquiv 16 ⟨_, hα⟩).1 ∈ A2 16),
        sortedParts (phiEquiv 16 ⟨p, hp⟩).1 = [8, 5, 3] ∧
        sortedParts (PhiEquiv 16 ⟨_, hα⟩).1 = [9, 7] ∧
        sortedParts (psiInvEquiv 16 ⟨_, hβ⟩).1 = [9, 7] ∧
        sortedParts (F p) = [9, 7] ∧ F p ∈ strictFiberR 16 1 1) :=
  ⟨verification_table_16_part1.1, verification_table_16_part1.2.1,
    verification_table_16_part1.2.2.1, verification_table_16_part1.2.2.2.1,
    verification_table_16_part1.2.2.2.2, verification_table_16_part2.1,
    verification_table_16_part2.2.1, verification_table_16_part2.2.2.1,
    verification_table_16_part2.2.2.2.1, verification_table_16_part2.2.2.2.2,
    verification_table_16_part3.1, verification_table_16_part3.2.1,
    verification_table_16_part3.2.2.1, verification_table_16_part3.2.2.2.1,
    verification_table_16_part3.2.2.2.2⟩

/-- Exhaustiveness and cardinality check (`sec:table`): `D_{1,1}(16)` and `D'_{1,1}(16)` both
have cardinality `15`, and `p ∈ strictFiberE 16 1 1` iff `sortedParts p` is one of the `15`
tabulated strict partitions. -/
theorem card_strictFiberE_16_1_1 :
    (strictFiberE 16 1 1).card = 15 ∧ (strictFiberR 16 1 1).card = 15 ∧
      ∀ p : (16 : ℕ).Partition, p ∈ strictFiberE 16 1 1 ↔
        sortedParts p ∈
          [[15, 1], [13, 3], [12, 3, 1], [11, 5], [11, 3, 2],
           [10, 5, 1], [9, 7], [9, 5, 2], [9, 4, 2, 1], [8, 7, 1],
           [8, 5, 3], [8, 4, 3, 1], [7, 6, 2, 1], [7, 5, 4], [6, 5, 3, 2]] := by
  have row_mem : ∀ {l : List ℕ} {hpos : ∀ x ∈ l, 0 < x} {hsum : l.sum = 16},
      ofPosList 16 l hpos hsum ∈ strictFiberE 16 1 1 → l.Pairwise (· ≥ ·) →
      ∃ p ∈ strictFiberE 16 1 1, sortedParts p = l := fun hp hl ↦
    ⟨_, hp, sortedParts_ofPosList (List.sortedGE_iff_pairwise.mpr hl) _ _⟩
  have hall_mem : ∀ l ∈ table16Inputs, ∃ p ∈ strictFiberE 16 1 1, sortedParts p = l := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact row_mem verification_table_16_part1.1.1 (by decide)
    rcases List.mem_cons.mp hl with rfl | hl
    · exact row_mem verification_table_16_part1.2.1.1 (by decide)
    rcases List.mem_cons.mp hl with rfl | hl
    · exact row_mem verification_table_16_part1.2.2.1.1 (by decide)
    rcases List.mem_cons.mp hl with rfl | hl
    · exact row_mem verification_table_16_part1.2.2.2.1.1 (by decide)
    rcases List.mem_cons.mp hl with rfl | hl
    · exact row_mem verification_table_16_part1.2.2.2.2.1 (by decide)
    rcases List.mem_cons.mp hl with rfl | hl
    · exact row_mem verification_table_16_part2.1.1 (by decide)
    rcases List.mem_cons.mp hl with rfl | hl
    · exact row_mem verification_table_16_part2.2.1.1 (by decide)
    rcases List.mem_cons.mp hl with rfl | hl
    · exact row_mem verification_table_16_part2.2.2.1.1 (by decide)
    rcases List.mem_cons.mp hl with rfl | hl
    · exact row_mem verification_table_16_part2.2.2.2.1.1 (by decide)
    rcases List.mem_cons.mp hl with rfl | hl
    · exact row_mem verification_table_16_part2.2.2.2.2.1 (by decide)
    rcases List.mem_cons.mp hl with rfl | hl
    · exact row_mem verification_table_16_part3.1.1 (by decide)
    rcases List.mem_cons.mp hl with rfl | hl
    · exact row_mem verification_table_16_part3.2.1.1 (by decide)
    rcases List.mem_cons.mp hl with rfl | hl
    · exact row_mem verification_table_16_part3.2.2.1.1 (by decide)
    rcases List.mem_cons.mp hl with rfl | hl
    · exact row_mem verification_table_16_part3.2.2.2.1.1 (by decide)
    rcases List.mem_cons.mp hl with rfl | hl
    · exact row_mem verification_table_16_part3.2.2.2.2.1 (by decide)
    · simp at hl
  have hiff : ∀ p : (16 : ℕ).Partition,
      p ∈ strictFiberE 16 1 1 ↔ sortedParts p ∈ table16Inputs := by
    intro p
    constructor
    · intro hp
      rcases mem_strictFiberE.mp hp with ⟨hdist, he1, he3⟩
      have hgt := mem_distincts_iff_sortedGT.mp hdist
      have hsum := sum_sortedParts p
      have hbd : ∀ x ∈ sortedParts p, 0 < x ∧ x ≤ 16 := fun x hx ↦
        ⟨pos_of_mem_sortedParts hx, hsum ▸ List.le_sum_of_mem hx⟩
      have hmem := mem_strictPartLists 16 16 (sortedParts p) hgt hbd hsum
      rw [← List.mem_reverse, ← table16Inputs_eq_filter, List.mem_filter]
      exact ⟨hmem, by simp [← e1_def, ← e3_def, he1, he3]⟩
    · intro hm
      rcases hall_mem (sortedParts p) hm with ⟨q, hq, hsq⟩
      rwa [sortedParts_injective hsq.symm]
  have himg : (strictFiberE 16 1 1).image sortedParts = table16Inputs.toFinset := by
    ext l
    simp only [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact (hiff p).mp hp
    · intro hl; rcases hall_mem l hl with ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
  have hcardE : (strictFiberE 16 1 1).card = 15 := by
    have hinj : Set.InjOn sortedParts (strictFiberE 16 1 1 : Set (16 : ℕ).Partition) :=
      fun _ _ _ _ h ↦ sortedParts_injective h
    have hnodup : table16Inputs.Nodup := by decide
    have hlen : table16Inputs.length = 15 := rfl
    rw [← Finset.card_image_of_injOn hinj, himg, List.toFinset_card_of_nodup hnodup, hlen]
  have hcardR : (strictFiberR 16 1 1).card = 15 := by
    rw [← berkovich_uncu_card 16 1 1, hcardE]
  exact ⟨hcardE, hcardR, hiff⟩

end Papers.arxiv_2608_05142
