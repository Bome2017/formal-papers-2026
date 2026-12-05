module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Testart, "On minimal
   pattern-containing inversion sequences", arXiv:2602.12130, https://arxiv.org/abs/2602.12130.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12130.ColouredTree
public import PaperLib.Combinatorics.Analytic.ImplicitTreeSeries
public import PaperLib.Combinatorics.Analytic.CompositionalEgf
public import PaperLib.Analysis.SpecialFunctions.TangentSeries
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Bivariate Generating Function for Increasing Coloured Trees and Poupard's Formula

This module formalizes the bivariate mixed exponential/ordinary generating function `B(x, y)` of
increasing coloured trees `IncreasingColouredTree n m` (`\mathcal{B}_{n,m}`), Theorem 11
(partial differential equation for `B(x, y)`), the fast polynomial recurrence computing all 64
entries of Table 1 and the row sums OEIS A393524, and the
Poupard (1989) tangent-series remark from Section 5.1 (`main.tex` lines 579–629) of
Benjamin Testart, *On minimal pattern-containing inversion sequences* (`arXiv:2602.12130`).
All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `colouredTreeRowPoly`, `colouredTreeBivEGF`: row polynomials in `Polynomial ℚ` and bivariate
  mixed EGF `B(x, y) ∈ (Polynomial ℚ)⟦X⟧`.
- `colouredTreeRowPoly_succ`, `coloured_tree_egf_pde`: root-deletion set-partition recurrence
  and Theorem 11 (`d⁄dX B = (y + 1) * exp(B) - B - 1`, `B(0, y) = 0`).
- `card_colouredInvSeq_eq_coeff_egf`, `beListTable`, `bRec`, `eRec`,
  `colouredTreeRowPoly_eq_map_bRec`, `table_coloured_inv`, `a393524_sums`: Table 1
  (`|\mathcal{A}_{n,m}|` for `n, m ∈ [0, 7]`) and row sums for `m ∈ [0, 4]`.
- `poupardTreeEGF`, `poupardTreeEGF_ode`, `hasSum_poupardTreeEGF`,
  `hasFPowerSeriesOnBall_sqrt_two_tan`, `poupardTreeEGF_eq_maclaurin_sqrt_two_tan`:
  maximal-length EGF `√2 * tan(x / √2)` (Poupard 1989).

## Source correspondence

- `main.tex` (Section 5.1, lines 579–629):
  - Line 579: `colouredTreeRowPoly`, `colouredTreeBivEGF`, `constantCoeff_colouredTreeBivEGF`.
  - Lines 580–592: `colouredTreeRowPoly_succ`, `coloured_tree_egf_pde`.
  - Lines 594–620: `card_colouredInvSeq_eq_coeff_egf`,
    `beListTable`, `bRec`, `eRec`, `colouredTreeRowPoly_eq_map_bRec`, `table_coloured_inv`,
    `a393524_sums`.
  - Lines 626–628 (`\cite{Poupard_1989}`): `poupardTreeEGF`, `poupardTreeEGF_ode`,
    `hasSum_poupardTreeEGF`, `hasFPowerSeriesOnBall_sqrt_two_tan`,
    `poupardTreeEGF_eq_maclaurin_sqrt_two_tan`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12130

open scoped Finset PowerSeries Topology NNReal

/-! ### Bivariate Mixed EGF `B(x, y)` -/

/-- `IncreasingColouredTree 0 m` is empty because `pos_n : 0 < 0` is impossible. -/
theorem isEmpty_increasingColouredTree_zero_left (m : ℕ) : IsEmpty (IncreasingColouredTree 0 m) :=
  ⟨fun τ ↦ absurd τ.pos_n (lt_irrefl 0)⟩

/-- `IncreasingColouredTree n 0` is empty because `pos_m : 0 < 0` is impossible. -/
theorem isEmpty_increasingColouredTree_zero_right (n : ℕ) : IsEmpty (IncreasingColouredTree n 0) :=
  ⟨fun τ ↦ absurd τ.pos_m (lt_irrefl 0)⟩

/-- Cardinality of `IncreasingColouredTree 0 m` is `0`. -/
@[simp] theorem card_increasingColouredTree_zero_left (m : ℕ) :
    Fintype.card (IncreasingColouredTree 0 m) = 0 :=
  @Fintype.card_eq_zero _ _ (isEmpty_increasingColouredTree_zero_left m)

/-- Cardinality of `IncreasingColouredTree n 0` is `0`. -/
@[simp] theorem card_increasingColouredTree_zero_right (n : ℕ) :
    Fintype.card (IncreasingColouredTree n 0) = 0 :=
  @Fintype.card_eq_zero _ _ (isEmpty_increasingColouredTree_zero_right n)

/-- The `n`-th row polynomial `∑ m, |B_{n,m}| y^m` in `Polynomial ℚ`. -/
noncomputable def colouredTreeRowPoly (n : ℕ) : Polynomial ℚ :=
  ∑ m ∈ Finset.range (n + 1), (Fintype.card (IncreasingColouredTree n m) : ℚ) • Polynomial.X ^ m

/-- Definitional unfolding of `colouredTreeRowPoly`. -/
theorem colouredTreeRowPoly_def (n : ℕ) :
    colouredTreeRowPoly n = ∑ m ∈ Finset.range (n + 1),
      (Fintype.card (IncreasingColouredTree n m) : ℚ) • Polynomial.X ^ m := by rfl

private lemma coeff_sum_poly {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (g : ι → Polynomial R) (k : ℕ) : (∑ x ∈ s, g x).coeff k = ∑ x ∈ s, (g x).coeff k :=
  map_sum (Polynomial.lcoeff R k) g s

/-- The `m`-th coefficient of `colouredTreeRowPoly n` is
`(Fintype.card (IncreasingColouredTree n m) : ℚ)` for all `n, m : ℕ`. -/
@[simp] theorem coeff_colouredTreeRowPoly (n m : ℕ) :
    (colouredTreeRowPoly n).coeff m = (Fintype.card (IncreasingColouredTree n m) : ℚ) := by
  rw [colouredTreeRowPoly_def, coeff_sum_poly]
  simp_rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul, mul_ite, mul_one,
    mul_zero, eq_comm (a := m)]
  rw [Finset.sum_ite_eq']; split_ifs with hm
  · rfl
  · have hlt : n < m := by rw [Finset.mem_range, not_lt] at hm; omega
    rw [@Fintype.card_eq_zero _ _ (isEmpty_increasingColouredTree_of_lt hlt), Nat.cast_zero]

/-- The `0`-th row polynomial `colouredTreeRowPoly 0` is `0`. -/
@[simp] theorem colouredTreeRowPoly_zero : colouredTreeRowPoly 0 = 0 := by ext m; simp

/-- Every row polynomial has constant term `0`. -/
theorem coeff_colouredTreeRowPoly_zero (n : ℕ) : (colouredTreeRowPoly n).coeff 0 = 0 := by simp

/-- The bivariate mixed generating function `B(x, y) = ∑_{n,m ≥ 1} (|B_{n,m}| / n!) x^n y^m`,
represented as an exponential generating series over `Polynomial ℚ`. -/
noncomputable def colouredTreeBivEGF : (Polynomial ℚ)⟦X⟧ := PowerSeries.egf colouredTreeRowPoly

/-- Definitional unfolding of `colouredTreeBivEGF`. -/
theorem colouredTreeBivEGF_def : colouredTreeBivEGF = PowerSeries.egf colouredTreeRowPoly := by rfl

/-- The `n`-th `x`-coefficient of `colouredTreeBivEGF` is `(1 / n!) * colouredTreeRowPoly n`. -/
@[simp] theorem coeff_colouredTreeBivEGF (n : ℕ) :
    PowerSeries.coeff n colouredTreeBivEGF =
      algebraMap ℚ (Polynomial ℚ) (1 / n.factorial) * colouredTreeRowPoly n := by
  rw [colouredTreeBivEGF_def, PowerSeries.coeff_egf]

/-- Initial condition `B(0, y) = 0`. -/
@[simp] theorem constantCoeff_colouredTreeBivEGF :
    PowerSeries.constantCoeff colouredTreeBivEGF = 0 := by
  rw [colouredTreeBivEGF_def, PowerSeries.constantCoeff_egf, colouredTreeRowPoly_zero]

/-! ### Root-Deletion Decomposition and Theorem 11 -/

private def prevFin {n : ℕ} (w : Fin (n + 1)) (hw : w ≠ 0) : Fin n :=
  ⟨w.1 - 1, by have := w.2; have : w.1 ≠ 0 := fun h ↦ hw (Fin.ext h); omega⟩

private lemma succ_prevFin {n : ℕ} (w : Fin (n + 1)) (hw : w ≠ 0) : (prevFin w hw).succ = w := by
  ext; simp only [Fin.val_succ, prevFin]; have : w.1 ≠ 0 := fun h ↦ hw (Fin.ext h); omega

private lemma prevFin_lt_of_lt_succ {n : ℕ} {w : Fin (n + 1)} (hw : w ≠ 0) {i : Fin n}
    (hlt : w < i.succ) : prevFin w hw < i := by
  rw [Fin.lt_def] at hlt ⊢; simp only [prevFin, Fin.val_succ] at hlt ⊢
  have : w.1 ≠ 0 := fun h ↦ hw (Fin.ext h); omega

private def rootAncestor {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ w : Fin (n + 1), w ≠ 0 → p w < w) (i : Fin n) : Fin n :=
  if h0 : p i.succ = 0 then i else rootAncestor p hp (prevFin (p i.succ) h0)
termination_by i.1
decreasing_by exact prevFin_lt_of_lt_succ h0 (hp i.succ (Fin.succ_ne_zero i))

private lemma rootAncestor_congr {n : ℕ} {p₁ p₂ : Fin (n + 1) → Fin (n + 1)}
    (hp₁ : ∀ w : Fin (n + 1), w ≠ 0 → p₁ w < w) (hp₂ : ∀ w : Fin (n + 1), w ≠ 0 → p₂ w < w)
    (h : p₁ = p₂) (i : Fin n) :
    rootAncestor p₁ hp₁ i = rootAncestor p₂ hp₂ i := by subst h; rfl

private lemma rootAncestor_le {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ w : Fin (n + 1), w ≠ 0 → p w < w) (i : Fin n) : rootAncestor p hp i ≤ i := by
  induction hk : i.1 using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    rw [rootAncestor]; split_ifs with h0
    · exact le_rfl
    · have hlt := prevFin_lt_of_lt_succ h0 (hp i.succ (Fin.succ_ne_zero i))
      exact (ih _ (hk ▸ hlt) _ rfl).trans hlt.le

private lemma rootAncestor_eq_self_of_eq_zero {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ w : Fin (n + 1), w ≠ 0 → p w < w) {i : Fin n} (h0 : p i.succ = 0) :
    rootAncestor p hp i = i := by rw [rootAncestor]; split_ifs with h1 <;> [rfl; exact absurd h0 h1]

private lemma parent_rootAncestor_succ {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ w : Fin (n + 1), w ≠ 0 → p w < w) (i : Fin n) :
    p (rootAncestor p hp i).succ = 0 := by
  induction hk : i.1 using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    rw [rootAncestor]; split_ifs with h0
    · exact h0
    · exact ih _ (hk ▸ prevFin_lt_of_lt_succ h0 (hp i.succ (Fin.succ_ne_zero i))) _ rfl

private lemma rootAncestor_eq_of_parent_eq_succ {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ w : Fin (n + 1), w ≠ 0 → p w < w) {i j : Fin n} (h : p i.succ = j.succ) :
    rootAncestor p hp i = rootAncestor p hp j := by
  conv_lhs => rw [rootAncestor]
  split_ifs with h0
  · exact absurd (h.symm.trans h0) (Fin.succ_ne_zero j)
  · exact congrArg (rootAncestor p hp) (Fin.succ_injective n ((succ_prevFin _ h0).trans h))

private def decompSetoid {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ w : Fin (n + 1), w ≠ 0 → p w < w) : Setoid (Fin n) := Setoid.ker (rootAncestor p hp)

private instance instDecidableRelDecompSetoid {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ w : Fin (n + 1), w ≠ 0 → p w < w) : DecidableRel (decompSetoid p hp).r :=
  fun a b ↦ inferInstanceAs (Decidable (rootAncestor p hp a = rootAncestor p hp b))

private def decompPart {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ w : Fin (n + 1), w ≠ 0 → p w < w) : Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofSetoid (decompSetoid p hp)

private lemma mem_decompPart_part_iff {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ w : Fin (n + 1), w ≠ 0 → p w < w) (a b : Fin n) :
    b ∈ (decompPart p hp).part a ↔ rootAncestor p hp a = rootAncestor p hp b :=
  Finpartition.mem_part_ofSetoid_iff_rel (s := decompSetoid p hp) (a := a) (b := b)

private lemma orderIsoOfFin_zero_eq_min' {n : ℕ} {C : Finset (Fin n)} (hC : C.Nonempty) :
    (C.orderIsoOfFin rfl ⟨0, hC.card_pos⟩).1 = C.min' hC := by
  let e := C.orderIsoOfFin rfl
  refine le_antisymm (Finset.le_min' C hC _ fun x hx ↦ ?_) (Finset.min'_le C _ (e _).2)
  have hm := e.monotone (show (⟨0, hC.card_pos⟩ : Fin C.card) ≤ e.symm ⟨x, hx⟩ from
    Fin.le_def.mpr (Nat.zero_le _))
  rwa [e.apply_symm_apply] at hm

private lemma decompPart_eq_min'_of_mem {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ w : Fin (n + 1), w ≠ 0 → p w < w)
    {C : Finset (Fin n)} (hC : C ∈ (decompPart p hp).parts) {i : Fin n} (hi : i ∈ C) :
    rootAncestor p hp i = C.min' ((decompPart p hp).nonempty_of_mem_parts hC) := by
  let P := decompPart p hp; have hCne := P.nonempty_of_mem_parts hC
  have hpart_C : P.part i = C := P.part_eq_of_mem hC hi
  have ha_C : rootAncestor p hp i ∈ C := hpart_C ▸ (mem_decompPart_part_iff p hp i _).mpr
    (rootAncestor_eq_self_of_eq_zero p hp (parent_rootAncestor_succ p hp i)).symm
  refine le_antisymm (Finset.le_min' C hCne _ fun x hx ↦ ?_) (Finset.min'_le C _ ha_C)
  rw [(mem_decompPart_part_iff p hp i x).mp (hpart_C ▸ hx)]; exact rootAncestor_le p hp x

private structure TreeDecompData (n m : ℕ) : Type where
  rootColour : SeqColour
  part : Finpartition (Finset.univ : Finset (Fin n))
  red_parts : rootColour = .red → 2 ≤ part.parts.card
  subtrees : ∀ C : part.parts, Σ k : Fin (C.1.card + 1), IncreasingColouredTree C.1.card k.1
  blue_sum : (if rootColour = .blue then 1 else 0) + ∑ C : part.parts, (subtrees C).1.1 = m

private lemma treeDecompData_ext {n m : ℕ} {d₁ d₂ : TreeDecompData n m}
    (hcol : d₁.rootColour = d₂.rootColour) (hpart : d₁.part = d₂.part)
    (hsub : ∀ (C : Finset (Fin n)) (h₁ : C ∈ d₁.part.parts) (h₂ : C ∈ d₂.part.parts),
      (d₁.subtrees ⟨C, h₁⟩).1.1 = (d₂.subtrees ⟨C, h₂⟩).1.1 ∧
      (d₁.subtrees ⟨C, h₁⟩).2.tree = (d₂.subtrees ⟨C, h₂⟩).2.tree ∧
      (d₁.subtrees ⟨C, h₁⟩).2.colour = (d₂.subtrees ⟨C, h₂⟩).2.colour) : d₁ = d₂ := by
  rcases d₁ with ⟨c₁, P₁, r₁, s₁, b₁⟩; rcases d₂ with ⟨c₂, P₂, r₂, s₂, b₂⟩
  dsimp only at hcol hpart; subst hcol hpart; congr 1; funext ⟨C, hC⟩
  obtain ⟨hk, htree, hcol⟩ := hsub C hC hC; dsimp only at hk htree hcol
  rcases h1 : s₁ ⟨C, hC⟩ with ⟨k₁, t₁⟩; rcases h2 : s₂ ⟨C, hC⟩ with ⟨k₂, t₂⟩
  rw [h1, h2] at hk htree hcol; dsimp only at hk htree hcol
  obtain rfl : k₁ = k₂ := Fin.ext hk
  exact Sigma.ext rfl (heq_of_eq (IncreasingColouredTree.ext htree hcol))

private noncomputable instance instFintypeTreeDecompData (n m : ℕ) :
    Fintype (TreeDecompData n m) := by
  classical
  let T := {x : Σ (c : SeqColour) (P : Finpartition (Finset.univ : Finset (Fin n))),
      ∀ C : P.parts, Σ k : Fin (C.1.card + 1), IncreasingColouredTree C.1.card k.1 //
    (x.1 = .red → 2 ≤ x.2.1.parts.card) ∧
    (if x.1 = .blue then 1 else 0) + ∑ C : x.2.1.parts, (x.2.2 C).1.1 = m}
  exact Fintype.ofEquiv T
    { toFun := fun ⟨⟨c, P, s⟩, hr, hb⟩ ↦ ⟨c, P, hr, s, hb⟩
      invFun := fun d ↦ ⟨⟨d.rootColour, d.part, d.subtrees⟩, d.red_parts, d.blue_sum⟩
      left_inv := fun ⟨⟨_, _, _⟩, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }

private lemma card_blue_add_card_red_univ {n : ℕ} (c : Fin n → SeqColour) :
    (Finset.univ.filter fun v ↦ c v = .blue).card +
      (Finset.univ.filter fun v ↦ c v = .red).card = n := by
  simp_rw [Finset.card_filter, ← Finset.sum_add_distrib]
  simp [show ∀ v : Fin n, (if c v = .blue then 1 else 0) + (if c v = .red then 1 else 0) = 1
    from fun v ↦ by cases c v <;> decide]

private lemma card_filter_blue_succ_split {n : ℕ} (col : Fin (n + 1) → SeqColour) :
    (Finset.univ.filter fun w : Fin (n + 1) ↦ col w = .blue).card =
      (if col 0 = .blue then 1 else 0) +
        (Finset.univ.filter fun i : Fin n ↦ col i.succ = .blue).card := by
  simp_rw [Finset.card_filter, Fin.sum_univ_succ]

private lemma card_filter_eq_sum_part_orderIso {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (q : Fin n → Prop) [DecidablePred q] :
    (Finset.univ.filter q).card = ∑ C : P.parts,
      (Finset.univ.filter fun v : Fin C.1.card ↦ q ((C.1.orderIsoOfFin rfl v).1)).card := by
  have hbi : Finset.univ.filter q = P.parts.biUnion fun C ↦ C.filter q := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hi ↦ ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i),
      P.mem_part (Finset.mem_univ i), hi⟩, fun ⟨_, _, _, hi⟩ ↦ hi⟩
  have hdisj : (P.parts : Set (Finset (Fin n))).PairwiseDisjoint fun C ↦ C.filter q :=
    fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
  rw [hbi, Finset.card_biUnion hdisj, ← Finset.sum_coe_sort P.parts]
  refine Finset.sum_congr rfl fun ⟨C, hC⟩ _ ↦ Finset.card_bij
    (fun i hi ↦ (C.orderIsoOfFin rfl).symm ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ _, ?_⟩
    rw [congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi.1⟩)]; exact hi.2
  · intro _ _ _ _ h
    simpa [(C.orderIsoOfFin rfl).apply_symm_apply] using
      congrArg (fun v ↦ (C.orderIsoOfFin rfl v).1) h
  · intro v hv; rw [Finset.mem_filter] at hv
    exact ⟨_, Finset.mem_filter.mpr ⟨(C.orderIsoOfFin rfl v).2, hv.2⟩,
      (C.orderIsoOfFin rfl).symm_apply_apply v⟩

private def subParent {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ w : Fin (n + 1), w ≠ 0 → p w < w) {C : Finset (Fin n)}
    (hC : C ∈ (decompPart p hp).parts) : Fin C.card → Fin C.card := fun v ↦
  let hCpos := ((decompPart p hp).nonempty_of_mem_parts hC).card_pos; let eC := C.orderIsoOfFin rfl
  if v = ⟨0, hCpos⟩ then ⟨0, hCpos⟩
  else if h0 : p (eC v).1.succ = 0 then ⟨0, hCpos⟩
  else if hj : prevFin (p (eC v).1.succ) h0 ∈ C then eC.symm ⟨_, hj⟩ else ⟨0, hCpos⟩

private lemma subParent_mem_and_eq {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ w : Fin (n + 1), w ≠ 0 → p w < w) {C : Finset (Fin n)}
    (hC : C ∈ (decompPart p hp).parts) {v : Fin C.card}
    (hv : v ≠ ⟨0, ((decompPart p hp).nonempty_of_mem_parts hC).card_pos⟩) :
    let eC := C.orderIsoOfFin rfl
    p (eC v).1.succ ≠ 0 ∧ ∃ j : Fin n, ∃ hj : j ∈ C, p (eC v).1.succ = j.succ ∧
      j < (eC v).1 ∧ subParent p hp hC v = eC.symm ⟨j, hj⟩ := by
  let P := decompPart p hp; have hCne := P.nonempty_of_mem_parts hC; let eC := C.orderIsoOfFin rfl
  have hne_min : (eC v).1 ≠ C.min' hCne := fun heq ↦
    hv (eC.injective (Subtype.ext (heq.trans (orderIsoOfFin_zero_eq_min' hCne).symm)))
  have hp_ne0 : p (eC v).1.succ ≠ 0 := fun h0 ↦ hne_min
    ((rootAncestor_eq_self_of_eq_zero p hp h0).symm.trans
      (decompPart_eq_min'_of_mem p hp hC (eC v).2))
  let j : Fin n := prevFin (p (eC v).1.succ) hp_ne0
  have hj_succ : p (eC v).1.succ = j.succ := (succ_prevFin _ hp_ne0).symm
  have hj_mem : j ∈ C := by
    rw [← P.part_eq_of_mem hC (eC v).2]
    exact (mem_decompPart_part_iff p hp (eC v).1 j).mpr
      (rootAncestor_eq_of_parent_eq_succ p hp hj_succ)
  refine ⟨hp_ne0, j, hj_mem, hj_succ,
    prevFin_lt_of_lt_succ hp_ne0 (hp _ (Fin.succ_ne_zero _)), ?_⟩
  dsimp only [subParent]; split_ifs <;> first | exact absurd ‹_› hv | rfl

private lemma subParent_zero {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ w : Fin (n + 1), w ≠ 0 → p w < w) {C : Finset (Fin n)}
    (hC : C ∈ (decompPart p hp).parts) :
    subParent p hp hC ⟨0, ((decompPart p hp).nonempty_of_mem_parts hC).card_pos⟩ =
      ⟨0, ((decompPart p hp).nonempty_of_mem_parts hC).card_pos⟩ := by simp [subParent]

private lemma subParent_lt {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ w : Fin (n + 1), w ≠ 0 → p w < w) {C : Finset (Fin n)}
    (hC : C ∈ (decompPart p hp).parts) {v : Fin C.card}
    (hv : v ≠ ⟨0, ((decompPart p hp).nonempty_of_mem_parts hC).card_pos⟩) :
    subParent p hp hC v < v := by
  obtain ⟨_, j, hj, _, hlt, heq⟩ := subParent_mem_and_eq p hp hC hv
  rwa [heq, ← (C.orderIsoOfFin rfl).lt_iff_lt, (C.orderIsoOfFin rfl).apply_symm_apply]

private lemma subParent_succ {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ w : Fin (n + 1), w ≠ 0 → p w < w) {C : Finset (Fin n)}
    (hC : C ∈ (decompPart p hp).parts) {v : Fin C.card}
    (hv : v ≠ ⟨0, ((decompPart p hp).nonempty_of_mem_parts hC).card_pos⟩) :
    p ((C.orderIsoOfFin rfl v).1).succ = ((C.orderIsoOfFin rfl (subParent p hp hC v)).1).succ := by
  obtain ⟨_, j, hj, hsucc, _, heq⟩ := subParent_mem_and_eq p hp hC hv; rw [heq, hsucc]
  exact congrArg Fin.succ
    (congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)).symm

private noncomputable def treeToDecomp {n m : ℕ} (τ : IncreasingColouredTree (n + 1) m) :
    TreeDecompData n m := by
  let p := τ.isIncreasing.isTree.rootParent 0
  have hp_lt : ∀ w : Fin (n + 1), w ≠ 0 → p w < w := fun _ hw ↦ τ.isIncreasing.rootParent_lt hw
  let P := decompPart p hp_lt
  have hpart_children : P.parts.card = (childrenFinset τ.tree 0).card := by
    let roots : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ p r.succ = 0
    have himg_P : P.parts = roots.image P.part := by
      ext C; simp only [Finset.mem_image, roots, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hC ↦ ?_, fun ⟨r, _, hr⟩ ↦ hr ▸ P.part_mem.mpr (Finset.mem_univ r)⟩
      let r := C.min' (P.nonempty_of_mem_parts hC)
      have hr_mem : r ∈ C := Finset.min'_mem C (P.nonempty_of_mem_parts hC)
      have hr_eq : r = rootAncestor p hp_lt r := (decompPart_eq_min'_of_mem p hp_lt hC hr_mem).symm
      refine ⟨r, ?_, P.part_eq_of_mem hC hr_mem⟩
      rw [hr_eq]; exact parent_rootAncestor_succ p hp_lt r
    have hinj_P : Set.InjOn P.part (roots : Set (Fin n)) := fun r₁ hr₁ r₂ hr₂ hpeq ↦ by
      simp only [Finset.mem_coe, roots, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      have hrel :=
        (mem_decompPart_part_iff p hp_lt r₂ r₁).mp (hpeq ▸ P.mem_part (Finset.mem_univ r₁))
      rwa [rootAncestor_eq_self_of_eq_zero p hp_lt hr₁,
        rootAncestor_eq_self_of_eq_zero p hp_lt hr₂, eq_comm] at hrel
    have hch0 : childrenFinset τ.tree 0 = roots.image Fin.succ := by
      rw [children_eq_parent_preimage τ.isIncreasing τ.isIncreasing.isTree 0]
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, roots]
      exact ⟨fun ⟨hw0, hpw⟩ ↦ ⟨prevFin w hw0, by rwa [succ_prevFin w hw0], succ_prevFin w hw0⟩,
        fun ⟨r, hr, h⟩ ↦ h ▸ ⟨Fin.succ_ne_zero r, hr⟩⟩
    rw [himg_P, Finset.card_image_of_injOn hinj_P, hch0,
      Finset.card_image_of_injective _ (Fin.succ_injective n)]
  let mkSubtree : ∀ C : P.parts,
      Σ k : Fin (C.1.card + 1), IncreasingColouredTree C.1.card k.1 := fun ⟨C, hC⟩ ↦ by
    have hCne := P.nonempty_of_mem_parts hC; have hCpos := hCne.card_pos
    let eC := C.orderIsoOfFin rfl; let pC := subParent p hp_lt hC
    have hpC0 : pC ⟨0, hCpos⟩ = ⟨0, hCpos⟩ := subParent_zero p hp_lt hC
    have hpC_lt : ∀ v, v ≠ ⟨0, hCpos⟩ → pC v < v := fun _ hv ↦ subParent_lt p hp_lt hC hv
    let TC := SimpleGraph.graphOfParentMap pC
    have hTC := isIncreasingTree_graphOfParentMap hCpos pC hpC0 hpC_lt
    let colC : Fin C.card → SeqColour := fun v ↦ τ.colour (eC v).1.succ
    let kC : ℕ := (Finset.univ.filter fun v : Fin C.card ↦ colC v = .blue).card
    have hch_bij (v : Fin C.card) :
        (childrenFinset TC v).card = (childrenFinset τ.tree (eC v).1.succ).card := by
      rw [children_eq_parent_preimage hTC hTC.isTree v,
        children_eq_parent_preimage τ.isIncreasing τ.isIncreasing.isTree (eC v).1.succ,
        rootParent_graphOfParentMap_of_lt hCpos pC hpC0 hpC_lt hTC.isTree]
      refine Finset.card_bij (fun w _ ↦ (eC w).1.succ) ?_ ?_ ?_
      · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        refine ⟨Fin.succ_ne_zero _, ?_⟩; change p (eC w).1.succ = (eC v).1.succ
        rw [subParent_succ p hp_lt hC hw.1]; exact congrArg (fun x ↦ (eC x).1.succ) hw.2
      · intro _ _ _ _ heq; exact eC.injective (Subtype.ext (Fin.succ_injective n heq))
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        let j := prevFin u hu.1; have hj_succ : j.succ = u := succ_prevFin u hu.1
        have hp_j : p j.succ = (eC v).1.succ := hj_succ.symm ▸ hu.2
        have hj_mem : j ∈ C := by
          rw [← P.part_eq_of_mem hC (eC v).2]
          exact (mem_decompPart_part_iff p hp_lt (eC v).1 j).mpr
            (rootAncestor_eq_of_parent_eq_succ p hp_lt hp_j).symm
        let w : Fin C.card := eC.symm ⟨j, hj_mem⟩
        have hw_eq : (eC w).1 = j := congrArg Subtype.val (eC.apply_symm_apply ⟨j, hj_mem⟩)
        have hw0 : w ≠ ⟨0, hCpos⟩ := fun hwz ↦ by
          have hlt := hp_lt j.succ (Fin.succ_ne_zero j)
          rw [hp_j, Fin.lt_def, Fin.val_succ, Fin.val_succ] at hlt
          have hmin : j = C.min' hCne := by rw [← hw_eq, hwz, orderIsoOfFin_zero_eq_min' hCne]
          have hle := Finset.min'_le C _ (eC v).2; rw [← hmin] at hle; omega
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw0, ?_⟩,
          (congrArg Fin.succ hw_eq).trans hj_succ⟩
        have hsucc_w := subParent_succ p hp_lt hC hw0; rw [hw_eq, hp_j] at hsucc_w
        exact eC.injective (Subtype.ext (Fin.succ_injective n hsucc_w.symm))
    have hred_C : ∀ v, colC v = .red → 2 ≤ (childrenFinset TC v).card :=
      fun v hv ↦ (hch_bij v).symm ▸ τ.red_children (eC v).1.succ hv
    have hlast_blue : colC ⟨C.card - 1, Nat.sub_lt hCpos zero_lt_one⟩ = .blue := by
      cases hc : colC ⟨C.card - 1, Nat.sub_lt hCpos zero_lt_one⟩
      · rfl
      · have h2 := hred_C _ hc
        rw [show childrenFinset TC ⟨C.card - 1, Nat.sub_lt hCpos zero_lt_one⟩ = ∅ from by
          ext w; simp only [mem_childrenFinset_iff, Finset.notMem_empty, iff_false, not_and]
          intro _ hlt; have hw : w.1 < C.card := w.2; change C.card - 1 < w.1 at hlt; omega,
          Finset.card_empty] at h2; omega
    have hkC_pos : 0 < kC :=
      Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_blue⟩⟩
    have hkC_le : kC ≤ C.card := by
      simpa [kC] using Finset.card_filter_le (Finset.univ : Finset (Fin C.card)) (colC · = .blue)
    exact ⟨⟨kC, Nat.lt_succ_of_le hkC_le⟩,
      { pos_n := hCpos, pos_m := hkC_pos, tree := TC, isIncreasing := hTC, colour := colC,
        blue_card := rfl,
        red_card := by dsimp only; exact Nat.eq_sub_of_add_eq' (card_blue_add_card_red_univ colC),
        red_children := hred_C }⟩
  refine ⟨τ.colour 0, P, fun hred ↦ hpart_children ▸ τ.red_children 0 hred, mkSubtree, ?_⟩
  have hτ := τ.blue_card
  rwa [card_filter_blue_succ_split τ.colour,
    card_filter_eq_sum_part_orderIso P (fun i ↦ τ.colour i.succ = .blue)] at hτ

private lemma decomp_subtree_colour_eq {n m : ℕ} (d : TreeDecompData n m)
    {C D : Finset (Fin n)} (hC : C ∈ d.part.parts) (hD : D ∈ d.part.parts) (h : D = C)
    (i : Fin n) (hiD : i ∈ D) (hiC : i ∈ C) :
    (d.subtrees ⟨D, hD⟩).2.colour ((D.orderIsoOfFin rfl).symm ⟨i, hiD⟩) =
      (d.subtrees ⟨C, hC⟩).2.colour ((C.orderIsoOfFin rfl).symm ⟨i, hiC⟩) := by subst h; rfl

private noncomputable def decompParent {n m : ℕ} (d : TreeDecompData n m) :
    Fin (n + 1) → Fin (n + 1) :=
  Fin.cases 0 fun i : Fin n ↦
    let C := d.part.part i; have hC : C ∈ d.part.parts := d.part.part_mem.mpr (Finset.mem_univ i)
    let τC := (d.subtrees ⟨C, hC⟩).2; let eC := C.orderIsoOfFin rfl
    let v := eC.symm ⟨i, d.part.mem_part (Finset.mem_univ i)⟩
    if v = ⟨0, τC.pos_n⟩ then 0
    else (eC (τC.isIncreasing.isTree.rootParent ⟨0, τC.pos_n⟩ v)).1.succ

private noncomputable def decompColour {n m : ℕ} (d : TreeDecompData n m) :
    Fin (n + 1) → SeqColour :=
  Fin.cases d.rootColour fun i : Fin n ↦
    let C := d.part.part i; have hC : C ∈ d.part.parts := d.part.part_mem.mpr (Finset.mem_univ i)
    (d.subtrees ⟨C, hC⟩).2.colour
      ((C.orderIsoOfFin rfl).symm ⟨i, d.part.mem_part (Finset.mem_univ i)⟩)

private lemma decompParent_zero {n m : ℕ} (d : TreeDecompData n m) :
    decompParent d 0 = 0 := by simp [decompParent]

private lemma decompParent_lt {n m : ℕ} (d : TreeDecompData n m) {w : Fin (n + 1)} (hw : w ≠ 0) :
    decompParent d w < w := by
  cases w using Fin.cases with
  | zero => exact absurd rfl hw
  | succ i =>
    dsimp only [decompParent, Fin.cases_succ]; split_ifs with hv
    · exact Fin.succ_pos i
    · let C := d.part.part i; have hC : C ∈ d.part.parts := d.part.part_mem.mpr (Finset.mem_univ i)
      let τC := (d.subtrees ⟨C, hC⟩).2; let eC := C.orderIsoOfFin rfl
      have hlt_C := eC.lt_iff_lt.mpr (τC.isIncreasing.rootParent_lt hv)
      have hi_eq : (eC (eC.symm ⟨i, d.part.mem_part (Finset.mem_univ i)⟩)).1 = i :=
        congrArg Subtype.val (eC.apply_symm_apply _)
      change (eC (τC.isIncreasing.isTree.rootParent ⟨0, τC.pos_n⟩ _)).1.succ < i.succ
      rw [Fin.succ_lt_succ_iff]
      conv_rhs => rw [← hi_eq]
      exact hlt_C

private lemma decompParent_succ_mem {n m : ℕ} (d : TreeDecompData n m) (i : Fin n)
    {j : Fin n} (hj : decompParent d i.succ = j.succ) : j ∈ d.part.part i := by
  dsimp only [decompParent, Fin.cases_succ] at hj; split_ifs at hj
  · exact absurd hj (Fin.succ_ne_zero j).symm
  · rw [← Fin.succ_injective n hj]; exact ((d.part.part i).orderIsoOfFin rfl _).2

private lemma decompParent_succ_eq_zero_iff {n m : ℕ} (d : TreeDecompData n m) (i : Fin n) :
    decompParent d i.succ = 0 ↔ i = (d.part.part i).min'
      (d.part.nonempty_of_mem_parts (d.part.part_mem.mpr (Finset.mem_univ i))) := by
  dsimp only [decompParent, Fin.cases_succ]
  let C := d.part.part i; have hC : C ∈ d.part.parts := d.part.part_mem.mpr (Finset.mem_univ i)
  let eC := C.orderIsoOfFin rfl
  have hmin : (eC ⟨0, (d.subtrees ⟨C, hC⟩).2.pos_n⟩).1 =
      C.min' (d.part.nonempty_of_mem_parts hC) :=
    orderIsoOfFin_zero_eq_min' (d.part.nonempty_of_mem_parts hC)
  have hi_eq : (eC (eC.symm ⟨i, d.part.mem_part (Finset.mem_univ i)⟩)).1 = i :=
    congrArg Subtype.val (eC.apply_symm_apply _)
  split_ifs with hv
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    change (C.orderIsoOfFin rfl _).1 = C.min' _ at hmin
    change (C.orderIsoOfFin rfl).symm ⟨i, _⟩ = _ at hv; rw [← hmin, ← hv, hi_eq]
  · exact ⟨fun h0 ↦ absurd h0 (Fin.succ_ne_zero _),
      fun hi ↦ absurd (eC.injective (Subtype.ext (hi_eq.trans (hi.trans hmin.symm)))) hv⟩

private lemma decompParent_succ_of_mem {n m : ℕ} (d : TreeDecompData n m)
    {C : Finset (Fin n)} (hC : C ∈ d.part.parts) {i : Fin n} (hi : i ∈ C) :
    let eC := C.orderIsoOfFin rfl; let τC := (d.subtrees ⟨C, hC⟩).2; let v := eC.symm ⟨i, hi⟩
    decompParent d i.succ = if v = ⟨0, τC.pos_n⟩ then 0
      else (eC (τC.isIncreasing.isTree.rootParent ⟨0, τC.pos_n⟩ v)).1.succ := by
  have hgen : ∀ (D : Finset (Fin n)) (hD : D ∈ d.part.parts) (hiD : i ∈ D), D = C →
      (let eD := D.orderIsoOfFin rfl; let τD := (d.subtrees ⟨D, hD⟩).2; let vD := eD.symm ⟨i, hiD⟩
       (if vD = ⟨0, τD.pos_n⟩ then (0 : Fin (n + 1))
        else (eD (τD.isIncreasing.isTree.rootParent ⟨0, τD.pos_n⟩ vD)).1.succ) =
       let eC := C.orderIsoOfFin rfl; let τC := (d.subtrees ⟨C, hC⟩).2; let v := eC.symm ⟨i, hi⟩
       if v = ⟨0, τC.pos_n⟩ then (0 : Fin (n + 1))
       else (eC (τC.isIncreasing.isTree.rootParent ⟨0, τC.pos_n⟩ v)).1.succ) := fun _ _ _ h ↦ by
    subst h; rfl
  exact hgen (d.part.part i) (d.part.part_mem.mpr (Finset.mem_univ i))
    (d.part.mem_part (Finset.mem_univ i)) (d.part.part_eq_of_mem hC hi)

private noncomputable def decompToTree {n m : ℕ} (d : TreeDecompData n m) :
    IncreasingColouredTree (n + 1) m := by
  let P := d.part
  have hm_pos : 0 < m := by
    cases hc : d.rootColour
    · have hbs := d.blue_sum; rw [hc] at hbs; simp only [ite_true] at hbs; omega
    · have h2 := d.red_parts hc; change 2 ≤ P.parts.card at h2
      obtain ⟨C, hC⟩ := Finset.card_pos.mp (by omega : 0 < P.parts.card)
      have hle := Finset.single_le_sum (f := fun D : P.parts ↦ (d.subtrees D).1.1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨C, hC⟩)
      have hpos_C := (d.subtrees ⟨C, hC⟩).2.pos_m
      have hbs := d.blue_sum; rw [hc] at hbs; simp only [ite_false, reduceCtorEq, zero_add] at hbs
      change ∑ C : P.parts, (d.subtrees C).1.1 = m at hbs; omega
  let p := decompParent d; let col := decompColour d
  let T : SimpleGraph (Fin (n + 1)) := SimpleGraph.graphOfParentMap p
  have hT := isIncreasingTree_graphOfParentMap (Nat.succ_pos n) p (decompParent_zero d)
    (fun _ hw ↦ decompParent_lt d hw)
  have hblue_card : (Finset.univ.filter fun w : Fin (n + 1) ↦ col w = .blue).card = m := by
    have hparts_sum : (Finset.univ.filter fun i : Fin n ↦ col i.succ = .blue).card =
        ∑ C : P.parts, (d.subtrees C).1.1 := by
      rw [card_filter_eq_sum_part_orderIso P (fun i ↦ col i.succ = .blue)]
      refine Finset.sum_congr rfl fun ⟨C, hC⟩ _ ↦ ?_
      rw [← (d.subtrees ⟨C, hC⟩).2.blue_card]; congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      let i := (C.orderIsoOfFin rfl v).1; have hiC := (C.orderIsoOfFin rfl v).2
      change (d.subtrees ⟨P.part i, _⟩).2.colour _ = .blue ↔ (d.subtrees ⟨C, hC⟩).2.colour v = .blue
      rw [decomp_subtree_colour_eq d hC _ (P.part_eq_of_mem hC hiC) i _ hiC,
        (C.orderIsoOfFin rfl).symm_apply_apply v]
    rw [card_filter_blue_succ_split col, hparts_sum]; simpa [col, decompColour] using d.blue_sum
  have hch_zero : (childrenFinset T 0).card = P.parts.card := by
    rw [children_eq_parent_preimage hT hT.isTree 0, rootParent_graphOfParentMap_of_lt
      (Nat.succ_pos n) p (decompParent_zero d) (fun _ hw ↦ decompParent_lt d hw) hT.isTree]
    refine Finset.card_bij (fun w hw ↦ P.part (prevFin w (Finset.mem_filter.mp hw).2.1))
      (fun _ _ ↦ P.part_mem.mpr (Finset.mem_univ _)) ?_ ?_
    · intro w₁ hw₁ w₂ hw₂ heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      have hw1' : w₁ ≠ 0 := hw₁.1; have hw2' : w₂ ≠ 0 := hw₂.1
      have h1 := (decompParent_succ_eq_zero_iff d _).mp ((succ_prevFin w₁ hw1').symm ▸ hw₁.2)
      have h2 := (decompParent_succ_eq_zero_iff d _).mp ((succ_prevFin w₂ hw2').symm ▸ hw₂.2)
      rw [← succ_prevFin w₁ hw1', ← succ_prevFin w₂ hw2']; congr 1
      change P.part (prevFin w₁ hw1') = P.part (prevFin w₂ hw2') at heq; rw [h1, h2]; congr 1
    · intro C hC; let r := C.min' (P.nonempty_of_mem_parts hC)
      have hr_part : P.part r = C := P.part_eq_of_mem hC (Finset.min'_mem C _)
      have hr_min : r = (P.part r).min' (P.nonempty_of_mem_parts
          (P.part_mem.mpr (Finset.mem_univ r))) :=
        le_antisymm (Finset.le_min' _ _ r fun x hx ↦ Finset.min'_le C x (hr_part ▸ hx))
          (Finset.min'_le _ _ (P.mem_part (Finset.mem_univ r)))
      exact ⟨r.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_ne_zero r,
        (decompParent_succ_eq_zero_iff d r).mpr hr_min⟩, by
          simpa [r, Fin.succ_injective n (succ_prevFin r.succ (Fin.succ_ne_zero r))] using hr_part⟩
  have hch_succ : ∀ i : Fin n, (childrenFinset T i.succ).card =
      let C := P.part i; have hC : C ∈ P.parts := P.part_mem.mpr (Finset.mem_univ i)
      (childrenFinset (d.subtrees ⟨C, hC⟩).2.tree
        ((C.orderIsoOfFin rfl).symm ⟨i, P.mem_part (Finset.mem_univ i)⟩)).card := fun i ↦ by
    let C := P.part i; have hC : C ∈ P.parts := P.part_mem.mpr (Finset.mem_univ i)
    let τC := (d.subtrees ⟨C, hC⟩).2; let eC := C.orderIsoOfFin rfl
    let v := eC.symm ⟨i, P.mem_part (Finset.mem_univ i)⟩
    change (childrenFinset T i.succ).card = (childrenFinset τC.tree v).card
    rw [children_eq_parent_preimage hT hT.isTree i.succ,
      children_eq_parent_preimage τC.isIncreasing τC.isIncreasing.isTree v,
      rootParent_graphOfParentMap_of_lt (Nat.succ_pos n) p (decompParent_zero d)
        (fun _ hw ↦ decompParent_lt d hw) hT.isTree]
    have hmemC (w : Fin (n + 1)) (hw0 : w ≠ 0) (hpw : p w = i.succ) : prevFin w hw0 ∈ C :=
      (P.eq_of_mem_parts (P.part_mem.mpr (Finset.mem_univ _)) hC (decompParent_succ_mem d _
        ((succ_prevFin w hw0).symm ▸ hpw)) (P.mem_part (Finset.mem_univ i))) ▸
          P.mem_part (Finset.mem_univ _)
    refine Finset.card_bij (fun w hw ↦ eC.symm ⟨prevFin w (Finset.mem_filter.mp hw).2.1,
      hmemC w (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hw).2.2⟩) ?_ ?_ ?_
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hpj : p (prevFin w hw.1).succ = i.succ := (succ_prevFin w hw.1).symm ▸ hw.2
      have hp_eq := decompParent_succ_of_mem d hC (hmemC w hw.1 hw.2)
      change p (prevFin w hw.1).succ = _ at hp_eq; rw [hpj] at hp_eq; split_ifs at hp_eq with hvj
      · exact absurd hp_eq (Fin.succ_ne_zero i)
      · refine ⟨hvj, eC.injective (Subtype.ext ?_)⟩
        rw [congrArg Subtype.val (eC.apply_symm_apply _)]; exact (Fin.succ_injective n hp_eq).symm
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 := congrArg (fun u ↦ (eC u).1) heq; simp only [eC.apply_symm_apply] at h1
      rw [← succ_prevFin w₁ (Finset.mem_filter.mp hw₁).2.1,
        ← succ_prevFin w₂ (Finset.mem_filter.mp hw₂).2.1]
      exact congrArg Fin.succ (Fin.ext (by simpa using congrArg Fin.val h1))
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hp_eq := decompParent_succ_of_mem d hC (eC u).2; dsimp only at hp_eq
      rw [eC.symm_apply_apply u] at hp_eq; split_ifs at hp_eq with h0
      · exact absurd h0 hu.1
      · rw [hu.2, congrArg Subtype.val (eC.apply_symm_apply _)] at hp_eq
        refine ⟨(eC u).1.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_ne_zero _, hp_eq⟩,
          eC.injective (Subtype.ext ?_)⟩
        rw [congrArg Subtype.val (eC.apply_symm_apply _)]
        exact Fin.succ_injective n (succ_prevFin (eC u).1.succ (Fin.succ_ne_zero _))
  exact
    { pos_n := Nat.succ_pos n, pos_m := hm_pos, tree := T, isIncreasing := hT, colour := col,
      blue_card := hblue_card,
      red_card := by have := card_blue_add_card_red_univ col; rw [hblue_card] at this; omega,
      red_children := fun w hw ↦ by
        cases w using Fin.cases with
        | zero => rw [hch_zero]; exact d.red_parts hw
        | succ i =>
          rw [hch_succ i]
          exact (d.subtrees ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩).2.red_children _ hw }

private lemma rootAncestor_decompParent {n m : ℕ} (d : TreeDecompData n m)
    (hp_lt : ∀ w : Fin (n + 1), w ≠ 0 → decompParent d w < w) (i : Fin n) :
    rootAncestor (decompParent d) hp_lt i = (d.part.part i).min'
      (d.part.nonempty_of_mem_parts (d.part.part_mem.mpr (Finset.mem_univ i))) := by
  induction hk : i.1 using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    by_cases h0 : decompParent d i.succ = 0
    · rw [rootAncestor_eq_self_of_eq_zero _ hp_lt h0]
      exact (decompParent_succ_eq_zero_iff d i).mp h0
    · let j := prevFin (decompParent d i.succ) h0
      have hj_succ : decompParent d i.succ = j.succ := (succ_prevFin _ h0).symm
      have hj_lt := prevFin_lt_of_lt_succ h0 (hp_lt i.succ (Fin.succ_ne_zero i))
      have hpart_eq : d.part.part j = d.part.part i := d.part.part_eq_of_mem
        (d.part.part_mem.mpr (Finset.mem_univ i)) (decompParent_succ_mem d i hj_succ)
      rw [rootAncestor_eq_of_parent_eq_succ _ hp_lt hj_succ, ih j.1 (hk ▸ hj_lt) j rfl]; congr 1

private noncomputable def increasingColouredTreeEquivDecomp (n m : ℕ) :
    IncreasingColouredTree (n + 1) m ≃ TreeDecompData n m where
  toFun := treeToDecomp
  invFun := decompToTree
  left_inv τ := by
    let d := treeToDecomp τ; let τ' := decompToTree d; change τ' = τ
    refine IncreasingColouredTree.ext ?_ (funext fun w ↦ ?_)
    · have hp_eq : τ'.isIncreasing.isTree.rootParent 0 = τ.isIncreasing.isTree.rootParent 0 := by
        funext u; cases u using Fin.cases with
        | zero => rw [τ'.isIncreasing.isTree.rootParent_self, τ.isIncreasing.isTree.rootParent_self]
        | succ i =>
          have hpar_τ' : τ'.isIncreasing.isTree.rootParent 0 i.succ = decompParent d i.succ :=
            congrFun (rootParent_graphOfParentMap_of_lt (Nat.succ_pos n) (decompParent d)
              (decompParent_zero d) (fun _ hw ↦ decompParent_lt d hw) _) i.succ
          rw [hpar_τ']
          let p := τ.isIncreasing.isTree.rootParent 0
          have hp_lt : ∀ x, x ≠ 0 → p x < x := fun _ hx ↦ τ.isIncreasing.rootParent_lt hx
          let P := decompPart p hp_lt; let C := P.part i
          have hC : C ∈ P.parts := P.part_mem.mpr (Finset.mem_univ i)
          have hiC : i ∈ C := P.mem_part (Finset.mem_univ i)
          have hp_eq' := decompParent_succ_of_mem d hC hiC
          change decompParent d i.succ = _ at hp_eq'; rw [hp_eq']
          let eC := C.orderIsoOfFin rfl; let v := eC.symm ⟨i, hiC⟩
          have hCpos := (P.nonempty_of_mem_parts hC).card_pos
          have hi_eq : (eC v).1 = i := congrArg Subtype.val (eC.apply_symm_apply _)
          dsimp only; split_ifs with hv
          · have hi_min : i = C.min' (P.nonempty_of_mem_parts hC) := by
              rw [← hi_eq, show v = ⟨0, hCpos⟩ from hv, orderIsoOfFin_zero_eq_min']
            have hpr := parent_rootAncestor_succ p hp_lt i
            rw [decompPart_eq_min'_of_mem p hp_lt hC hiC, ← hi_min] at hpr; exact hpr.symm
          · have hsub_par : (d.subtrees ⟨C, hC⟩).2.isIncreasing.isTree.rootParent
                ⟨0, (d.subtrees ⟨C, hC⟩).2.pos_n⟩ v = subParent p hp_lt hC v :=
              congrFun (rootParent_graphOfParentMap_of_lt hCpos (subParent p _ hC)
                (subParent_zero p _ hC) (fun _ hv' ↦ subParent_lt p _ hC hv') _) v
            have hsucc := subParent_succ p hp_lt hC hv; rw [hi_eq] at hsucc
            rw [hsub_par]; exact hsucc.symm
      ext a b
      rw [τ'.isIncreasing.isTree.adj_iff_rootParent 0 a b,
        τ.isIncreasing.isTree.adj_iff_rootParent 0 a b, hp_eq]
    · cases w using Fin.cases with
      | zero => rfl
      | succ i =>
        change decompColour d i.succ = τ.colour i.succ
        dsimp only [decompColour, Fin.cases_succ, d, treeToDecomp]
        let P := decompPart _ (fun _ hx ↦ τ.isIncreasing.rootParent_lt hx)
        have happly : ((P.part i).orderIsoOfFin rfl ((P.part i).orderIsoOfFin rfl |>.symm
            ⟨i, P.mem_part (Finset.mem_univ i)⟩)).1 = i :=
          congrArg Subtype.val ((P.part i).orderIsoOfFin rfl |>.apply_symm_apply _)
        exact congrArg τ.colour (Fin.ext (congrArg Fin.val (congrArg Fin.succ happly)))
  right_inv d := by
    let τ := decompToTree d; let d' := treeToDecomp τ; change d' = d
    let p' := τ.isIncreasing.isTree.rootParent 0
    have hp'_eq : p' = decompParent d := rootParent_graphOfParentMap_of_lt (Nat.succ_pos n)
      (decompParent d) (decompParent_zero d) (fun _ hw ↦ decompParent_lt d hw) _
    have hp'_lt : ∀ w, w ≠ 0 → p' w < w := fun _ hw ↦ τ.isIncreasing.rootParent_lt hw
    have hp_lt : ∀ w, w ≠ 0 → decompParent d w < w := fun _ hw ↦ decompParent_lt d hw
    have hker (a b : Fin n) :
        rootAncestor p' hp'_lt a = rootAncestor p' hp'_lt b ↔ d.part.part a = d.part.part b := by
      rw [rootAncestor_congr hp'_lt hp_lt hp'_eq a, rootAncestor_congr hp'_lt hp_lt hp'_eq b,
        rootAncestor_decompParent d hp_lt a, rootAncestor_decompParent d hp_lt b]
      refine ⟨fun hmin ↦ d.part.eq_of_mem_parts (d.part.part_mem.mpr (Finset.mem_univ a))
        (d.part.part_mem.mpr (Finset.mem_univ b)) (Finset.min'_mem _ _)
        (hmin ▸ Finset.min'_mem (d.part.part b) _), fun hpeq ↦ by congr 1⟩
    have hpart_ab (a : Fin n) : (decompPart p' hp'_lt).part a = d.part.part a := by
      ext b; rw [mem_decompPart_part_iff, hker a b,
        d.part.mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ a), eq_comm]
    have hpart_eq : d'.part = d.part := Finpartition.ext <| Finset.ext fun C ↦
      ⟨fun hC ↦ by
        obtain ⟨a, ha⟩ := (decompPart p' hp'_lt).nonempty_of_mem_parts hC
        rw [← (decompPart p' hp'_lt).part_eq_of_mem hC ha, hpart_ab a]
        exact d.part.part_mem.mpr (Finset.mem_univ a),
      fun hC ↦ by
        obtain ⟨a, ha⟩ := d.part.nonempty_of_mem_parts hC
        rw [← d.part.part_eq_of_mem hC ha, ← hpart_ab a]
        exact (decompPart p' hp'_lt).part_mem.mpr (Finset.mem_univ a)⟩
    refine treeDecompData_ext rfl hpart_eq fun C h₁ h₂ ↦ ?_
    have hCne₁ := d'.part.nonempty_of_mem_parts h₁; let eC := C.orderIsoOfFin rfl
    have hcol_eq :
        (d'.subtrees ⟨C, h₁⟩).2.colour = (d.subtrees ⟨C, h₂⟩).2.colour := funext fun v ↦ by
      change decompColour d (eC v).1.succ = (d.subtrees ⟨C, h₂⟩).2.colour v
      dsimp only [decompColour, Fin.cases_succ]
      rw [decomp_subtree_colour_eq d h₂ _ (d.part.part_eq_of_mem h₂ (eC v).2) (eC v).1 _ (eC v).2,
        eC.symm_apply_apply v]
    have hblue_eq : (d'.subtrees ⟨C, h₁⟩).1.1 = (d.subtrees ⟨C, h₂⟩).1.1 := by
      rw [← (d'.subtrees ⟨C, h₁⟩).2.blue_card, ← (d.subtrees ⟨C, h₂⟩).2.blue_card, hcol_eq]
    have htree_eq : (d'.subtrees ⟨C, h₁⟩).2.tree = (d.subtrees ⟨C, h₂⟩).2.tree := by
      have hpC_eq : subParent p' hp'_lt h₁ = (d.subtrees ⟨C, h₂⟩).2.isIncreasing.isTree.rootParent
            ⟨0, (d.subtrees ⟨C, h₂⟩).2.pos_n⟩ := funext fun v ↦ by
        by_cases hv : v = ⟨0, hCne₁.card_pos⟩
        · subst hv; rw [subParent_zero p' hp'_lt h₁]
          exact ((d.subtrees ⟨C, h₂⟩).2.isIncreasing.isTree.rootParent_self _).symm
        · have hsucc₁' : decompParent d (eC v).1.succ = (eC (subParent p' hp'_lt h₁ v)).1.succ := by
            rw [← subParent_succ p' hp'_lt h₁ hv]; exact (congrFun hp'_eq (eC v).1.succ).symm
          have hsucc₂ := decompParent_succ_of_mem d h₂ (eC v).2
          change decompParent d (eC v).1.succ = _ at hsucc₂
          rw [eC.symm_apply_apply v] at hsucc₂; split_ifs at hsucc₂ with h0
          · exact absurd h0 hv
          · rw [hsucc₁'] at hsucc₂; exact eC.injective (Subtype.ext (Fin.succ_injective n hsucc₂))
      have htr₂ : (d.subtrees ⟨C, h₂⟩).2.tree = SimpleGraph.graphOfParentMap
          ((d.subtrees ⟨C, h₂⟩).2.isIncreasing.isTree.rootParent
            ⟨0, (d.subtrees ⟨C, h₂⟩).2.pos_n⟩) := by
        ext a b; exact (d.subtrees ⟨C, h₂⟩).2.isIncreasing.isTree.adj_iff_rootParent _ a b
      change SimpleGraph.graphOfParentMap (subParent p' hp'_lt h₁) = _; rw [htr₂, hpC_eq]
    exact ⟨hblue_eq, htree_eq, hcol_eq⟩

private lemma card_partSubtrees_eq_coeff_prod {n k : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (Fintype.card {f : ∀ C : P.parts,
        Σ kC : Fin (C.1.card + 1), IncreasingColouredTree C.1.card kC.1 //
          (∑ C : P.parts, (f C).1.1) = k} : ℚ) =
      (∏ C ∈ P.parts, colouredTreeRowPoly C.card).coeff k := by
  classical
  let SubT := {f : ∀ C : P.parts,
    Σ kC : Fin (C.1.card + 1), IncreasingColouredTree C.1.card kC.1 //
      (∑ C : P.parts, (f C).1.1) = k}
  let DegT := {m : ∀ C : P.parts, Fin (C.1.card + 1) // (∑ C : P.parts, (m C).1) = k}
  let e : SubT ≃ Σ m : DegT, ∀ C : P.parts, IncreasingColouredTree C.1.card (m.1 C).1 :=
    { toFun := fun ⟨f, hf⟩ ↦ ⟨⟨fun C ↦ (f C).1, hf⟩, fun C ↦ (f C).2⟩
      invFun := fun ⟨⟨m, hm⟩, t⟩ ↦ ⟨fun C ↦ ⟨m C, t C⟩, hm⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hcard : Fintype.card SubT =
      ∑ m : DegT, ∏ C : P.parts, Fintype.card (IncreasingColouredTree C.1.card (m.1 C).1) := by
    rw [Fintype.card_congr e, Fintype.card_sigma]; exact Finset.sum_congr rfl fun m _ ↦ by simp
  have hpoly : ∏ C ∈ P.parts, colouredTreeRowPoly C.card = ∑ m : ∀ C : P.parts, Fin (C.1.card + 1),
      (∏ C : P.parts, (Fintype.card (IncreasingColouredTree C.1.card (m C).1) : ℚ)) •
        Polynomial.X ^ (∑ C : P.parts, (m C).1) := by
    rw [← Finset.prod_coe_sort P.parts]
    have hrow (C : P.parts) : colouredTreeRowPoly C.1.card = ∑ r : Fin (C.1.card + 1),
        Polynomial.C (Fintype.card (IncreasingColouredTree C.1.card r.1) : ℚ) *
          Polynomial.X ^ r.1 := by
      rw [colouredTreeRowPoly_def, ← Fin.sum_univ_eq_sum_range]; simp [Polynomial.smul_eq_C_mul]
    simp_rw [hrow, Fintype.prod_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, Finset.prod_pow_eq_pow_sum,
      Polynomial.smul_eq_C_mul]
  rw [hcard, Nat.cast_sum, hpoly, coeff_sum_poly]
  simp_rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Nat.cast_prod]
  rw [← Finset.sum_filter, ← Finset.sum_coe_sort
    (Finset.univ.filter fun m : ∀ C : P.parts, Fin (C.1.card + 1) ↦ k = ∑ C, (m C).1)
    (fun m ↦ ∏ C : P.parts, (Fintype.card (IncreasingColouredTree C.1.card (m C).1) : ℚ))]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun m ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]) _ _ fun _ ↦ rfl

private lemma card_parts_lt_two_sum (n : ℕ) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
        P.parts.card < 2), ∏ C ∈ P.parts, colouredTreeRowPoly C.card) =
      colouredTreeRowPoly n + (if n = 0 then 1 else 0) := by
  classical
  rcases n with _ | m
  · have huniq (P : Finpartition (Finset.univ : Finset (Fin 0))) : P.parts = ∅ :=
      Finpartition.parts_eq_empty_iff.mpr rfl
    have hcard1 : Fintype.card (Finpartition (Finset.univ : Finset (Fin 0))) = 1 :=
      show Fintype.card (Finpartition (⊥ : Finset (Fin 0))) = 1 from Fintype.card_unique
    rw [show Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin 0)) ↦
          P.parts.card < 2) = Finset.univ from by ext P; simp [huniq P],
      Finset.sum_congr rfl (fun P _ ↦ by rw [huniq P, Finset.prod_empty]),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard1, Nat.cast_one,
      colouredTreeRowPoly_zero, zero_add, ite_eq_left rfl]
  · have huniv_ne : (Finset.univ : Finset (Fin (m + 1))) ≠ ∅ := Finset.univ_nonempty.ne_empty
    have hfilter : Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin (m + 1))) ↦
        P.parts.card < 2) = {Finpartition.indiscrete huniv_ne} := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hlt ↦ ?_, fun h ↦ h ▸ by simp⟩
      have hpos := (P.parts_nonempty huniv_ne).card_pos
      obtain ⟨C, hC_eq⟩ := Finset.card_eq_one.mp (by omega : P.parts.card = 1)
      have hC_univ : C = Finset.univ := by
        have hb := P.biUnion_parts; rwa [hC_eq, Finset.singleton_biUnion, id_eq] at hb
      ext D; rw [hC_eq, hC_univ, Finpartition.indiscrete_parts]
    rw [hfilter, Finset.sum_singleton, Finpartition.indiscrete_parts, Finset.prod_singleton,
      Finset.card_univ, Fintype.card_fin]; simp

/-- Root-deletion polynomial recurrence: for every `n : ℕ`,
`B_{n+1}(y) = (y + 1) * ∑ P ∈ Π(Fin n), ∏ C ∈ P, B_{|C|}(y) - B_n(y) - [n = 0]`. -/
theorem colouredTreeRowPoly_succ (n : ℕ) :
    colouredTreeRowPoly (n + 1) =
      (Polynomial.X + 1) * (∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        ∏ C ∈ P.parts, colouredTreeRowPoly C.card) -
        colouredTreeRowPoly n - (if n = 0 then 1 else 0) := by
  classical
  let S : Polynomial ℚ :=
    ∑ P : Finpartition (Finset.univ : Finset (Fin n)), ∏ C ∈ P.parts, colouredTreeRowPoly C.card
  let S2 : Polynomial ℚ := ∑ P ∈ Finset.univ.filter
    (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦ 2 ≤ P.parts.card),
    ∏ C ∈ P.parts, colouredTreeRowPoly C.card
  have hS_split : S = S2 + (colouredTreeRowPoly n + (if n = 0 then 1 else 0)) := by
    have h := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦ 2 ≤ P.parts.card)
      (f := fun P ↦ ∏ C ∈ P.parts, colouredTreeRowPoly C.card)
    simp only [not_le] at h; rw [card_parts_lt_two_sum] at h; exact h.symm
  rw [show (Polynomial.X + 1) * S - colouredTreeRowPoly n - (if n = 0 then 1 else 0) =
      Polynomial.X * S + S2 by rw [hS_split]; ring]
  ext m; cases m with
  | zero =>
    have hS2_0 : S2.coeff 0 = 0 := by
      dsimp only [S2]; rw [coeff_sum_poly]; refine Finset.sum_eq_zero fun P hP ↦ ?_
      have h2 := (Finset.mem_filter.mp hP).2
      obtain ⟨C, hC⟩ := Finset.card_pos.mp (by omega : 0 < P.parts.card)
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hC (by simp [← Polynomial.coeff_zero_eq_eval_zero])
    simp [hS2_0]
  | succ k =>
    rw [coeff_colouredTreeRowPoly, Fintype.card_congr (increasingColouredTreeEquivDecomp n (k + 1))]
    let F (P : Finpartition (Finset.univ : Finset (Fin n))) :=
      ∀ C : P.parts, Σ kC : Fin (C.1.card + 1), IncreasingColouredTree C.1.card kC.1
    let BlueT := Σ P : Finpartition (Finset.univ : Finset (Fin n)),
      {f : F P // (∑ C : P.parts, (f C).1.1) = k}
    let RedT := Σ P : {P : Finpartition (Finset.univ : Finset (Fin n)) // 2 ≤ P.parts.card},
      {f : F P.1 // (∑ C : P.1.parts, (f C).1.1) = k + 1}
    let eDecomp : TreeDecompData n (k + 1) ≃ BlueT ⊕ RedT :=
      { toFun := fun d ↦ match h : d.rootColour with
          | .blue => Sum.inl ⟨d.part, ⟨d.subtrees, by
              have hb := d.blue_sum; rw [h] at hb; simp only [ite_true] at hb; omega⟩⟩
          | .red => Sum.inr ⟨⟨d.part, d.red_parts h⟩, ⟨d.subtrees, by
              have hb := d.blue_sum; rw [h] at hb
              simp only [ite_false, reduceCtorEq, zero_add] at hb; exact hb⟩⟩
        invFun := fun
          | Sum.inl ⟨P, f, hf⟩ => ⟨.blue, P, (fun h ↦ by cases h), f,
              (by rw [ite_eq_left rfl, hf, add_comm])⟩
          | Sum.inr ⟨⟨P, hP⟩, f, hf⟩ => ⟨.red, P, (fun _ ↦ hP), f,
              (by rw [ite_eq_right (by decide), zero_add, hf])⟩
        left_inv := fun ⟨c, _, _, _, _⟩ ↦ by
          cases c <;> exact treeDecompData_ext rfl rfl fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩
        right_inv := fun | Sum.inl ⟨_, _, _⟩ => rfl | Sum.inr ⟨⟨_, _⟩, _, _⟩ => rfl }
    have hblue_val : (Fintype.card BlueT : ℚ) = S.coeff k := by
      rw [Fintype.card_sigma, Nat.cast_sum]; dsimp only [S]; rw [coeff_sum_poly]
      exact Finset.sum_congr rfl fun P _ ↦ card_partSubtrees_eq_coeff_prod P
    have hred_val : (Fintype.card RedT : ℚ) = S2.coeff (k + 1) := by
      rw [Fintype.card_sigma, Nat.cast_sum]; dsimp only [S2]; rw [coeff_sum_poly]
      rw [Finset.sum_subtype (Finset.univ.filter fun P :
          Finpartition (Finset.univ : Finset (Fin n)) ↦ 2 ≤ P.parts.card)
        (p := fun P ↦ 2 ≤ P.parts.card) (fun _ ↦ by simp)]
      exact Finset.sum_congr rfl fun P _ ↦ card_partSubtrees_eq_coeff_prod P.1
    rw [Fintype.card_congr eDecomp, Fintype.card_sum, Nat.cast_add, hblue_val, hred_val,
      Polynomial.coeff_add, Polynomial.coeff_X_mul]

private lemma exp_subst_colouredTreeBivEGF_eq_egf :
    (PowerSeries.exp (Polynomial ℚ)).subst colouredTreeBivEGF = PowerSeries.egf (fun n ↦
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        ∏ C ∈ P.parts, colouredTreeRowPoly C.card) := by
  ext n; rw [PowerSeries.coeff_egf]
  have hfac := PowerSeries.factorial_smul_coeff_exp_subst_egf
    (R := Polynomial ℚ) colouredTreeRowPoly_zero n
  rw [← colouredTreeBivEGF_def, nsmul_eq_mul] at hfac
  rw [← hfac, ← mul_assoc, ← map_natCast (algebraMap ℚ (Polynomial ℚ)) n.factorial, ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

/-- The bivariate mixed generating function `B(x, y)` satisfies
`∂_x B(x, y) = (y + 1) exp(B(x, y)) - B(x, y) - 1` and `B(0, y) = 0`. -/
theorem coloured_tree_egf_pde :
    d⁄dX colouredTreeBivEGF = PowerSeries.C (Polynomial.X + 1) *
        (PowerSeries.exp (Polynomial ℚ)).subst colouredTreeBivEGF - colouredTreeBivEGF - 1 ∧
      PowerSeries.constantCoeff colouredTreeBivEGF = 0 := by
  refine ⟨?_, constantCoeff_colouredTreeBivEGF⟩
  have hone : (1 : (Polynomial ℚ)⟦X⟧) =
      PowerSeries.egf (fun n : ℕ ↦ if n = 0 then (1 : Polynomial ℚ) else 0) := by
    ext n; cases n <;> simp
  rw [exp_subst_colouredTreeBivEGF_eq_egf, PowerSeries.C_mul_egf, colouredTreeBivEGF_def,
    PowerSeries.derivative_egf, hone]
  ext n; simp only [map_sub, PowerSeries.coeff_egf, colouredTreeRowPoly_succ n, mul_sub]

/-! ### Link to `ColouredInvSeq`, Fast DP, Table 1, and OEIS A393524 -/

/-- Enumeration bridge: `|A_{n,m}| = (n + 1)! * [x^{n+1} y^{m+1}] B(x, y)`. -/
theorem card_colouredInvSeq_eq_coeff_egf (n m : ℕ) :
    (Fintype.card (ColouredInvSeq n m) : ℚ) = ((n + 1).factorial : ℚ) *
      (PowerSeries.coeff (n + 1) colouredTreeBivEGF).coeff (m + 1) := by
  rw [Fintype.card_congr (colouredInvSeqEquivTree n m), ← coeff_colouredTreeRowPoly,
    coeff_colouredTreeBivEGF, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul, ← mul_assoc,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]

private noncomputable def eRowPoly (n : ℕ) : Polynomial ℚ :=
  ∑ P : Finpartition (Finset.univ : Finset (Fin n)), ∏ C ∈ P.parts, colouredTreeRowPoly C.card

private lemma eRowPoly_zero : eRowPoly 0 = 1 := by
  have huniq (P : Finpartition (Finset.univ : Finset (Fin 0))) : P.parts = ∅ :=
    Finpartition.parts_eq_empty_iff.mpr rfl
  have hcard1 : Fintype.card (Finpartition (Finset.univ : Finset (Fin 0))) = 1 :=
    show Fintype.card (Finpartition (⊥ : Finset (Fin 0))) = 1 from Fintype.card_unique
  rw [eRowPoly, Finset.sum_congr rfl (fun P _ ↦ by rw [huniq P, Finset.prod_empty]),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard1, Nat.cast_one]

private lemma colouredTreeRowPoly_one : colouredTreeRowPoly 1 = Polynomial.X := by
  have h := colouredTreeRowPoly_succ 0
  change colouredTreeRowPoly 1 = (Polynomial.X + 1) * eRowPoly 0 - colouredTreeRowPoly 0 - 1 at h
  rw [h, eRowPoly_zero, colouredTreeRowPoly_zero]; ring

private lemma eRowPoly_succ (n : ℕ) :
    eRowPoly (n + 1) = colouredTreeRowPoly (n + 1) + ∑ i ∈ Finset.range n,
      (n.choose (i + 1)) • (eRowPoly (i + 1) * colouredTreeRowPoly (n - i)) := by
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero constantCoeff_colouredTreeBivEGF
  have hderiv := PowerSeries.derivative_subst (f := PowerSeries.exp (Polynomial ℚ)) hsub
  rw [PowerSeries.derivative_exp, exp_subst_colouredTreeBivEGF_eq_egf,
    colouredTreeBivEGF_def] at hderiv
  change d⁄dX (PowerSeries.egf eRowPoly) =
    PowerSeries.egf eRowPoly * d⁄dX (PowerSeries.egf colouredTreeRowPoly) at hderiv
  rw [PowerSeries.derivative_egf, PowerSeries.derivative_egf, PowerSeries.egf_mul] at hderiv
  have hn := congrFun (PowerSeries.egf_injective hderiv) n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (n.choose i : Polynomial ℚ) * eRowPoly i * colouredTreeRowPoly (j + 1)) n,
    Finset.sum_range_succ'] at hn
  rw [hn, Nat.choose_zero_right, Nat.cast_one, eRowPoly_zero, one_mul, one_mul, Nat.sub_zero,
    add_comm]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt := Finset.mem_range.mp hi
  rw [show n - (i + 1) + 1 = n - i by omega, nsmul_eq_mul, mul_assoc]

private lemma eRowPoly_one : eRowPoly 1 = Polynomial.X := by
  rw [eRowPoly_succ 0, colouredTreeRowPoly_one, Finset.range_zero, Finset.sum_empty, add_zero]

private lemma colouredTreeRowPoly_succ_succ (m : ℕ) :
    colouredTreeRowPoly (m + 2) = Polynomial.X * eRowPoly (m + 1) + ∑ i ∈ Finset.range m,
      (m.choose (i + 1)) • (eRowPoly (i + 1) * colouredTreeRowPoly (m - i)) := by
  have h := colouredTreeRowPoly_succ (m + 1)
  change colouredTreeRowPoly (m + 2) =
    (Polynomial.X + 1) * eRowPoly (m + 1) - colouredTreeRowPoly (m + 1) - 0 at h
  rw [h, sub_zero, add_mul, one_mul, eRowPoly_succ m]; ring

private def listPolyAdd : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: listPolyAdd p q

private def listPolySmul (c : ℕ) (p : List ℕ) : List ℕ := p.map (c * ·)

private def listPolyMul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: p, q => listPolyAdd (listPolySmul a q) (0 :: listPolyMul p q)

private noncomputable def toPolyNat : List ℕ → Polynomial ℕ :=
  List.foldr (fun c acc ↦ Polynomial.C c + Polynomial.X * acc) 0

private lemma toPolyNat_coeff (p : List ℕ) (m : ℕ) : (toPolyNat p).coeff m = p.getD m 0 := by
  induction p generalizing m with
  | nil => simp [toPolyNat]
  | cons a p ih =>
    change (Polynomial.C a + Polynomial.X * toPolyNat p).coeff m = _
    cases m <;> simp [ih, List.getD_eq_getElem?_getD]

private lemma toPolyNat_add (p q : List ℕ) :
    toPolyNat (listPolyAdd p q) = toPolyNat p + toPolyNat q := by
  induction p generalizing q with
  | nil => simp [listPolyAdd, toPolyNat]
  | cons a p ih =>
    cases q with
    | nil => simp [listPolyAdd, toPolyNat]
    | cons b q =>
      change Polynomial.C (a + b) + Polynomial.X * toPolyNat (listPolyAdd p q) =
        (Polynomial.C a + Polynomial.X * toPolyNat p) +
          (Polynomial.C b + Polynomial.X * toPolyNat q)
      rw [ih q, map_add]; ring

private lemma toPolyNat_smul (c : ℕ) (p : List ℕ) :
    toPolyNat (listPolySmul c p) = c • toPolyNat p := by
  induction p with
  | nil => simp [listPolySmul, toPolyNat]
  | cons a p ih =>
    change Polynomial.C (c * a) + Polynomial.X * toPolyNat (listPolySmul c p) =
      c • (Polynomial.C a + Polynomial.X * toPolyNat p)
    rw [ih, nsmul_add, nsmul_eq_mul, nsmul_eq_mul, Polynomial.C_mul, eq_natCast]; ring

private lemma toPolyNat_mul (p q : List ℕ) :
    toPolyNat (listPolyMul p q) = toPolyNat p * toPolyNat q := by
  induction p with
  | nil => simp [listPolyMul, toPolyNat]
  | cons a p ih =>
    change toPolyNat (listPolyAdd (listPolySmul a q) (0 :: listPolyMul p q)) =
      (Polynomial.C a + Polynomial.X * toPolyNat p) * toPolyNat q
    rw [toPolyNat_add, toPolyNat_smul]
    change a • toPolyNat q + (Polynomial.C 0 + Polynomial.X * toPolyNat (listPolyMul p q)) = _
    rw [ih, Polynomial.C_0, zero_add, add_mul, mul_assoc, nsmul_eq_mul, eq_natCast]

private lemma toPolyNat_foldl (g : ℕ → List ℕ) (n : ℕ) :
    toPolyNat ((List.range n).foldl (fun acc i ↦ listPolyAdd acc (g i)) []) =
      ∑ i ∈ Finset.range n, toPolyNat (g i) := by
  induction n with
  | zero => simp [toPolyNat]
  | succ k ih => rw [List.range_succ, List.foldl_concat, toPolyNat_add, ih, Finset.sum_range_succ]

private def beListStep (m : ℕ) (h : List (List ℕ × List ℕ × List ℕ)) :
    List ℕ × List ℕ × List ℕ :=
  let prev := h.getD (m + 1) ([], [], [])
  let bNext := listPolyAdd (0 :: prev.2.1) prev.2.2
  let rNext := (List.range (m + 1)).foldl (fun acc i ↦ listPolyAdd acc (listPolySmul
    ((m + 1).choose (i + 1)) (listPolyMul (h.getD (i + 1) ([], [], [])).2.1
      (h.getD (m + 1 - i) ([], [], [])).1))) []
  (bNext, listPolyAdd bNext rNext, rNext)

/-- Computable `List ℕ` DP table generating rows `0..n` of `(B_k, E_k, R_k)`. -/
def beListTable : ℕ → List (List ℕ × List ℕ × List ℕ)
  | 0 => [([], [1], [])]
  | 1 => [([], [1], []), ([0, 1], [0, 1], [])]
  | m + 2 => let prev := beListTable (m + 1); prev ++ [beListStep m prev]

/-- Row polynomial `B_n(y)` computed over `ℕ` by subtraction-free DP. -/
noncomputable def bRec (n : ℕ) : Polynomial ℕ := toPolyNat ((beListTable n).getD n ([], [], [])).1

/-- Exponential composition row polynomial `E_n(y)` computed over `ℕ`. -/
noncomputable def eRec (n : ℕ) : Polynomial ℕ := toPolyNat ((beListTable n).getD n ([], [], [])).2.1

private noncomputable def rRec (n : ℕ) : Polynomial ℕ :=
  toPolyNat ((beListTable n).getD n ([], [], [])).2.2

private lemma beListTable_length (n : ℕ) : (beListTable n).length = n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind k ih => rcases k with _ | _ | m <;> first | rfl | simp [beListTable, ih (m + 1) (by omega)]

private lemma beListTable_getD (n k : ℕ) (hk : k ≤ n) :
    (beListTable n).getD k ([], [], []) = (beListTable k).getD k ([], [], []) := by
  induction n with
  | zero => rcases k with _ | _ <;> first | rfl | omega
  | succ n ih =>
    rcases n with _ | m
    · rcases k with _ | _ | _ <;> first | rfl | omega
    · by_cases hkm : k = m + 2
      · subst hkm; rfl
      · have hlen : k < (beListTable (m + 1)).length := by rw [beListTable_length]; omega
        change ((beListTable (m + 1)) ++ [beListStep m (beListTable (m + 1))]).getD k _ = _
        rw [List.getD_append _ _ _ _ hlen]; exact ih (by omega)

private lemma beRec_succ_succ (m : ℕ) :
    bRec (m + 2) = Polynomial.X * eRec (m + 1) + rRec (m + 1) ∧
    rRec (m + 2) = ∑ i ∈ Finset.range (m + 1),
      ((m + 1).choose (i + 1)) • (eRec (i + 1) * bRec (m + 1 - i)) ∧
    eRec (m + 2) = bRec (m + 2) + rRec (m + 2) := by
  have hget : (beListTable (m + 2)).getD (m + 2) ([], [], []) =
      beListStep m (beListTable (m + 1)) := by
    have hlen : (beListTable (m + 1)).length = m + 2 := beListTable_length (m + 1)
    change ((beListTable (m + 1)) ++ [beListStep m (beListTable (m + 1))]).getD (m + 2) _ = _
    rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [bRec, hget]; dsimp only [beListStep]; rw [toPolyNat_add]
    change Polynomial.C 0 + Polynomial.X * toPolyNat _ + toPolyNat _ = _
    rw [Polynomial.C_0, zero_add, beListTable_getD (m + 1) (m + 1) le_rfl]; rfl
  · rw [rRec, hget]; dsimp only [beListStep]; rw [toPolyNat_foldl]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; have hi' := Finset.mem_range.mp hi
    rw [toPolyNat_smul, toPolyNat_mul, beListTable_getD (m + 1) (i + 1) (by omega),
      beListTable_getD (m + 1) (m + 1 - i) (by omega)]; rfl
  · rw [eRec, bRec, rRec, hget]; dsimp only [beListStep]; exact toPolyNat_add _ _

private lemma beRow_eq_map (n : ℕ) :
    colouredTreeRowPoly n = (bRec n).map (Nat.castRingHom ℚ) ∧
    eRowPoly n = (eRec n).map (Nat.castRingHom ℚ) ∧ (∀ k : ℕ, n = k + 1 →
      ∑ i ∈ Finset.range k, (k.choose (i + 1)) • (eRowPoly (i + 1) * colouredTreeRowPoly (k - i)) =
      (rRec (k + 1)).map (Nat.castRingHom ℚ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact ⟨by simp [bRec, beListTable, toPolyNat],
        by simp [eRowPoly_zero, eRec, beListTable, toPolyNat], fun k hk ↦ by omega⟩
    · refine ⟨by simp [colouredTreeRowPoly_one, bRec, beListTable, toPolyNat],
        by simp [eRowPoly_one, eRec, beListTable, toPolyNat], fun k hk ↦ ?_⟩
      obtain rfl := Nat.succ.inj hk; simp [rRec, beListTable, toPolyNat]
    · obtain ⟨hb_rec, hr_rec, he_rec⟩ := beRec_succ_succ m; have ih1 := ih (m + 1) (by omega)
      have hb2 : colouredTreeRowPoly (m + 2) = (bRec (m + 2)).map (Nat.castRingHom ℚ) := by
        rw [colouredTreeRowPoly_succ_succ, ih1.2.1, ih1.2.2 m rfl, hb_rec]
        simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]
      have hR2 : ∑ i ∈ Finset.range (m + 1), ((m + 1).choose (i + 1)) •
            (eRowPoly (i + 1) * colouredTreeRowPoly (m + 1 - i)) =
          (rRec (m + 2)).map (Nat.castRingHom ℚ) := by
        rw [hr_rec, Polynomial.map_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        rw [(ih (i + 1) (by omega)).2.1, (ih (m + 1 - i) (by omega)).1]
        simp only [nsmul_eq_mul, Polynomial.map_mul, Polynomial.map_natCast]
      have he2 : eRowPoly (m + 2) = (eRec (m + 2)).map (Nat.castRingHom ℚ) := by
        rw [eRowPoly_succ (m + 1), hb2, hR2, he_rec, Polynomial.map_add]
      refine ⟨hb2, he2, fun k hk ↦ ?_⟩; obtain rfl := Nat.succ.inj hk; exact hR2

/-- Equality between the analytical row polynomial `colouredTreeRowPoly n` and the
subtraction-free DP polynomial `(bRec n).map (Nat.castRingHom ℚ)`. -/
theorem colouredTreeRowPoly_eq_map_bRec (n : ℕ) :
    colouredTreeRowPoly n = (bRec n).map (Nat.castRingHom ℚ) := (beRow_eq_map n).1

private lemma card_colouredInvSeq_eq_beList9 {n m : ℕ} (hn : n ≤ 8) :
    Fintype.card (ColouredInvSeq n m) =
      ((beListTable 9).getD (n + 1) ([], [], [])).1.getD (m + 1) 0 :=
  Nat.cast_injective (show (Fintype.card (ColouredInvSeq n m) : ℚ) =
      (((beListTable 9).getD (n + 1) ([], [], [])).1.getD (m + 1) 0 : ℚ) by
    rw [Fintype.card_congr (colouredInvSeqEquivTree n m), ← coeff_colouredTreeRowPoly,
      colouredTreeRowPoly_eq_map_bRec, Polynomial.coeff_map]
    simp only [eq_natCast, Nat.cast_inj]
    rw [bRec, ← beListTable_getD 9 (n + 1) (by omega)]; exact toPolyNat_coeff _ (m + 1))

/-- Exact values of `|A_{n,m}|` for all `n, m ∈ [0, 7]`. -/
theorem table_coloured_inv :
    (List.range 8).map (fun n ↦ (List.range 8).map fun m ↦ Fintype.card (ColouredInvSeq n m)) =
      [ [1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0],
        [0, 1, 2, 0, 0, 0, 0, 0], [0, 0, 5, 6, 0, 0, 0, 0],
        [0, 0, 4, 27, 24, 0, 0, 0], [0, 0, 0, 49, 168, 120, 0, 0],
        [0, 0, 0, 34, 515, 1200, 720, 0], [0, 0, 0, 0, 790, 5471, 9720, 5040] ] := by
  rw [show (List.range 8).map (fun n ↦
        (List.range 8).map fun m ↦ Fintype.card (ColouredInvSeq n m)) =
      (List.range 8).map (fun n ↦ (List.range 8).map fun m ↦
        ((beListTable 9).getD (n + 1) ([], [], [])).1.getD (m + 1) 0) from
    List.map_congr_left fun n hn ↦ List.map_congr_left fun m _ ↦
      card_colouredInvSeq_eq_beList9 (by rw [List.mem_range] at hn; omega)]
  decide

/-- Column sums for `m = 0..4` (OEIS A393524): `∑ n ∈ [m, 2m], |A_{n,m}|` equals
`1, 2, 11, 116, 1993`. -/
theorem a393524_sums :
    [0, 1, 2, 3, 4].map (fun m ↦ ∑ n ∈ Finset.Icc m (2 * m), Fintype.card (ColouredInvSeq n m)) =
      [1, 2, 11, 116, 1993] := by
  rw [show [0, 1, 2, 3, 4].map (fun m ↦
        ∑ n ∈ Finset.Icc m (2 * m), Fintype.card (ColouredInvSeq n m)) =
      [0, 1, 2, 3, 4].map (fun m ↦ ∑ n ∈ Finset.Icc m (2 * m),
        ((beListTable 9).getD (n + 1) ([], [], [])).1.getD (m + 1) 0) from
    List.map_congr_left fun m hm ↦ Finset.sum_congr rfl fun n hn ↦
      card_colouredInvSeq_eq_beList9 (by
        rw [Finset.mem_Icc] at hn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega)]
  decide

/-! ### Poupard (1989) Maximal-Length EGF (`√2 * tan(x / √2)`) -/

/-- Exponential generating function of maximal-length increasing coloured trees `B_{2m+1, m+1}`
(OEIS A002105, Poupard 1989). -/
noncomputable def poupardTreeEGF : ℝ⟦X⟧ :=
  PowerSeries.egf fun k ↦
    if Odd k then (Fintype.card (IncreasingColouredTree k ((k + 1) / 2)) : ℝ) else 0

/-- Definitional unfolding of `poupardTreeEGF`. -/
theorem poupardTreeEGF_def : poupardTreeEGF = PowerSeries.egf (fun k ↦
    if Odd k then (Fintype.card (IncreasingColouredTree k ((k + 1) / 2)) : ℝ) else 0) := by rfl

/-- Coefficient of `poupardTreeEGF` at `k`. -/
@[simp] theorem coeff_poupardTreeEGF (k : ℕ) :
    PowerSeries.coeff k poupardTreeEGF = (1 / (k.factorial : ℝ)) *
      (if Odd k then (Fintype.card (IncreasingColouredTree k ((k + 1) / 2)) : ℝ) else 0) := by
  rw [poupardTreeEGF_def, PowerSeries.coeff_egf, eq_ratCast]; simp

/-- Constant term of `poupardTreeEGF` is `0`. -/
@[simp] theorem constantCoeff_poupardTreeEGF :
    PowerSeries.constantCoeff poupardTreeEGF = 0 := by
  rw [poupardTreeEGF_def, PowerSeries.constantCoeff_egf]; simp

private lemma coeff_colouredTreeRowPoly_eq_zero_of_two_mul_le {n m : ℕ} (h : 2 * m ≤ n) :
    (colouredTreeRowPoly n).coeff m = 0 := by
  rw [coeff_colouredTreeRowPoly,
    @Fintype.card_eq_zero _ _ (isEmpty_increasingColouredTree_of_two_mul_le h), Nat.cast_zero]

private lemma coeff_prod_colouredTreeRowPoly_eq_zero {α : Type*} (s : Finset α) (f : α → ℕ)
    (k : ℕ) (hf : ∀ x ∈ s, 0 < f x) (hk : 2 * k < ∑ x ∈ s, f x + s.card) :
    (∏ x ∈ s, colouredTreeRowPoly (f x)).coeff k = 0 := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp at hk
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha] at hk
    rw [Finset.prod_insert ha, Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hij_sum := Finset.mem_antidiagonal.mp hij
    by_cases h1 : 2 * ij.1 ≤ f a
    · rw [coeff_colouredTreeRowPoly_eq_zero_of_two_mul_le h1, zero_mul]
    · rw [ih ij.2 (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)) (by omega), mul_zero]

private lemma coeff_prod_colouredTreeRowPoly_eq_diag {α : Type*} (s : Finset α) (f : α → ℕ)
    (k : ℕ) (hf : ∀ x ∈ s, 0 < f x) (hk : 2 * k = ∑ x ∈ s, f x + s.card) :
    (∏ x ∈ s, colouredTreeRowPoly (f x)).coeff k =
      ∏ x ∈ s, (if Odd (f x) then (colouredTreeRowPoly (f x)).coeff ((f x + 1) / 2) else 0) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp [show k = 0 by simp at hk; omega]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha] at hk
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.coeff_mul]
    have hf' : ∀ x ∈ s, 0 < f x := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    by_cases hodd : Odd (f a)
    · rw [ite_eq_left hodd]; let i₀ := (f a + 1) / 2
      have hi₀_2 : 2 * i₀ = f a + 1 := by obtain ⟨t, ht⟩ := hodd; dsimp [i₀]; omega
      have hij₀ : (i₀, k - i₀) ∈ Finset.antidiagonal k :=
        Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le (by omega))
      rw [Finset.sum_eq_single (i₀, k - i₀) ?_ fun h ↦ absurd hij₀ h, ih (k - i₀) hf' (by omega)]
      intro ij hij hne; have hij_sum := Finset.mem_antidiagonal.mp hij
      by_cases h1 : 2 * ij.1 ≤ f a
      · rw [coeff_colouredTreeRowPoly_eq_zero_of_two_mul_le h1, zero_mul]
      · have : i₀ < ij.1 := by by_contra; exact hne (Prod.ext (by omega) (by omega))
        rw [coeff_prod_colouredTreeRowPoly_eq_zero s f ij.2 hf' (by omega), mul_zero]
    · rw [ite_eq_right hodd, zero_mul]; refine Finset.sum_eq_zero fun ij hij ↦ ?_
      have hij_sum := Finset.mem_antidiagonal.mp hij
      obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hodd
      by_cases h1 : 2 * ij.1 ≤ f a
      · rw [coeff_colouredTreeRowPoly_eq_zero_of_two_mul_le h1, zero_mul]
      · rw [coeff_prod_colouredTreeRowPoly_eq_zero s f ij.2 hf' (by omega), mul_zero]

/-- Formal Riccati ODE for `poupardTreeEGF`:
`d⁄dX poupardTreeEGF = 1 + (1 / 2 : ℝ) • poupardTreeEGF ^ 2` and `constantCoeff = 0`. -/
theorem poupardTreeEGF_ode :
    d⁄dX poupardTreeEGF = 1 + (1 / 2 : ℝ) • poupardTreeEGF ^ 2 ∧
      PowerSeries.constantCoeff poupardTreeEGF = 0 := by
  refine ⟨?_, constantCoeff_poupardTreeEGF⟩
  let a : ℕ → ℝ := fun k ↦
    if Odd k then (Fintype.card (IncreasingColouredTree k ((k + 1) / 2)) : ℝ) else 0
  have ha0 : a 0 = 0 := by simp [a]
  have hsq (n : ℕ) : (n.factorial : ℝ) * PowerSeries.coeff n (poupardTreeEGF ^ 2) =
      2 * ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
        P.parts.card = 2), ∏ B ∈ P.parts, a B.card := by
    have hsub := PowerSeries.HasSubst.of_constantCoeff_zero
      (by simp [ha0] : PowerSeries.constantCoeff (PowerSeries.egf a) = 0)
    have hcomp := PowerSeries.factorial_mul_coeff_subst_egf (PowerSeries.X ^ 2 : ℝ⟦X⟧) ha0 n
    rw [PowerSeries.subst_pow hsub, PowerSeries.subst_X hsub] at hcomp
    change (n.factorial : ℝ) * PowerSeries.coeff n (poupardTreeEGF ^ 2) = _ at hcomp
    rw [hcomp, Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun P _ ↦ ?_
    split_ifs with h2 <;> simp [h2, PowerSeries.coeff_X_pow]
  ext n; have hne_fac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hne_fac
  have hlhs : (n.factorial : ℝ) * PowerSeries.coeff n (d⁄dX poupardTreeEGF) = a (n + 1) := by
    rw [poupardTreeEGF_def, PowerSeries.derivative_egf, PowerSeries.coeff_egf, eq_ratCast]
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast]; simp [hne_fac]; rfl
  have hrhs : (n.factorial : ℝ) * PowerSeries.coeff n (1 + (1 / 2 : ℝ) • poupardTreeEGF ^ 2) =
      (if n = 0 then (1 : ℝ) else 0) + ∑ P ∈ Finset.univ.filter (fun P : Finpartition
        (Finset.univ : Finset (Fin n)) ↦ P.parts.card = 2), ∏ B ∈ P.parts, a B.card := by
    rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_smul, smul_eq_mul, mul_add,
      mul_left_comm (n.factorial : ℝ), hsq n]
    split_ifs with h0 <;> [subst h0; skip] <;> simp
  rw [hlhs, hrhs]; rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases m with _ | m
    · have he : Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin (2 * 0))) ↦
          P.parts.card = 2) = ∅ := Finset.filter_eq_empty_iff.mpr fun P _ ↦ by
        have huniq : P.parts = ∅ := Finpartition.parts_eq_empty_iff.mpr rfl; simp [huniq]
      have h1 : Fintype.card (IncreasingColouredTree 1 1) = 1 := Nat.cast_injective
        (show (Fintype.card (IncreasingColouredTree 1 1) : ℚ) = 1 by
          rw [← coeff_colouredTreeRowPoly, colouredTreeRowPoly_one]; simp)
      simp [a, he, h1]
    · let n' := 2 * (m + 1); let PartN := Finpartition (Finset.univ : Finset (Fin n'))
      have h2m_ne : n' ≠ 0 := by omega
      have hpart : (∑ P ∈ Finset.univ.filter (fun P : PartN ↦ 2 ≤ P.parts.card),
            ∏ C ∈ P.parts, colouredTreeRowPoly C.card) +
          colouredTreeRowPoly n' = eRowPoly n' := by
        have h := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun P : PartN ↦ 2 ≤ P.parts.card) (fun P ↦ ∏ C ∈ P.parts, colouredTreeRowPoly C.card)
        simp only [not_le] at h
        rwa [card_parts_lt_two_sum n', ite_eq_right h2m_ne, add_zero] at h
      have hrow : colouredTreeRowPoly (n' + 1) = Polynomial.X * eRowPoly n' +
          ∑ P ∈ Finset.univ.filter (fun P : PartN ↦ 2 ≤ P.parts.card),
            ∏ C ∈ P.parts, colouredTreeRowPoly C.card := by
        have hs := colouredTreeRowPoly_succ n'
        change colouredTreeRowPoly (n' + 1) = (Polynomial.X + 1) * eRowPoly n' -
          colouredTreeRowPoly n' - (if n' = 0 then 1 else 0) at hs
        rw [hs, ite_eq_right h2m_ne, sub_zero, ← hpart]; ring
      have hS_coeff : (Polynomial.X * eRowPoly n').coeff (m + 2) = 0 := by
        rw [Polynomial.coeff_X_mul, eRowPoly, coeff_sum_poly]
        refine Finset.sum_eq_zero fun P _ ↦ coeff_prod_colouredTreeRowPoly_eq_zero _ _ _
          (fun C hC ↦ (P.nonempty_of_mem_parts hC).card_pos) (by
            have hP := (P.parts_nonempty Finset.univ_nonempty.ne_empty).card_pos
            have hsP : ∑ C ∈ P.parts, C.card = n' := by simpa using P.sum_card_parts
            omega)
      have hq : (Fintype.card (IncreasingColouredTree (n' + 1) (m + 2)) : ℚ) =
          ∑ P ∈ Finset.univ.filter (fun P : PartN ↦ P.parts.card = 2), ∏ C ∈ P.parts,
            if Odd C.card then (Fintype.card (IncreasingColouredTree C.card
              ((C.card + 1) / 2)) : ℚ) else 0 := by
        rw [← coeff_colouredTreeRowPoly, hrow, Polynomial.coeff_add, hS_coeff, zero_add,
          coeff_sum_poly, ← Finset.sum_subset (s₁ := Finset.univ.filter fun P : PartN ↦
            P.parts.card = 2) (fun P hP ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hP).2; omega⟩) ?_]
        · refine Finset.sum_congr rfl fun P hP ↦ ?_
          rw [coeff_prod_colouredTreeRowPoly_eq_diag _ _ _
            (fun C hC ↦ (P.nonempty_of_mem_parts hC).card_pos) (by
              have := (Finset.mem_filter.mp hP).2
              have : ∑ C ∈ P.parts, C.card = n' := by simpa using P.sum_card_parts
              omega)]
          exact Finset.prod_congr rfl fun C _ ↦ by
            split_ifs <;> simp [coeff_colouredTreeRowPoly]
        · intro P hP hnot; rw [Finset.mem_filter] at hP hnot
          have h2 := hP.2; have hne : P.parts.card ≠ 2 := fun h ↦ hnot ⟨Finset.mem_univ _, h⟩
          have hsP : ∑ C ∈ P.parts, C.card = n' := by simpa using P.sum_card_parts
          exact coeff_prod_colouredTreeRowPoly_eq_zero _ _ _
            (fun C hC ↦ (P.nonempty_of_mem_parts hC).card_pos) (by omega)
      rw [ite_eq_right h2m_ne, zero_add]; dsimp only [a]
      rw [ite_eq_left ⟨m + 1, rfl⟩, show (n' + 1 + 1) / 2 = m + 2 by omega]
      simpa [n', Rat.cast_sum, Rat.cast_prod, apply_ite ((↑) : ℚ → ℝ)] using
        congrArg ((↑) : ℚ → ℝ) hq
  · have heven : ¬ Odd (2 * m + 1 + 1) := Nat.not_odd_iff_even.mpr ⟨m + 1, by omega⟩
    rw [ite_eq_right (by omega), zero_add]; dsimp only [a]; rw [ite_eq_right heven]; symm
    refine Finset.sum_eq_zero fun P hP ↦ ?_
    obtain ⟨B₁, B₂, hne, hparts⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hP).2
    have hsP : ∑ B ∈ P.parts, B.card = 2 * m + 1 := by simpa using P.sum_card_parts
    rw [hparts, Finset.sum_pair hne] at hsP; rw [hparts, Finset.prod_pair hne]
    by_cases h1 : Odd B₁.card
    · have h2 : ¬ Odd B₂.card := fun h2 ↦ by
        obtain ⟨k₁, hk1⟩ := h1; obtain ⟨k₂, hk2⟩ := h2; omega
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private noncomputable def tanSeries : ℝ⟦X⟧ :=
  PowerSeries.mk fun k ↦ if Odd k then Real.tanSeriesCoeff (k / 2) else 0

private lemma tanSeries_eq_egf_iteratedDeriv :
    tanSeries = PowerSeries.egf fun k ↦ iteratedDeriv k Real.tan 0 := by
  ext k; rw [tanSeries, PowerSeries.coeff_mk, PowerSeries.coeff_egf, eq_ratCast]
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hnot : ¬ Odd (m + m) := Nat.not_odd_iff_even.mpr ⟨m, rfl⟩
    rw [show m + m = 2 * m by omega, Real.iteratedDeriv_tan_two_mul_zero, mul_zero,
      ite_eq_right (by rwa [show 2 * m = m + m by omega])]
  · rw [ite_eq_left ⟨m, rfl⟩, Real.iteratedDeriv_tan_two_mul_add_one_zero,
      show (2 * m + 1) / 2 = m by omega, ← mul_assoc,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]

private lemma deriv_tan_eventuallyEq :
    deriv Real.tan =ᶠ[𝓝 0] fun x ↦ 1 + Real.tan x * Real.tan x := by
  filter_upwards [Ioo_mem_nhds (by linarith [Real.pi_pos] : -(Real.pi / 2) < 0)
    Real.pi_div_two_pos] with x hx
  have hcos : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo hx).ne'
  rw [Real.deriv_tan, Real.tan_eq_sin_div_cos]; field_simp [hcos]
  exact (Real.cos_sq_add_sin_sq x).symm

private lemma tanSeries_ode :
    d⁄dX tanSeries = 1 + tanSeries ^ 2 ∧ PowerSeries.constantCoeff tanSeries = 0 := by
  refine ⟨?_, ?_⟩
  · have htan_eq (k : ℕ) : iteratedDeriv (k + 1) Real.tan 0 =
        (if k = 0 then (1 : ℝ) else 0) + ∑ ij ∈ Finset.antidiagonal k,
          (k.choose ij.1 : ℝ) * iteratedDeriv ij.1 Real.tan 0 *
            iteratedDeriv ij.2 Real.tan 0 := by
      cases k with
      | zero => simp [Real.iteratedDeriv_tan_one_zero]
      | succ m =>
        have hcd : ContDiffAt ℝ (m + 1) Real.tan 0 := Real.analyticAt_tan_zero.contDiffAt
        rw [iteratedDeriv_succ', deriv_tan_eventuallyEq.iteratedDeriv_eq (m + 1),
          ite_eq_right (by omega), zero_add,
          show (fun x ↦ 1 + Real.tan x * Real.tan x) =
            fun z ↦ 1 + (Real.tan * Real.tan) z from rfl,
          iteratedDeriv_const_add (Nat.succ_pos m) 1, show m.succ = m + 1 from rfl,
          iteratedDeriv_mul hcd hcd, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j ↦ ((m + 1).choose i : ℝ) * iteratedDeriv i Real.tan 0 *
              iteratedDeriv j Real.tan 0) (m + 1)]
    have hone : (1 : ℝ⟦X⟧) = PowerSeries.egf fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0 := by
      ext k; cases k <;> simp
    rw [tanSeries_eq_egf_iteratedDeriv, PowerSeries.derivative_egf, pow_two, PowerSeries.egf_mul,
      hone, ← PowerSeries.egf_add]; congr 1; exact funext htan_eq
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, tanSeries, PowerSeries.coeff_mk]; simp

private lemma derivative_rescale (c : ℝ) (f : ℝ⟦X⟧) :
    d⁄dX (PowerSeries.rescale c f) = PowerSeries.C c * PowerSeries.rescale c (d⁄dX f) := by
  ext n; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, pow_succ']; ring

private noncomputable def poupardModel : ℝ⟦X⟧ :=
  PowerSeries.C (Real.sqrt 2) * PowerSeries.rescale (1 / Real.sqrt 2) tanSeries

private lemma poupardModel_ode :
    d⁄dX poupardModel = 1 + (1 / 2 : ℝ) • poupardModel ^ 2 ∧
      PowerSeries.constantCoeff poupardModel = 0 := by
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr_ne : Real.sqrt 2 ≠ 0 := by positivity
  obtain ⟨ht_ode, ht0⟩ := tanSeries_ode; refine ⟨?_, ?_⟩
  · rw [poupardModel, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
      smul_eq_mul, derivative_rescale, ht_ode, map_add, map_one, map_pow, ← mul_assoc, ← map_mul,
      mul_one_div_cancel hr_ne, map_one, one_mul]
    congr 1; rw [mul_pow, ← map_pow PowerSeries.C, hr2, PowerSeries.smul_eq_C_mul,
      ← mul_assoc, ← map_mul]; norm_num
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, poupardModel, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ht0, mul_zero]

private lemma eq_of_derivative_eq_one_add_half_sq {F₁ F₂ : ℝ⟦X⟧}
    (h0₁ : PowerSeries.constantCoeff F₁ = 0) (h0₂ : PowerSeries.constantCoeff F₂ = 0)
    (h₁ : d⁄dX F₁ = 1 + (1 / 2 : ℝ) • F₁ ^ 2) (h₂ : d⁄dX F₂ = 1 + (1 / 2 : ℝ) • F₂ ^ 2) :
    F₁ = F₂ := by
  refine PowerSeries.ext fun n ↦ ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | k
    · simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0₁.trans h0₂.symm
    · have hsq : PowerSeries.coeff k (F₁ ^ 2) = PowerSeries.coeff k (F₂ ^ 2) := by
        rw [pow_two, pow_two, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        have hij' := Finset.mem_antidiagonal.mp hij; rw [ih ij.1 (by omega), ih ij.2 (by omega)]
      have hcd : PowerSeries.coeff k (d⁄dX F₁) = PowerSeries.coeff k (d⁄dX F₂) := by
        rw [h₁, h₂, map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, hsq]
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at hcd
      exact mul_left_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0) (by linarith [hcd])

private lemma poupardTreeEGF_eq_rescaled_tanSeries : poupardTreeEGF = poupardModel :=
  eq_of_derivative_eq_one_add_half_sq poupardTreeEGF_ode.2 poupardModel_ode.2
    poupardTreeEGF_ode.1 poupardModel_ode.1

/-- Convergent tangent series expansion of the maximal-length EGF (Poupard 1989): for
`|x| < π / 2 * √2`, `∑' m, |B_{2m+1, m+1}| / (2m+1)! * x^{2m+1} = √2 * tan(x / √2)`. -/
theorem hasSum_poupardTreeEGF {x : ℝ} (hx : |x| < Real.pi / 2 * Real.sqrt 2) :
    HasSum (fun m : ℕ ↦
      (Fintype.card (IncreasingColouredTree (2 * m + 1) (m + 1)) : ℝ) /
        ((2 * m + 1).factorial : ℝ) * x ^ (2 * m + 1))
      (Real.sqrt 2 * Real.tan (x / Real.sqrt 2)) := by
  have hr_pos : 0 < Real.sqrt 2 := by positivity
  have hx_div : |x / Real.sqrt 2| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos hr_pos, div_lt_iff₀ hr_pos]; exact hx
  refine ((Real.hasSum_tan hx_div).mul_left (Real.sqrt 2)).congr_fun fun m ↦ ?_
  have hcoef := congrArg (PowerSeries.coeff (2 * m + 1)) poupardTreeEGF_eq_rescaled_tanSeries
  rw [coeff_poupardTreeEGF, ite_eq_left ⟨m, rfl⟩, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
    poupardModel, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, tanSeries,
    PowerSeries.coeff_mk, ite_eq_left ⟨m, rfl⟩, show (2 * m + 1) / 2 = m by omega, one_div]
    at hcoef
  rw [div_eq_mul_inv, mul_comm (Fintype.card _ : ℝ), hcoef, div_pow, one_pow]; ring

/-- `x ↦ √2 * tan(x / √2)` has formal multilinear power series given by the coefficients of
`poupardTreeEGF` on the open interval `|x| < π / 2 * √2`. -/
theorem hasFPowerSeriesOnBall_sqrt_two_tan :
    HasFPowerSeriesOnBall (fun x : ℝ ↦ Real.sqrt 2 * Real.tan (x / Real.sqrt 2))
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦ PowerSeries.coeff k poupardTreeEGF)
      0 (ENNReal.ofReal (Real.pi / 2 * Real.sqrt 2)) := by
  let p := FormalMultilinearSeries.ofScalars ℝ fun k ↦ PowerSeries.coeff k poupardTreeEGF
  have hr_pos : 0 < ENNReal.ofReal (Real.pi / 2 * Real.sqrt 2) :=
    ENNReal.ofReal_pos.mpr (by positivity [Real.pi_pos])
  have hseries (x : ℝ) (hx : |x| < Real.pi / 2 * Real.sqrt 2) :
      HasSum (fun k ↦ p k fun _ ↦ x) (Real.sqrt 2 * Real.tan (x / Real.sqrt 2)) := by
    have he : HasSum (fun m : ℕ ↦ p (2 * m) fun _ ↦ x) 0 := hasSum_zero.congr_fun fun m ↦ by
      dsimp only [p]; rw [FormalMultilinearSeries.ofScalars_apply_eq, coeff_poupardTreeEGF,
        ite_eq_right (Nat.not_odd_iff_even.mpr ⟨m, by omega⟩), mul_zero, zero_smul]
    have ho : HasSum (fun m : ℕ ↦ p (2 * m + 1) fun _ ↦ x)
        (Real.sqrt 2 * Real.tan (x / Real.sqrt 2)) := (hasSum_poupardTreeEGF hx).congr_fun
      fun m ↦ by
        dsimp only [p]; rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
          coeff_poupardTreeEGF, ite_eq_left ⟨m, rfl⟩, show (2 * m + 1 + 1) / 2 = m + 1 by omega]
        ring
    have hsum := he.even_add_odd (f := fun k ↦ p k fun _ ↦ x) ho; rwa [zero_add] at hsum
  have hr_le : ENNReal.ofReal (Real.pi / 2 * Real.sqrt 2) ≤ p.radius := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr_lt ↦
      p.le_radius_of_summable ((hseries (r : ℝ) (by
        rw [abs_of_nonneg (NNReal.coe_nonneg r)]
        exact ENNReal.coe_lt_ofReal.mp hr_lt)).summable.congr fun k ↦ ?_)
    have hnonneg : 0 ≤ PowerSeries.coeff k poupardTreeEGF := by
      rw [coeff_poupardTreeEGF]; split_ifs <;> positivity
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  refine ⟨hr_le, hr_pos, fun {y} hy ↦ ?_⟩
  rw [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
  rw [zero_add]; exact hseries y hy

/-- `poupardTreeEGF` equals the Maclaurin series of `x ↦ √2 * tan(x / √2)` (Poupard 1989). -/
theorem poupardTreeEGF_eq_maclaurin_sqrt_two_tan :
    poupardTreeEGF = PowerSeries.egf fun k ↦
      iteratedDeriv k (fun x : ℝ ↦ Real.sqrt 2 * Real.tan (x / Real.sqrt 2)) 0 := by
  ext k; have hfac := hasFPowerSeriesOnBall_sqrt_two_tan.factorial_smul 1 k
  rw [← iteratedDeriv_eq_iteratedFDeriv, FormalMultilinearSeries.ofScalars_apply_eq, one_pow,
    smul_eq_mul, mul_one, nsmul_eq_mul] at hfac
  rw [PowerSeries.coeff_egf, eq_ratCast]; simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  rw [← hfac, ← mul_assoc, one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) :
    (k.factorial : ℝ) ≠ 0), one_mul]

end Papers.arxiv_2602_12130
