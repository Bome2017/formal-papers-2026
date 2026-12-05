module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Kafando, Jean Kaboré, Ibrahim
   Nonkané, "Differential Operators on $G(r,n)$-Invariant Functions", arXiv:2608.18139,
   https://arxiv.org/abs/2608.18139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18139.GroupInvariants
public import Papers.arxiv_2608_18139.SymmetricSnOperators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Transferred Differential Operators $\mathcal{D}_I$, Divided Differences, and $\mathcal{D}_d$

Formalizes Section 4 (`\label{lem:lem2}`, `\label{lem:lem3}`, `\label{cor:cor4}`,
`\label{prop:prop5}`) and Section 5.1 (`\label{prop:prop6}`, `\label{cor:cor7}`,
`\label{prop:leibniz}`, `\label{cor:cor8}`) of `arXiv:2608.18139` under standard Lean axioms.

## Main declarations

- `grnDiffOp`, `grnDividedDiff`, `grnSymmDiffOp`, `diffOpTransferOp`, `dividedDiffTransferOp`,
  `symmDiffTransferOp`: transferred operators and `TransferOp` AST realizations.
- `lem_lem2_grnEsymm_split_poly`, `lem_lem2_grnEsymm_split`, `lem_lem3_grnDiffOp_grnEsymmSubset`,
  `cor_cor4_grnDiffOp_grnEsymm`, `prop_prop5_grnDividedDiff_grnDiffOp`: Section 4 identities.
- `IsGrnSymmetricOpOn`, `isGrnSymmetricOpOn_grnSymmDiffOp`, `prop_prop6_grnSymmDiffOp_grnEsymm`,
  `cor_cor7_grnSymmDiffOp_grnNormEsymm`, `grnVectorFieldCoeff`, `grnSymmDiffOp_eq_sum_vectorField`,
  `grnSymmDiffOp_one`, `prop_leibniz_grnSymmDiffOp`, `cor_cor8_grnSymmDiffOp_grnNormEsymmPart`:
  $G(r, n)$-symmetry and Section 5.1 identities.

## Source correspondence

- `manuscript.tex` (`arXiv:2608.18139`):
  - Section 4.1 (`\label{sec:generators}`): `grnDiffOp`, `lem_lem2_grnEsymm_split`
    (`\label{lem:lem2}`), `lem_lem3_grnDiffOp_grnEsymmSubset` (`\label{lem:lem3}`),
    `cor_cor4_grnDiffOp_grnEsymm` (`\label{cor:cor4}`).
  - Section 4.2: `grnDividedDiff`, `prop_prop5_grnDividedDiff_grnDiffOp` (`\label{prop:prop5}`).
  - Section 5.1: `grnSymmDiffOp`, `isGrnSymmetricOpOn_grnSymmDiffOp`,
    `prop_prop6_grnSymmDiffOp_grnEsymm` (`\label{prop:prop6}`),
    `cor_cor7_grnSymmDiffOp_grnNormEsymm` (`\label{cor:cor7}`),
    `prop_leibniz_grnSymmDiffOp` (`\label{prop:leibniz}`),
    `cor_cor8_grnSymmDiffOp_grnNormEsymmPart` (`\label{cor:cor8}`).
-/

@[expose] public section

namespace Papers.arxiv_2608_18139

section OperatorsAndTransfer

/-- Transferred subset differential operator
$\mathcal{D}_I \phi(x) := \sum_{i \in I} \frac{\Delta_i \phi(x)}
{\prod_{j \in I \setminus \{i\}} (x_j^r - x_i^r)}$. -/
noncomputable def grnDiffOp {n : ℕ} (I : Finset (Fin n)) (r : ℕ) (φ : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℂ) : ℂ :=
  ∑ i ∈ I, deltaOp r i φ x / ∏ j ∈ I.erase i, (x j ^ r - x i ^ r)
theorem grnDiffOp_def {n : ℕ} (I : Finset (Fin n)) (r : ℕ) (φ : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℂ) :
    grnDiffOp I r φ x = ∑ i ∈ I, deltaOp r i φ x / ∏ j ∈ I.erase i, (x j ^ r - x i ^ r) := rfl

/-- Divided-difference operator
$\delta_{ij} \phi(x) := \frac{\phi(x) - \phi(\sigma_{ij} \cdot x)}{x_i^r - x_j^r}$. -/
noncomputable def grnDividedDiff (r : ℕ) {n : ℕ} (i j : Fin n) (φ : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℂ) : ℂ :=
  (φ x - φ (fun k ↦ x (Equiv.swap i j k))) / (x i ^ r - x j ^ r)
theorem grnDividedDiff_def (r : ℕ) {n : ℕ} (i j : Fin n) (φ : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℂ) : grnDividedDiff r i j φ x =
      (φ x - φ (fun k ↦ x (Equiv.swap i j k))) / (x i ^ r - x j ^ r) := rfl

/-- Symmetrized differential operator $\mathcal{D}_d := d! \sum_{|I| = d} \mathcal{D}_I$. -/
noncomputable def grnSymmDiffOp (d r : ℕ) {n : ℕ} (φ : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) : ℂ :=
  (d.factorial : ℂ) * ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard d, grnDiffOp I r φ x
theorem grnSymmDiffOp_def (d r : ℕ) {n : ℕ} (φ : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    grnSymmDiffOp d r φ x = (d.factorial : ℂ) *
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard d, grnDiffOp I r φ x := rfl

/-- Congruence of `grnDiffOp` and `grnSymmDiffOp` under agreement on a neighborhood of `x`. -/
theorem grnDiffOp_congr_nhds {n : ℕ} (I : Finset (Fin n)) (r : ℕ) {φ ψ : (Fin n → ℂ) → ℂ}
    {x : Fin n → ℂ} (h : φ =ᶠ[nhds x] ψ) : grnDiffOp I r φ x = grnDiffOp I r ψ x := by
  simp only [grnDiffOp_def]; exact Finset.sum_congr rfl fun i _ ↦ by rw [deltaOp_congr_nhds i h]
theorem grnSymmDiffOp_congr_nhds (d r : ℕ) {n : ℕ} {φ ψ : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (h : φ =ᶠ[nhds x] ψ) : grnSymmDiffOp d r φ x = grnSymmDiffOp d r ψ x := by
  simp only [grnSymmDiffOp_def]; congr 1
  exact Finset.sum_congr rfl fun I _ ↦ grnDiffOp_congr_nhds I r h

private lemma differentiableAt_update {n : ℕ} (i : Fin n) {φ : (Fin n → ℂ) → ℂ}
    {x : Fin n → ℂ} (hφ : DifferentiableAt ℂ φ x) :
    DifferentiableAt ℂ (fun t ↦ φ (Function.update x i t)) (x i) := by
  classical
  refine (by rwa [Function.update_eq_self] : DifferentiableAt ℂ φ
    (Function.update x i (x i))).comp (x i) (differentiableAt_pi.mpr fun j ↦ ?_)
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, differentiableAt_const]

/-- Fold a finite family of `TransferOp`s into a single `TransferOp` sum AST. -/
noncomputable def finsetSumTransferOp {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → TransferOp n) : TransferOp n :=
  s.toList.foldr (fun a acc ↦ TransferOp.add (f a) acc) (TransferOp.ratMul ⟨0, 1, one_ne_zero⟩)

private lemma foldr_add_sum {n : ℕ} {α : Type*} (E : TransferOp n → ℂ)
    (h0 : E (TransferOp.ratMul ⟨0, 1, one_ne_zero⟩) = 0)
    (hadd : ∀ a b, E (TransferOp.add a b) = E a + E b)
    (s : Finset α) (f : α → TransferOp n) : E (finsetSumTransferOp s f) = ∑ a ∈ s, E (f a) := by
  have hl : ∀ l : List α, E (l.foldr (fun a ↦ TransferOp.add (f a))
      (TransferOp.ratMul ⟨0, 1, one_ne_zero⟩)) = (l.map fun a ↦ E (f a)).sum := fun l ↦ by
    induction l with | nil => exact h0 | cons a l ih => simp [hadd, ih]
  rw [finsetSumTransferOp, hl]
  change ((s.toList.map fun a ↦ E (f a) : List ℂ) : Multiset ℂ).sum = _
  rw [← Multiset.map_coe, Finset.coe_toList]; rfl

private lemma usedSwaps_finsetSum_empty {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → TransferOp n) (hf : ∀ a ∈ s, (f a).usedSwaps = ∅) :
    (finsetSumTransferOp s f).usedSwaps = ∅ := by
  have hl : ∀ l : List α, (∀ a ∈ l, (f a).usedSwaps = ∅) →
      (l.foldr (fun a ↦ TransferOp.add (f a))
        (TransferOp.ratMul ⟨0, 1, one_ne_zero⟩)).usedSwaps = ∅ := fun l ↦ by
    induction l with | nil => exact fun _ ↦ rfl | cons a l ih =>
      intro h; change (f a).usedSwaps ∪ _ = ∅
      rw [h a List.mem_cons_self, ih fun b hb ↦ h b (List.mem_cons_of_mem a hb), Set.empty_union]
  exact hl s.toList fun a ha ↦ hf a (Finset.mem_toList.mp ha)

private lemma mem_denoms_finsetSum {n : ℕ} {α : Type*} (s : Finset α) (f : α → TransferOp n)
    {p : MvPolynomial (Fin n) ℂ} (hp : p ∈ (finsetSumTransferOp s f).denoms) :
    p = 1 ∨ ∃ a ∈ s, p ∈ (f a).denoms := by
  have hl : ∀ l : List α, p ∈ (l.foldr (fun a ↦ TransferOp.add (f a))
      (TransferOp.ratMul ⟨0, 1, one_ne_zero⟩)).denoms → p = 1 ∨ ∃ a ∈ l, p ∈ (f a).denoms :=
    fun l ↦ by
      induction l with | nil => exact fun h ↦ Or.inl (Finset.mem_singleton.mp
        (h : p ∈ ({(1 : MvPolynomial (Fin n) ℂ)} : Finset _))) | cons a l ih =>
        intro h; rcases Finset.mem_union.mp (h : p ∈ (f a).denoms ∪ _) with hfa | htl
        · exact Or.inr ⟨a, List.mem_cons_self, hfa⟩
        · exact (ih htl).elim Or.inl fun ⟨b, hb, hfb⟩ ↦ Or.inr ⟨b, List.mem_cons_of_mem a hb, hfb⟩
  exact (hl s.toList hp).elim Or.inl fun ⟨a, ha, hfa⟩ ↦ Or.inr ⟨a, Finset.mem_toList.mp ha, hfa⟩

/-- Explicit `TransferOp` AST realization of `diffOpY I` / `grnDiffOp I r`. -/
noncomputable def diffOpTransferOp {n : ℕ} (I : Finset (Fin n)) : TransferOp n :=
  finsetSumTransferOp I fun i ↦ TransferOp.comp
    (TransferOp.ratMul ⟨1, ∏ j ∈ I.erase i, (MvPolynomial.X j - MvPolynomial.X i),
      Finset.prod_ne_zero_iff.mpr fun j hj h ↦ by
        classical
        have hev := congrArg (MvPolynomial.eval (Pi.single j (1 : ℂ))) h
        simp [Ne.symm (Finset.ne_of_mem_erase hj)] at hev⟩) (TransferOp.pderiv i)
theorem diffOpTransferOp_evalY {n : ℕ} (I : Finset (Fin n)) (η : (Fin n → ℂ) → ℂ)
    (y : Fin n → ℂ) : TransferOp.evalY (diffOpTransferOp I) η y = diffOpY I η y := by
  rw [diffOpTransferOp, foldr_add_sum (fun L ↦ TransferOp.evalY L η y)
    (by simp [RatMultiplier.eval_def]) (fun _ _ ↦ rfl), diffOpY_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [TransferOp.evalY_comp, TransferOp.evalY_ratMul, TransferOp.evalY_pderiv,
      RatMultiplier.eval_def, map_one, map_prod, map_sub, MvPolynomial.eval_X]; ring
theorem diffOpTransferOp_evalX (r : ℕ) {n : ℕ} (I : Finset (Fin n)) (φ : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℂ) : TransferOp.evalX r (diffOpTransferOp I) φ x = grnDiffOp I r φ x := by
  rw [diffOpTransferOp, foldr_add_sum (fun L ↦ TransferOp.evalX r L φ x)
    (by simp [RatMultiplier.eval_def]) (fun _ _ ↦ rfl), grnDiffOp_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [TransferOp.evalX_comp, TransferOp.evalX_ratMul, TransferOp.evalX_pderiv,
      RatMultiplier.eval_def, map_one, map_prod, map_sub, MvPolynomial.eval_X, powVec_apply]; ring
theorem diffOpTransferOp_swapSubgroup {n : ℕ} (I : Finset (Fin n)) :
    (diffOpTransferOp I).swapSubgroup = ⊥ := by
  change Subgroup.closure (finsetSumTransferOp I _).usedSwaps = ⊥
  rw [usedSwaps_finsetSum_empty I _ fun i _ ↦ Set.empty_union _, Subgroup.closure_empty]
theorem diffOpTransferOp_denoms_ne_zero {n : ℕ} {I : Finset (Fin n)} {y : Fin n → ℂ}
    (hy : Set.InjOn y I) : ∀ q ∈ (diffOpTransferOp I).denoms, MvPolynomial.eval y q ≠ 0 := by
  intro q hq; rw [diffOpTransferOp] at hq
  rcases mem_denoms_finsetSum I _ hq with rfl | ⟨i, hi, hqi⟩
  · simp
  · change q ∈ ({∏ j ∈ I.erase i, (MvPolynomial.X j - MvPolynomial.X i)} : Finset _) ∪ ∅ at hqi
    rw [Finset.union_empty, Finset.mem_singleton] at hqi; rw [hqi, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
      simp only [map_sub, MvPolynomial.eval_X]
      exact sub_ne_zero.mpr fun h ↦ Finset.ne_of_mem_erase hj (hy (Finset.mem_of_mem_erase hj) hi h)

/-- Explicit `TransferOp` AST realization of `dividedDiffY i j` / `grnDividedDiff r i j`. -/
noncomputable def dividedDiffTransferOp {n : ℕ} (i j : Fin n) : TransferOp n :=
  if hij : i = j then TransferOp.ratMul ⟨0, 1, one_ne_zero⟩
  else
    have hne : MvPolynomial.X i - MvPolynomial.X j ≠ (0 : MvPolynomial (Fin n) ℂ) := fun h ↦ by
      classical
      have hev := congrArg (MvPolynomial.eval (Pi.single i (1 : ℂ))) h
      simp [Ne.symm hij] at hev
    TransferOp.add (TransferOp.ratMul ⟨1, MvPolynomial.X i - MvPolynomial.X j, hne⟩)
      (TransferOp.comp (TransferOp.ratMul ⟨-1, MvPolynomial.X i - MvPolynomial.X j, hne⟩)
        (TransferOp.swap i j))
theorem dividedDiffTransferOp_evalY {n : ℕ} (i j : Fin n) (η : (Fin n → ℂ) → ℂ)
    (y : Fin n → ℂ) : TransferOp.evalY (dividedDiffTransferOp i j) η y = dividedDiffY i j η y := by
  rw [dividedDiffY_def, dividedDiffTransferOp]; split_ifs with hij
  · subst hij; simp [RatMultiplier.eval_def]
  · simp [RatMultiplier.eval_def]; ring
theorem dividedDiffTransferOp_evalX (r : ℕ) {n : ℕ} (i j : Fin n) (φ : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℂ) :
    TransferOp.evalX r (dividedDiffTransferOp i j) φ x = grnDividedDiff r i j φ x := by
  rw [grnDividedDiff_def, dividedDiffTransferOp]; split_ifs with hij
  · subst hij; simp [RatMultiplier.eval_def]
  · simp [RatMultiplier.eval_def, powVec_apply]; ring
theorem dividedDiffTransferOp_swapSubgroup {n : ℕ} (i j : Fin n) :
    (dividedDiffTransferOp i j).swapSubgroup ≤ Subgroup.closure {Equiv.swap i j} := by
  rw [dividedDiffTransferOp]; split_ifs
  · change Subgroup.closure ∅ ≤ _; rw [Subgroup.closure_empty]; exact bot_le
  · change Subgroup.closure (∅ ∪ (∅ ∪ {Equiv.swap i j})) ≤ _; simp
theorem dividedDiffTransferOp_denoms_ne_zero {n : ℕ} {i j : Fin n} {y : Fin n → ℂ}
    (hy : i ≠ j → y i ≠ y j) :
    ∀ q ∈ (dividedDiffTransferOp i j).denoms, MvPolynomial.eval y q ≠ 0 := by
  intro q hq; rw [dividedDiffTransferOp] at hq; split_ifs at hq with hij
  · rw [Finset.mem_singleton.mp (hq : q ∈ ({(1 : MvPolynomial (Fin n) ℂ)} : Finset _))]; simp
  · change q ∈ ({MvPolynomial.X i - MvPolynomial.X j} : Finset _) ∪
      ({MvPolynomial.X i - MvPolynomial.X j} ∪ ∅) at hq
    simp only [Finset.union_empty, Finset.union_idempotent, Finset.mem_singleton] at hq
    rw [hq]; simpa using sub_ne_zero.mpr (hy hij)

/-- Explicit `TransferOp` AST realization of `symmDiffOpY d` / `grnSymmDiffOp d r`. -/
noncomputable def symmDiffTransferOp (d : ℕ) {n : ℕ} : TransferOp n :=
  TransferOp.comp (TransferOp.ratMul ⟨MvPolynomial.C (d.factorial : ℂ), 1, one_ne_zero⟩)
    (finsetSumTransferOp ((Finset.univ : Finset (Fin n)).powersetCard d) diffOpTransferOp)
theorem symmDiffTransferOp_evalY (d : ℕ) {n : ℕ} (η : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) :
    TransferOp.evalY (symmDiffTransferOp d) η y = symmDiffOpY d η y := by
  rw [symmDiffTransferOp, TransferOp.evalY_comp, TransferOp.evalY_ratMul, RatMultiplier.eval_def,
    MvPolynomial.eval_C, map_one, div_one, foldr_add_sum (fun L ↦ TransferOp.evalY L η y)
      (by simp [RatMultiplier.eval_def]) (fun _ _ ↦ rfl), symmDiffOpY_def]
  congr 1; exact Finset.sum_congr rfl fun I _ ↦ diffOpTransferOp_evalY I η y
theorem symmDiffTransferOp_evalX (d r : ℕ) {n : ℕ} (φ : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    TransferOp.evalX r (symmDiffTransferOp d) φ x = grnSymmDiffOp d r φ x := by
  rw [symmDiffTransferOp, TransferOp.evalX_comp, TransferOp.evalX_ratMul, RatMultiplier.eval_def,
    MvPolynomial.eval_C, map_one, div_one, foldr_add_sum (fun L ↦ TransferOp.evalX r L φ x)
      (by simp [RatMultiplier.eval_def]) (fun _ _ ↦ rfl), grnSymmDiffOp_def]
  congr 1; exact Finset.sum_congr rfl fun I _ ↦ diffOpTransferOp_evalX r I φ x
theorem symmDiffTransferOp_swapSubgroup (d : ℕ) {n : ℕ} :
    (symmDiffTransferOp d (n := n)).swapSubgroup = ⊥ := by
  change Subgroup.closure ((∅ : Set _) ∪ (finsetSumTransferOp _ _).usedSwaps) = ⊥
  rw [usedSwaps_finsetSum_empty _ _ fun I _ ↦ by
    rw [diffOpTransferOp]; exact usedSwaps_finsetSum_empty I _ fun i _ ↦ Set.empty_union _,
    Set.empty_union, Subgroup.closure_empty]
theorem symmDiffTransferOp_denoms_ne_zero (d : ℕ) {n : ℕ} {y : Fin n → ℂ}
    (hy : Function.Injective y) :
    ∀ q ∈ (symmDiffTransferOp d (n := n)).denoms, MvPolynomial.eval y q ≠ 0 := by
  intro q hq; rw [symmDiffTransferOp] at hq
  rcases Finset.mem_union.mp (hq : q ∈ ({(1 : MvPolynomial (Fin n) ℂ)} : Finset _) ∪ _) with h1 | h2
  · rw [Finset.mem_singleton.mp h1]; simp
  · rcases mem_denoms_finsetSum _ _ h2 with rfl | ⟨I, _, hI⟩
    · simp
    · exact diffOpTransferOp_denoms_ne_zero hy.injOn q hI

/-- Coordinates of `distinctSnDomain n` are injective; `powVec r` maps `Ω'` into `Y'`. -/
theorem injective_of_mem_distinctSnDomain {n : ℕ} {y : Fin n → ℂ} (hy : y ∈ distinctSnDomain n) :
    Function.Injective y := fun i j hij ↦ by_contra fun hne ↦ hy.2 i j hne hij
theorem powVec_mem_distinctSnDomain_of_mem_distinctPowDomain {n r : ℕ} {x : Fin n → ℂ}
    (hx : x ∈ distinctPowDomain n r) : powVec r x ∈ distinctSnDomain n :=
  ⟨fun i ↦ pow_ne_zero r (hx.1 i), fun i j hij ↦ hx.2 i j hij⟩
theorem diffOpTransferOp_denoms_ne_zero_of_mem_distinctSnDomain {n : ℕ} (I : Finset (Fin n))
    {y : Fin n → ℂ} (hy : y ∈ distinctSnDomain n) : ∀ q ∈ (diffOpTransferOp I).denoms,
    MvPolynomial.eval y q ≠ 0 :=
  diffOpTransferOp_denoms_ne_zero (injective_of_mem_distinctSnDomain hy).injOn
theorem dividedDiffTransferOp_denoms_ne_zero_of_mem_distinctSnDomain {n : ℕ} (i j : Fin n)
    {y : Fin n → ℂ} (hy : y ∈ distinctSnDomain n) : ∀ q ∈ (dividedDiffTransferOp i j).denoms,
    MvPolynomial.eval y q ≠ 0 := dividedDiffTransferOp_denoms_ne_zero (hy.2 i j)
theorem symmDiffTransferOp_denoms_ne_zero_of_mem_distinctSnDomain (d : ℕ) {n : ℕ} {y : Fin n → ℂ}
    (hy : y ∈ distinctSnDomain n) : ∀ q ∈ (symmDiffTransferOp d (n := n)).denoms,
    MvPolynomial.eval y q ≠ 0 :=
  symmDiffTransferOp_denoms_ne_zero d (injective_of_mem_distinctSnDomain hy)
theorem diffOpTransferOp_denoms_ne_zero_of_mem_distinctPowDomain {n r : ℕ} (I : Finset (Fin n))
    {x : Fin n → ℂ} (hx : x ∈ distinctPowDomain n r) :
    ∀ q ∈ (diffOpTransferOp I).denoms, MvPolynomial.eval (powVec r x) q ≠ 0 :=
  diffOpTransferOp_denoms_ne_zero_of_mem_distinctSnDomain I
    (powVec_mem_distinctSnDomain_of_mem_distinctPowDomain hx)
theorem dividedDiffTransferOp_denoms_ne_zero_of_mem_distinctPowDomain {n r : ℕ} (i j : Fin n)
    {x : Fin n → ℂ} (hx : x ∈ distinctPowDomain n r) :
    ∀ q ∈ (dividedDiffTransferOp i j).denoms, MvPolynomial.eval (powVec r x) q ≠ 0 :=
  dividedDiffTransferOp_denoms_ne_zero_of_mem_distinctSnDomain i j
    (powVec_mem_distinctSnDomain_of_mem_distinctPowDomain hx)
theorem symmDiffTransferOp_denoms_ne_zero_of_mem_distinctPowDomain (d : ℕ) {n r : ℕ}
    {x : Fin n → ℂ} (hx : x ∈ distinctPowDomain n r) :
    ∀ q ∈ (symmDiffTransferOp d (n := n)).denoms, MvPolynomial.eval (powVec r x) q ≠ 0 :=
  symmDiffTransferOp_denoms_ne_zero_of_mem_distinctSnDomain d
    (powVec_mem_distinctSnDomain_of_mem_distinctPowDomain hx)

end OperatorsAndTransfer

section Section4GeneratorsAndDividedDiff

/-- Splitting identity $E_h(x_{\mathbb{N}_n}) = \sum_{l=0}^h E_l(x_I) E_{h-l}(x_{I^c})$ over any
commutative semiring and evaluated at $x \in \mathbb{C}^n$. -/
theorem lem_lem2_grnEsymm_split_poly {n : ℕ} (I : Finset (Fin n)) (R : Type*) [CommSemiring R]
    (r h : ℕ) : grnEsymm n R r h =
      ∑ l ∈ Finset.range (h + 1), grnEsymmSubset I R r l * grnEsymmSubset Iᶜ R r (h - l) :=
  grnEsymm_eq_sum_grnEsymmSubset I R r h
theorem lem_lem2_grnEsymm_split {n : ℕ} (I : Finset (Fin n)) (r h : ℕ) (x : Fin n → ℂ) :
    MvPolynomial.eval x (grnEsymm n ℂ r h) = ∑ l ∈ Finset.range (h + 1),
      MvPolynomial.eval x (grnEsymmSubset I ℂ r l) *
        MvPolynomial.eval x (grnEsymmSubset Iᶜ ℂ r (h - l)) := by
  rw [lem_lem2_grnEsymm_split_poly I ℂ r h, map_sum]; simp only [map_mul]

/-- For nonempty $I \subseteq \mathbb{N}_n$, $r \ge 1$, and $x \in \Omega$ with $(x_i^r)_{i \in I}$
pairwise distinct, $\mathcal{D}_I E_l(x_I) = \delta_{l, |I|}$. -/
theorem lem_lem3_grnDiffOp_grnEsymmSubset {n r : ℕ} (hr : 1 ≤ r) {I : Finset (Fin n)}
    (hI : I.Nonempty) (l : ℕ) {x : Fin n → ℂ} (hx : x ∈ regularDomain n)
    (hinj : Set.InjOn (powVec r x) I) :
    grnDiffOp I r (fun z ↦ MvPolynomial.eval z (grnEsymmSubset I ℂ r l)) x =
      if l = I.card then 1 else 0 := by
  let η : (Fin n → ℂ) → ℂ := fun y ↦ MvPolynomial.eval y (esymmSubset I ℂ l)
  have hη : DifferentiableOn ℂ η Set.univ := fun y _ ↦
    (MvPolynomial.hasFDerivAt_eval _ y).differentiableAt.differentiableWithinAt
  have htr := TransferOp.transfer_principle hr (diffOpTransferOp I) isOpen_univ hη hx
    (fun _ _ ↦ Set.mem_univ _) fun q hq σ hσ ↦ by
      rw [diffOpTransferOp_swapSubgroup I, Subgroup.mem_bot] at hσ
      exact hσ ▸ diffOpTransferOp_denoms_ne_zero hinj q hq
  rw [diffOpTransferOp_evalX, diffOpTransferOp_evalY] at htr
  rw [show (fun z ↦ MvPolynomial.eval z (grnEsymmSubset I ℂ r l)) = fun z ↦ η (powVec r z) from
    funext fun z ↦ eval_grnEsymmSubset I r l z, htr]
  exact fact_C_diffOpY_esymmSubset hI l hinj

private lemma deltaOp_grnEsymmSubset_compl {n r : ℕ} {I : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ I) (m : ℕ) (x : Fin n → ℂ) :
    deltaOp r i (fun z ↦ MvPolynomial.eval z (grnEsymmSubset Iᶜ ℂ r m)) x = 0 := by
  have hconst : (fun t ↦ MvPolynomial.eval (Function.update x i t)
      (grnEsymmSubset Iᶜ ℂ r m)) = fun _ ↦ MvPolynomial.eval x (grnEsymmSubset Iᶜ ℂ r m) := by
    ext t; simp only [eval_grnEsymmSubset, esymmSubset_def, map_sum, map_prod, MvPolynomial.eval_X,
      powVec_apply]
    exact Finset.sum_congr rfl fun s hs ↦ Finset.prod_congr rfl fun j hj ↦ by
      have hj_ne : j ≠ i := fun h ↦ Finset.notMem_compl.mpr hi
        ((Finset.mem_powersetCard.mp hs).1 (h ▸ hj))
      simp [Function.update_of_ne hj_ne]
  rw [deltaOp_def, partialDeriv_def, hconst, deriv_const, mul_zero]
private lemma differentiableAt_update_eval {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℂ)
    (x : Fin n → ℂ) :
    DifferentiableAt ℂ (fun t ↦ MvPolynomial.eval (Function.update x i t) p) (x i) :=
  differentiableAt_update i (MvPolynomial.hasFDerivAt_eval p x).differentiableAt

/-- For nonempty $I \subseteq \mathbb{N}_n$, $r \ge 1$, and $x \in \Omega$ with $(x_i^r)_{i \in I}$
pairwise distinct, $\mathcal{D}_I E_h = E_{h - |I|}(x_{I^c})$ if $|I| \le h$ and $0$
otherwise. -/
theorem cor_cor4_grnDiffOp_grnEsymm {n r : ℕ} (hr : 1 ≤ r) {I : Finset (Fin n)}
    (hI : I.Nonempty) (h : ℕ) {x : Fin n → ℂ} (hx : x ∈ regularDomain n)
    (hinj : Set.InjOn (powVec r x) I) :
    grnDiffOp I r (fun z ↦ MvPolynomial.eval z (grnEsymm n ℂ r h)) x =
      if I.card ≤ h then MvPolynomial.eval x (grnEsymmSubset Iᶜ ℂ r (h - I.card)) else 0 := by
  let EI (l : ℕ) (z : Fin n → ℂ) := MvPolynomial.eval z (grnEsymmSubset I ℂ r l)
  let EIc (l : ℕ) (z : Fin n → ℂ) := MvPolynomial.eval z (grnEsymmSubset Iᶜ ℂ r l)
  have hdelta : ∀ i ∈ I, deltaOp r i (fun z ↦ MvPolynomial.eval z (grnEsymm n ℂ r h)) x =
      ∑ l ∈ Finset.range (h + 1), deltaOp r i (EI l) x * EIc (h - l) x := by
    intro i hi
    have hdiff_l : ∀ l : ℕ, DifferentiableAt ℂ
        (fun t ↦ EI l (Function.update x i t) * EIc (h - l) (Function.update x i t)) (x i) :=
      fun l ↦ (differentiableAt_update_eval i _ x).mul (differentiableAt_update_eval i _ x)
    rw [show (fun z ↦ MvPolynomial.eval z (grnEsymm n ℂ r h)) = fun z ↦ ∑ l ∈ Finset.range (h + 1),
        EI l z * EIc (h - l) z from funext fun z ↦ lem_lem2_grnEsymm_split I r h z,
      deltaOp_def, partialDeriv_def, show (fun t ↦ ∑ l ∈ Finset.range (h + 1),
          EI l (Function.update x i t) * EIc (h - l) (Function.update x i t)) =
        ∑ l ∈ Finset.range (h + 1), fun t ↦
          EI l (Function.update x i t) * EIc (h - l) (Function.update x i t) from by ext t; simp,
      deriv_sum fun l _ ↦ hdiff_l l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hmul := deltaOp_mul (r := r) i (f := EI l) (g := EIc (h - l))
      (differentiableAt_update_eval i _ x) (differentiableAt_update_eval i _ x)
    rw [deltaOp_grnEsymmSubset_compl hi (h - l) x, mul_zero, add_zero] at hmul
    rw [← hmul, deltaOp_def, partialDeriv_def]
  rw [grnDiffOp_def, Finset.sum_congr rfl fun i hi ↦ by rw [hdelta i hi]]
  simp_rw [Finset.sum_div]; rw [Finset.sum_comm]
  simp_rw [mul_div_right_comm, ← Finset.sum_mul, ← grnDiffOp_def]
  rw [Finset.sum_congr rfl fun l _ ↦ by rw [lem_lem3_grnDiffOp_grnEsymmSubset hr hI l hx hinj]]
  split_ifs with hle
  · rw [Finset.sum_eq_single I.card (fun l _ hl ↦ by simp [hl])
      (fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hmem)]; simp [EIc]
  · exact Finset.sum_eq_zero fun l hl ↦ by
      have hl_lt : l < h + 1 := Finset.mem_range.mp hl; simp [show l ≠ I.card by omega]

/-- For $i \notin I$, $j \in I$, $r \ge 1$, and a $G(r, n)$-invariant holomorphic function $\phi$
on $\Omega'$, $\delta_{ij} \mathcal{D}_I \phi = \mathcal{D}_{I \cup \{i\}} \phi$ on $\Omega'$. -/
theorem prop_prop5_grnDividedDiff_grnDiffOp {n r : ℕ} (hr : 1 ≤ r) {I : Finset (Fin n)}
    {i j : Fin n} (hi : i ∉ I) (hj : j ∈ I) {φ : (Fin n → ℂ) → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (distinctPowDomain n r))
    (hφ_inv : IsGrnInvariantOn (distinctPowDomain n r) r φ) {x : Fin n → ℂ}
    (hx : x ∈ distinctPowDomain n r) :
    grnDividedDiff r i j (grnDiffOp I r φ) x = grnDiffOp (insert i I) r φ x := by
  obtain ⟨hη_diff, hη_symm, hφ_eq, _⟩ := holomorphic_descent_distinctPowDomain hr hφ_inv hφ_diff
  let η : (Fin n → ℂ) → ℂ := descendToSn r φ
  let L₁ : TransferOp n := TransferOp.comp (dividedDiffTransferOp i j) (diffOpTransferOp I)
  have hnhds : ∀ z ∈ distinctPowDomain n r, φ =ᶠ[nhds z] fun w ↦ η (powVec r w) := fun z hz ↦
    Filter.eventually_of_mem ((isOpen_distinctPowDomain n r).mem_nhds hz) fun w hw ↦ hφ_eq w hw
  have hx_swap : (fun k ↦ x (Equiv.swap i j k)) ∈ distinctPowDomain n r := by
    simpa [ComplexReflectionGroup.permLinearEquiv_apply, Equiv.symm_swap] using
      isGrnStable_distinctPowDomain n r _ (permLinearEquiv_mem_grnGroup (Equiv.swap i j)) x hx
  have hy : powVec r x ∈ distinctSnDomain n :=
    powVec_mem_distinctSnDomain_of_mem_distinctPowDomain hx
  have horb : ∀ σ : Equiv.Perm (Fin n), (fun k ↦ powVec r x (σ⁻¹ k)) ∈ distinctSnDomain n :=
    fun σ ↦ ⟨fun k ↦ hy.1 (σ⁻¹ k), fun a b hab ↦ hy.2 (σ⁻¹ a) (σ⁻¹ b) (σ⁻¹.injective.ne hab)⟩
  have htr₁ := TransferOp.transfer_principle hr L₁ (isOpen_distinctSnDomain n) hη_diff hx.1
    (fun σ _ ↦ horb σ) fun q hq σ _ ↦ (Finset.mem_union.mp (hq : q ∈
      (dividedDiffTransferOp i j).denoms ∪ (diffOpTransferOp I).denoms)).elim
        (dividedDiffTransferOp_denoms_ne_zero_of_mem_distinctSnDomain i j (horb σ) q)
        (diffOpTransferOp_denoms_ne_zero_of_mem_distinctSnDomain I (horb σ) q)
  have htr₂ := TransferOp.transfer_principle hr (diffOpTransferOp (insert i I))
    (isOpen_distinctSnDomain n) hη_diff hx.1 (fun σ _ ↦ horb σ) fun q hq σ _ ↦
      diffOpTransferOp_denoms_ne_zero_of_mem_distinctSnDomain (insert i I) (horb σ) q hq
  simp only [L₁, TransferOp.evalX_comp, TransferOp.evalY_comp, dividedDiffTransferOp_evalX,
    dividedDiffTransferOp_evalY] at htr₁
  rw [show TransferOp.evalX r (diffOpTransferOp I) (fun w ↦ η (powVec r w)) =
      grnDiffOp I r (fun w ↦ η (powVec r w)) from funext fun z ↦ diffOpTransferOp_evalX r I _ z,
    show TransferOp.evalY (diffOpTransferOp I) η = diffOpY I η from
      funext fun z ↦ diffOpTransferOp_evalY I η z] at htr₁
  rw [grnDividedDiff_def, grnDiffOp_congr_nhds I r (hnhds x hx),
    grnDiffOp_congr_nhds I r (hnhds _ hx_swap), ← grnDividedDiff_def,
    grnDiffOp_congr_nhds (insert i I) r (hnhds x hx), htr₁,
    fact_E_dividedDiffY_diffOpY hi hj (isOpen_distinctSnDomain n) hη_symm hy
      (injective_of_mem_distinctSnDomain hy).injOn,
    ← diffOpTransferOp_evalY (insert i I), ← htr₂, diffOpTransferOp_evalX]

end Section4GeneratorsAndDividedDiff

section Section5SymmetrizedAndLeibniz

/-- An operator $T$ on functions $\mathbb{C}^n \to \mathbb{C}$ is $G(r, n)$-symmetric on $U$
if $T(g \cdot \phi)(x) = (g \cdot (T \phi))(x)$ for all $g \in G(r, n)$, $\phi$, and $x \in U$,
where $(g \cdot \psi)(x) := \psi(g^{-1} x)$. -/
def IsGrnSymmetricOpOn {n : ℕ} (U : Set (Fin n → ℂ)) (r : ℕ)
    (T : ((Fin n → ℂ) → ℂ) → (Fin n → ℂ) → ℂ) : Prop :=
  ∀ g ∈ grnGroup n r, ∀ (φ : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ),
    x ∈ U → T (fun z ↦ φ (g⁻¹ z)) x = T φ (g⁻¹ x)
@[simp, grind =] theorem isGrnSymmetricOpOn_iff {n : ℕ} {U : Set (Fin n → ℂ)} {r : ℕ}
    {T : ((Fin n → ℂ) → ℂ) → (Fin n → ℂ) → ℂ} : IsGrnSymmetricOpOn U r T ↔
      ∀ g ∈ grnGroup n r, ∀ (φ : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ),
        x ∈ U → T (fun z ↦ φ (g⁻¹ z)) x = T φ (g⁻¹ x) := Iff.rfl

private lemma deriv_comp_const_mul {c : ℂ} (hc : c ≠ 0) (f : ℂ → ℂ) (a : ℂ) :
    deriv (fun t ↦ f (c * t)) a = c * deriv f (c * a) := by
  by_cases hf : DifferentiableAt ℂ f (c * a)
  · have hd := (hf.hasDerivAt.comp a
      (((hasDerivAt_id' a).const_mul c).congr_deriv (mul_one c))).deriv
    exact (hd : deriv (fun t ↦ f (c * t)) a = deriv f (c * a) * c).trans (mul_comm _ _)
  · have hg : ¬ DifferentiableAt ℂ (fun t ↦ f (c * t)) a := fun h ↦ hf <| by
      have h' : DifferentiableAt ℂ (fun t ↦ f (c * t)) (c⁻¹ * (c * a)) := by
        rwa [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      exact ((h'.comp (c * a) ((hasDerivAt_id' _).const_mul c⁻¹).differentiableAt :
        DifferentiableAt ℂ (fun w ↦ f (c * (c⁻¹ * w))) (c * a))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [← mul_assoc, mul_inv_cancel₀ hc])
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hf, mul_zero]

/-- Invariance of $\Delta_i$ under the toric subgroup $\mu_r^n$. -/
theorem deltaOp_diagLinearEquiv {n r : ℕ} (hr : 1 ≤ r) (u : Fin n → rootsOfUnity r ℂ)
    (i : Fin n) (φ : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    let d := ComplexReflectionGroup.diagLinearEquiv fun j ↦ (u j : ℂˣ)
    deltaOp r i (fun z ↦ φ (d⁻¹ z)) x = deltaOp r i φ (d⁻¹ x) := by
  classical
  intro d; let c : Fin n → ℂ := fun j ↦ (((u j : ℂˣ)⁻¹ : ℂˣ) : ℂ)
  have hd_apply : ∀ z j, (d⁻¹ z) j = c j * z j :=
    ComplexReflectionGroup.diagLinearEquiv_symm_apply fun j ↦ (u j : ℂˣ)
  have hup : ∀ t : ℂ, d⁻¹ (Function.update x i t) = Function.update (d⁻¹ x) i (c i * t) :=
    fun t ↦ funext fun j ↦ by
      rw [hd_apply]; by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, hd_apply x j]
  have hci_pow : c i ^ r = 1 := by
    dsimp [c]; rw [Units.val_inv_eq_inv_val, inv_pow, ← Units.val_pow_eq_pow_val,
      (mem_rootsOfUnity r (u i : ℂˣ)).mp (u i).2, Units.val_one, inv_one]
  have hpderiv : partialDeriv i (fun z ↦ φ (d⁻¹ z)) x = c i * partialDeriv i φ (d⁻¹ x) := by
    rw [partialDeriv_def, partialDeriv_def]; simp_rw [hup]; rw [hd_apply x i]
    exact deriv_comp_const_mul (Units.ne_zero _) (fun s ↦ φ (Function.update (d⁻¹ x) i s)) (x i)
  have hinv_eq : ((r : ℂ) * (d⁻¹ x i) ^ (r - 1))⁻¹ = c i * ((r : ℂ) * x i ^ (r - 1))⁻¹ := by
    rw [hd_apply x i, mul_pow, mul_left_comm (r : ℂ), mul_inv,
      inv_eq_of_mul_eq_one_right (by rw [← pow_succ, Nat.sub_add_cancel hr, hci_pow]), mul_comm]
  rw [deltaOp_def, deltaOp_def, hpderiv, hinv_eq]; ring

/-- Covariance of $\Delta_i$ under $S_n$:
$\Delta_i(\sigma \cdot \phi)(x) = \Delta_{\sigma^{-1}(i)}\phi(\sigma^{-1} \cdot x)$. -/
theorem deltaOp_permLinearEquiv {n r : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (φ : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    let p := ComplexReflectionGroup.permLinearEquiv (R := ℂ) σ
    deltaOp r i (fun z ↦ φ (p⁻¹ z)) x = deltaOp r (σ⁻¹ i) φ (p⁻¹ x) := by
  classical
  intro p; have hp_apply : ∀ z k, (p⁻¹ z) k = z (σ k) :=
    ComplexReflectionGroup.permLinearEquiv_symm_apply σ
  have hup : ∀ t : ℂ, p⁻¹ (Function.update x i t) = Function.update (p⁻¹ x) (σ⁻¹ i) t :=
    fun t ↦ funext fun k ↦ by
      rw [hp_apply]; by_cases hk : k = σ⁻¹ i
      · subst hk; simp
      · have hsk : σ k ≠ i := fun h ↦ hk (by rw [← h]; simp)
        rw [Function.update_of_ne hsk, Function.update_of_ne hk, hp_apply]
  have hxi : p⁻¹ x (σ⁻¹ i) = x i := by rw [hp_apply]; simp
  rw [deltaOp_def, deltaOp_def, partialDeriv_def, partialDeriv_def, hxi]; simp_rw [hup]

/-- Toric invariance of $\mathcal{D}_I$. -/
theorem grnDiffOp_diagLinearEquiv {n r : ℕ} (hr : 1 ≤ r) (I : Finset (Fin n))
    (u : Fin n → rootsOfUnity r ℂ) (φ : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    let d := ComplexReflectionGroup.diagLinearEquiv fun j ↦ (u j : ℂˣ)
    grnDiffOp I r (fun z ↦ φ (d⁻¹ z)) x = grnDiffOp I r φ (d⁻¹ x) := by
  intro d; have hpow : ∀ j : Fin n, (d⁻¹ x) j ^ r = x j ^ r := fun j ↦ by
    change (d.symm x j) ^ r = x j ^ r
    rw [ComplexReflectionGroup.diagLinearEquiv_symm_apply, mul_pow, Units.val_inv_eq_inv_val,
      inv_pow, ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity r (u j : ℂˣ)).mp (u j).2,
      Units.val_one, inv_one, one_mul]
  rw [grnDiffOp_def, grnDiffOp_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deltaOp_diagLinearEquiv hr u i φ x]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [hpow j, hpow i]

/-- Permutation covariance of $\mathcal{D}_I$:
$\mathcal{D}_I(\sigma \cdot \phi)(x) = \mathcal{D}_{\sigma^{-1}(I)}\phi(\sigma^{-1} \cdot x)$. -/
theorem grnDiffOp_permLinearEquiv {n r : ℕ} (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (φ : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    let p := ComplexReflectionGroup.permLinearEquiv (R := ℂ) σ
    grnDiffOp I r (fun z ↦ φ (p⁻¹ z)) x = grnDiffOp (I.map σ⁻¹.toEmbedding) r φ (p⁻¹ x) := by
  intro p; have hp_apply : ∀ k : Fin n, (p⁻¹ x) (σ⁻¹ k) = x k := fun k ↦ by
    change (p.symm x) (σ⁻¹ k) = x k; rw [ComplexReflectionGroup.permLinearEquiv_symm_apply]; simp
  rw [grnDiffOp_def, grnDiffOp_def, Finset.sum_map]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deltaOp_permLinearEquiv σ i φ x]; congr 1
  have her : (I.map σ⁻¹.toEmbedding).erase (σ⁻¹.toEmbedding i) =
      (I.erase i).map σ⁻¹.toEmbedding := by
    ext k; simp only [Finset.mem_erase, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨h1, a, ha, h2⟩ ↦ ⟨a, ⟨fun e ↦ h1 (e ▸ h2.symm), ha⟩, h2⟩,
      fun ⟨a, ⟨h1, h2⟩, h3⟩ ↦ ⟨fun e ↦ h1 (σ⁻¹.injective (h3.trans e)), a, h2, h3⟩⟩
  rw [her, Finset.prod_map]
  exact Finset.prod_congr rfl fun j _ ↦ by
    change x j ^ r - x i ^ r = (p⁻¹ x) (σ⁻¹ j) ^ r - (p⁻¹ x) (σ⁻¹ i) ^ r; rw [hp_apply, hp_apply]

/-- For $r \ge 1$, the symmetrized operator $\mathcal{D}_d$ is $G(r, n)$-symmetric on any set
$U \subseteq \mathbb{C}^n$. -/
theorem isGrnSymmetricOpOn_grnSymmDiffOp {n d r : ℕ} (hr : 1 ≤ r) (U : Set (Fin n → ℂ)) :
    IsGrnSymmetricOpOn U r (grnSymmDiffOp d r) := by
  intro g hg φ x _; rcases mem_grnGroup_iff.mp hg with ⟨u, σ, rfl⟩
  let dOp := ComplexReflectionGroup.diagLinearEquiv fun j ↦ (u j : ℂˣ)
  let pOp := ComplexReflectionGroup.permLinearEquiv (R := ℂ) σ
  have hg_fac : ComplexReflectionGroup.monomialLinearEquiv (fun j ↦ (u j : ℂˣ)) σ = dOp * pOp :=
    (ComplexReflectionGroup.diagLinearEquiv_mul_permLinearEquiv _ σ).symm
  have hinv (z : Fin n → ℂ) : (dOp * pOp)⁻¹ z = pOp⁻¹ (dOp⁻¹ z) := by rw [mul_inv_rev]; rfl
  have hd_symm : grnSymmDiffOp d r (fun z ↦ φ (pOp⁻¹ (dOp⁻¹ z))) x =
      grnSymmDiffOp d r (fun z ↦ φ (pOp⁻¹ z)) (dOp⁻¹ x) := by
    simp only [grnSymmDiffOp_def]; congr 1
    exact Finset.sum_congr rfl fun I _ ↦ grnDiffOp_diagLinearEquiv hr I u (fun z ↦ φ (pOp⁻¹ z)) x
  have hp_symm : grnSymmDiffOp d r (fun z ↦ φ (pOp⁻¹ z)) (dOp⁻¹ x) =
      grnSymmDiffOp d r φ (pOp⁻¹ (dOp⁻¹ x)) := by
    simp only [grnSymmDiffOp_def]; congr 1
    rw [Finset.sum_congr rfl fun I _ ↦ grnDiffOp_permLinearEquiv I σ φ (dOp⁻¹ x)]
    refine Finset.sum_bij' (fun I _ ↦ I.map σ⁻¹.toEmbedding) (fun J _ ↦ J.map σ.toEmbedding)
      (fun I hI ↦ by simp [(Finset.mem_powersetCard.mp hI).2])
      (fun J hJ ↦ by simp [(Finset.mem_powersetCard.mp hJ).2])
      (fun I _ ↦ by ext k; simp [Equiv.Perm.inv_def])
      (fun J _ ↦ by ext k; simp [Equiv.Perm.inv_def]) (fun _ _ ↦ rfl)
  rw [hg_fac]; simp_rw [hinv]; rw [hd_symm, hp_symm]

/-- Symmetry of $\mathcal{D}_d$ on $\Omega$ and $\Omega'$, and invariance preservation. -/
theorem isGrnSymmetricOpOn_grnSymmDiffOp_regularDomain {n d r : ℕ} (hr : 1 ≤ r) :
    IsGrnSymmetricOpOn (regularDomain n) r (grnSymmDiffOp d r) :=
  isGrnSymmetricOpOn_grnSymmDiffOp hr (regularDomain n)
theorem isGrnSymmetricOpOn_grnSymmDiffOp_distinctPowDomain {n d r : ℕ} (hr : 1 ≤ r) :
    IsGrnSymmetricOpOn (distinctPowDomain n r) r (grnSymmDiffOp d r) :=
  isGrnSymmetricOpOn_grnSymmDiffOp hr (distinctPowDomain n r)
theorem grnSymmDiffOp_preserves_isGrnInvariantOn {n d r : ℕ} (hr : 1 ≤ r)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {φ : (Fin n → ℂ) → ℂ} (hφ : IsGrnInvariantOn U r φ) :
    IsGrnInvariantOn U r (grnSymmDiffOp d r φ) := by
  intro g hg x hx
  have hsymm := isGrnSymmetricOpOn_grnSymmDiffOp (d := d) hr U g⁻¹ (Subgroup.inv_mem _ hg) φ x hx
  simp only [inv_inv] at hsymm; rw [← hsymm]
  exact grnSymmDiffOp_congr_nhds d r (Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦
    hφ g hg z hz)

/-- Action of $\mathcal{D}_d$ on $E_h$: for $r \ge 1$, $d \ge 1$, $h \le n$, and $x \in \Omega'$,
$\mathcal{D}_d E_h(x) = \frac{(n - h + d)!}{(n - h)!} E_{h - d}(x)$ if $d \le h$ and $0$
otherwise. -/
theorem prop_prop6_grnSymmDiffOp_grnEsymm {n d r : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) {h : ℕ}
    (hh : h ≤ n) {x : Fin n → ℂ} (hx : x ∈ distinctPowDomain n r) :
    grnSymmDiffOp d r (fun z ↦ MvPolynomial.eval z (grnEsymm n ℂ r h)) x =
      if d ≤ h then
        (((n - h + d).factorial : ℂ) / ((n - h).factorial : ℂ)) *
          MvPolynomial.eval x (grnEsymm n ℂ r (h - d))
      else 0 := by
  let η : (Fin n → ℂ) → ℂ := fun y ↦ MvPolynomial.eval y (MvPolynomial.esymm (Fin n) ℂ h)
  have hη : DifferentiableOn ℂ η (distinctSnDomain n) := fun y _ ↦
    (MvPolynomial.hasFDerivAt_eval _ y).differentiableAt.differentiableWithinAt
  let hy := powVec_mem_distinctSnDomain_of_mem_distinctPowDomain hx
  have htr := TransferOp.transfer_principle hr (symmDiffTransferOp d (n := n))
    (isOpen_distinctSnDomain n) hη hx.1
    (fun σ hσ ↦ by rw [symmDiffTransferOp_swapSubgroup d, Subgroup.mem_bot] at hσ; exact hσ ▸ hy)
    (fun q hq σ hσ ↦ by
      rw [symmDiffTransferOp_swapSubgroup d, Subgroup.mem_bot] at hσ
      exact hσ ▸ symmDiffTransferOp_denoms_ne_zero_of_mem_distinctPowDomain d hx q hq)
  rw [symmDiffTransferOp_evalX, symmDiffTransferOp_evalY] at htr
  rw [show (fun z ↦ MvPolynomial.eval z (grnEsymm n ℂ r h)) = fun z ↦ η (powVec r z) from
    funext fun z ↦ eval_grnEsymm n r h z, htr,
    fact_F_symmDiffOpY_esymm hd hh (injective_of_mem_distinctSnDomain hy)]
  simp only [eval_grnEsymm]

/-- Rational vector-field coefficient $g_i(x) := d! \sum_{|I| = d,\, i \in I}
\left[ r x_i^{r-1} \prod_{j \in I \setminus \{i\}} (x_j^r - x_i^r) \right]^{-1}$ in
$\mathcal{D}_d = \sum_{i=1}^n g_i(x) \partial_{x_i}$. -/
noncomputable def grnVectorFieldCoeff (d r : ℕ) {n : ℕ} (x : Fin n → ℂ) (i : Fin n) : ℂ :=
  (d.factorial : ℂ) *
    ∑ I ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun I ↦ i ∈ I),
      (((r : ℂ) * x i ^ (r - 1)) * ∏ j ∈ I.erase i, (x j ^ r - x i ^ r))⁻¹
theorem grnVectorFieldCoeff_def (d r : ℕ) {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    grnVectorFieldCoeff d r x i = (d.factorial : ℂ) *
      ∑ I ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun I ↦ i ∈ I),
        (((r : ℂ) * x i ^ (r - 1)) * ∏ j ∈ I.erase i, (x j ^ r - x i ^ r))⁻¹ := rfl

/-- Vector-field representation $\mathcal{D}_d \phi(x) = \sum_{i=1}^n g_i(x) \partial_{x_i}
\phi(x)$. -/
theorem grnSymmDiffOp_eq_sum_vectorField (d r : ℕ) {n : ℕ} (φ : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℂ) :
    grnSymmDiffOp d r φ x = ∑ i : Fin n, grnVectorFieldCoeff d r x i * partialDeriv i φ x := by
  classical
  let f (I : Finset (Fin n)) (i : Fin n) : ℂ :=
    (((r : ℂ) * x i ^ (r - 1)) * ∏ j ∈ I.erase i, (x j ^ r - x i ^ r))⁻¹ * partialDeriv i φ x
  rw [grnSymmDiffOp_def]; simp only [grnDiffOp_def]
  simp_rw [show ∀ I i, deltaOp r i φ x / ∏ j ∈ I.erase i, (x j ^ r - x i ^ r) = f I i from
    fun I i ↦ by rw [deltaOp_def, div_eq_mul_inv, mul_inv]; dsimp [f]; ring]
  rw [Finset.sum_congr rfl fun I _ ↦ show ∑ i ∈ I, f I i = ∑ i : Fin n, if i ∈ I then f I i else 0
    from by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter],
    Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_filter, grnVectorFieldCoeff_def, ← Finset.sum_mul, mul_assoc]

/-- For $d = 1$, $g_i(x) = \frac{1}{r x_i^{r-1}}$ and $\mathcal{D}_1 = \sum_{i=1}^n \Delta_i$
has empty polar locus on $\Omega$. -/
theorem grnVectorFieldCoeff_one (r : ℕ) {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    grnVectorFieldCoeff 1 r x i = ((r : ℂ) * x i ^ (r - 1))⁻¹ := by
  classical
  have hfilt : ((Finset.univ : Finset (Fin n)).powersetCard 1).filter (fun I ↦ i ∈ I) =
      {{i}} := by
    ext I; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_singleton, Finset.card_eq_one]
    exact ⟨fun ⟨⟨a, ha⟩, hi⟩ ↦ by subst ha; rw [Finset.mem_singleton.mp hi],
      fun hi ↦ ⟨⟨i, hi⟩, hi ▸ Finset.mem_singleton_self i⟩⟩
  rw [grnVectorFieldCoeff_def, hfilt, Finset.sum_singleton, Finset.erase_singleton]; simp
theorem grnSymmDiffOp_one (r : ℕ) {n : ℕ} (φ : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    grnSymmDiffOp 1 r φ x = ∑ i : Fin n, deltaOp r i φ x := by
  rw [grnSymmDiffOp_eq_sum_vectorField]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [grnVectorFieldCoeff_one, deltaOp_def]

/-- Regularity of `grnVectorFieldCoeff d r · i` on $\Omega'$ (and all of $\Omega$ for $d = 1$). -/
theorem differentiableOn_grnVectorFieldCoeff (d r : ℕ) {n : ℕ} (hr : 1 ≤ r) (i : Fin n) :
    DifferentiableOn ℂ (fun x ↦ grnVectorFieldCoeff d r x i) (distinctPowDomain n r) := by
  classical
  intro x hx
  have hterm : ∀ I ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun I ↦ i ∈ I),
      DifferentiableAt ℂ (fun z : Fin n → ℂ ↦
        (((r : ℂ) * z i ^ (r - 1)) * ∏ j ∈ I.erase i, (z j ^ r - z i ^ r))⁻¹) x := fun I _ ↦
    ((((differentiableAt_apply i x).pow (r - 1)).const_mul (r : ℂ)).mul
      (HasFDerivAt.finsetProd fun j _ ↦ (((differentiableAt_apply j x).pow r).sub
        ((differentiableAt_apply i x).pow r)).hasFDerivAt).differentiableAt).inv
      (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ (hx.1 i)))
        (Finset.prod_ne_zero_iff.mpr fun j hj ↦
          sub_ne_zero.mpr (hx.2 j i (Finset.ne_of_mem_erase hj))))
  exact (show DifferentiableAt ℂ (fun z ↦ grnVectorFieldCoeff d r z i) x from by
    simp only [grnVectorFieldCoeff_def]
    exact (DifferentiableAt.fun_sum hterm).const_mul _).differentiableWithinAt
theorem differentiableOn_grnVectorFieldCoeff_one (r : ℕ) {n : ℕ} (hr : 1 ≤ r) (i : Fin n) :
    DifferentiableOn ℂ (fun x ↦ grnVectorFieldCoeff 1 r x i) (regularDomain n) := by
  intro x hx
  rw [show (fun z ↦ grnVectorFieldCoeff 1 r z i) = fun z ↦ ((r : ℂ) * z i ^ (r - 1))⁻¹ from
    funext fun z ↦ grnVectorFieldCoeff_one r z i]
  have hd : DifferentiableAt ℂ (fun z : Fin n → ℂ ↦ (r : ℂ) * z i ^ (r - 1)) x :=
    ((differentiableAt_apply i x).pow (r - 1)).const_mul (r : ℂ)
  exact (hd.inv (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (pow_ne_zero _ (hx i)))).differentiableWithinAt

/-- Constant annihilation, scalar-multiplication linearity, additivity, and finite-sum linearity
for $\mathcal{D}_d$. -/
theorem grnSymmDiffOp_const (d r : ℕ) {n : ℕ} (c : ℂ) (x : Fin n → ℂ) :
    grnSymmDiffOp d r (fun _ ↦ c) x = 0 := by
  simp [grnSymmDiffOp_eq_sum_vectorField, partialDeriv_const]
theorem grnSymmDiffOp_smul (d r : ℕ) {n : ℕ} (c : ℂ) (φ : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    grnSymmDiffOp d r (fun z ↦ c * φ z) x = c * grnSymmDiffOp d r φ x := by
  simp only [grnSymmDiffOp_eq_sum_vectorField, partialDeriv_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
theorem grnSymmDiffOp_add (d r : ℕ) {n : ℕ} {φ η : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hφ : DifferentiableAt ℂ φ x) (hη : DifferentiableAt ℂ η x) :
    grnSymmDiffOp d r (fun z ↦ φ z + η z) x = grnSymmDiffOp d r φ x + grnSymmDiffOp d r η x := by
  simp only [grnSymmDiffOp_eq_sum_vectorField, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change grnVectorFieldCoeff d r x i * partialDeriv i (φ + η) x = _
  rw [partialDeriv_add i (differentiableAt_update i hφ) (differentiableAt_update i hη), mul_add]
theorem grnSymmDiffOp_sum (d r : ℕ) {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℂ) → ℂ) {x : Fin n → ℂ} (hf : ∀ a ∈ s, DifferentiableAt ℂ (f a) x) :
    grnSymmDiffOp d r (fun z ↦ ∑ a ∈ s, f a z) x = ∑ a ∈ s, grnSymmDiffOp d r (f a) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using grnSymmDiffOp_const d r 0 x
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [grnSymmDiffOp_add d r (hf a (Finset.mem_insert_self a s))
      (DifferentiableAt.fun_sum fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- Action of $\mathcal{D}_d$ on $\widetilde{E}_h$: for $r \ge 1$, $d \ge 1$, $h \le n$, and
$x \in \Omega'$, $\mathcal{D}_d \widetilde{E}_h(x) = \widetilde{E}_{h - d}(x)$ if $d \le h$
and $0$ otherwise. -/
theorem cor_cor7_grnSymmDiffOp_grnNormEsymm {n d r : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) {h : ℕ}
    (hh : h ≤ n) {x : Fin n → ℂ} (hx : x ∈ distinctPowDomain n r) :
    grnSymmDiffOp d r (fun z ↦ MvPolynomial.eval z (grnNormEsymm n ℂ r h)) x =
      if d ≤ h then MvPolynomial.eval x (grnNormEsymm n ℂ r (h - d)) else 0 := by
  have hsc : (fun z ↦ MvPolynomial.eval z (grnNormEsymm n ℂ r h)) =
      fun z ↦ (((n - h).factorial : ℂ) / (n.factorial : ℂ)) *
        MvPolynomial.eval z (grnEsymm n ℂ r h) := funext fun z ↦ by
    simp [eval_grnNormEsymm, eval_grnEsymm, normEsymm_of_le n ℂ hh, MvPolynomial.smul_eq_C_mul]
  rw [hsc, grnSymmDiffOp_smul, prop_prop6_grnSymmDiffOp_grnEsymm hr hd hh hx]
  split_ifs with hdh
  · rw [eval_grnNormEsymm, normEsymm_of_le n ℂ (by omega), MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.eval_C, eval_grnEsymm, show n - (h - d) = n - h + d by omega]
    field_simp [Nat.factorial_ne_zero]
  · simp

/-- General Leibniz rule for $\mathcal{D}_d$ under coordinatewise differentiability or
differentiability at `x` (without requiring invariance). -/
theorem prop_leibniz_grnSymmDiffOp_coord (d r : ℕ) {n : ℕ} {φ η : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hφ : ∀ i : Fin n, DifferentiableAt ℂ (fun t ↦ φ (Function.update x i t)) (x i))
    (hη : ∀ i : Fin n, DifferentiableAt ℂ (fun t ↦ η (Function.update x i t)) (x i)) :
    grnSymmDiffOp d r (fun z ↦ φ z * η z) x =
      grnSymmDiffOp d r φ x * η x + φ x * grnSymmDiffOp d r η x := by
  simp only [grnSymmDiffOp_eq_sum_vectorField, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [partialDeriv_mul i (hφ i) (hη i)]; ring
theorem prop_leibniz_grnSymmDiffOp (d r : ℕ) {n : ℕ} {φ η : (Fin n → ℂ) → ℂ}
    {x : Fin n → ℂ} (hφ : DifferentiableAt ℂ φ x) (hη : DifferentiableAt ℂ η x) :
    grnSymmDiffOp d r (fun z ↦ φ z * η z) x =
      grnSymmDiffOp d r φ x * η x + φ x * grnSymmDiffOp d r η x :=
  prop_leibniz_grnSymmDiffOp_coord d r
    (fun i ↦ differentiableAt_update i hφ) (fun i ↦ differentiableAt_update i hη)

private lemma grnSymmDiffOp_multiset {n d r : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d)
    (m : Multiset ℕ) (hm : ∀ p ∈ m, p ≤ n) {x : Fin n → ℂ} (hx : x ∈ distinctPowDomain n r) :
    grnSymmDiffOp d r (fun z ↦ MvPolynomial.eval z (m.map (grnNormEsymm n ℂ r)).prod) x =
      (m.map fun h ↦ if d ≤ h then
        MvPolynomial.eval x ((m.erase h).map (grnNormEsymm n ℂ r)).prod *
          MvPolynomial.eval x (grnNormEsymm n ℂ r (h - d)) else 0).sum := by
  classical
  induction m using Multiset.induction with
  | empty => simpa using grnSymmDiffOp_const d r 1 x
  | @cons a m ih =>
    let P (s : Multiset ℕ) := MvPolynomial.eval x (s.map (grnNormEsymm n ℂ r)).prod
    rw [show (fun z ↦ MvPolynomial.eval z ((a ::ₘ m).map (grnNormEsymm n ℂ r)).prod) = fun z ↦
          MvPolynomial.eval z (grnNormEsymm n ℂ r a) *
            MvPolynomial.eval z (m.map (grnNormEsymm n ℂ r)).prod from funext fun z ↦ by
          simp [Multiset.map_cons, Multiset.prod_cons, map_mul],
      prop_leibniz_grnSymmDiffOp d r (MvPolynomial.hasFDerivAt_eval _ x).differentiableAt
        (MvPolynomial.hasFDerivAt_eval _ x).differentiableAt,
      cor_cor7_grnSymmDiffOp_grnNormEsymm hr hd (hm a (Multiset.mem_cons_self a m)) hx,
      ih fun p hp ↦ hm p (Multiset.mem_cons_of_mem hp), Multiset.map_cons, Multiset.sum_cons,
      Multiset.erase_cons_head, ← Multiset.sum_map_mul_left,
      show (m.map fun h ↦ MvPolynomial.eval x (grnNormEsymm n ℂ r a) *
          if d ≤ h then P (m.erase h) * MvPolynomial.eval x (grnNormEsymm n ℂ r (h - d))
          else 0).sum = (m.map fun h ↦ if d ≤ h then P ((a ::ₘ m).erase h) *
            MvPolynomial.eval x (grnNormEsymm n ℂ r (h - d)) else 0).sum from
        congrArg Multiset.sum <| Multiset.map_congr rfl fun h hh ↦ by
          split_ifs with hdh
          · simp only [P, Multiset.erase_cons_tail_of_mem hh, Multiset.map_cons,
              Multiset.prod_cons, map_mul]; ring
          · ring]; split_ifs <;> ring

private lemma multiset_map_sum_eq_sum_count {k : ℕ} (f : ℕ → ℂ) (m : Multiset ℕ)
    (hm : ∀ p ∈ m, p ∈ Finset.Icc 1 k) :
    (m.map f).sum = ∑ h ∈ Finset.Icc 1 k, (m.count h : ℂ) * f h := by
  classical
  induction m using Multiset.induction with
  | empty => simp
  | @cons a m ih =>
    have ha : a ∈ Finset.Icc 1 k := hm a (Multiset.mem_cons_self a m)
    rw [Multiset.map_cons, Multiset.sum_cons, ih fun p hp ↦ hm p (Multiset.mem_cons_of_mem hp),
      ← Finset.add_sum_erase _ _ ha,
      ← Finset.add_sum_erase (Finset.Icc 1 k) (fun h ↦ ((a ::ₘ m).count h : ℂ) * f h) ha]
    simp only [Multiset.count_cons_self, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_assoc, add_left_comm (f a)]; congr 2
    exact Finset.sum_congr rfl fun h hh ↦ by
      rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hh)]

/-- Action of $\mathcal{D}_d$ on $\widetilde{E}_\lambda$: for $r \ge 1$, $d \ge 1$,
$\lambda \vdash k$ with all parts $\le n$, and $x \in \Omega'$,
$\mathcal{D}_d \widetilde{E}_\lambda(x) =
\sum_{h=d}^k m_h \widetilde{E}_{\lambda - d\varepsilon_h}(x)$. -/
theorem cor_cor8_grnSymmDiffOp_grnNormEsymmPart {n d r k : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d)
    (lam : k.Partition) (hlam : ∀ p ∈ lam.parts, p ≤ n) {x : Fin n → ℂ}
    (hx : x ∈ distinctPowDomain n r) :
    grnSymmDiffOp d r (fun z ↦ MvPolynomial.eval z (grnNormEsymmPart n ℂ r lam)) x =
      ∑ h ∈ Finset.Icc d k, (lam.parts.count h : ℂ) *
        MvPolynomial.eval x (grnNormEsymmPart n ℂ r (partitionReplace₀ lam h d)) := by
  classical
  rw [show grnNormEsymmPart n ℂ r lam = (lam.parts.map (grnNormEsymm n ℂ r)).prod from by
        rw [grnNormEsymmPart_def, normEsymmPart_def, map_multiset_prod, Multiset.map_map]; rfl,
    grnSymmDiffOp_multiset hr hd lam.parts hlam hx, multiset_map_sum_eq_sum_count _ lam.parts
      fun p hp ↦ Finset.mem_Icc.mpr ⟨lam.parts_pos hp, lam.le_of_mem_parts hp⟩,
    ← Finset.sum_subset (Finset.Icc_subset_Icc hd le_rfl) (fun h hh hnot ↦ by
      simp only [Finset.mem_Icc] at hh hnot; simp [show ¬ d ≤ h by omega])]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have hdh : d ≤ h := (Finset.mem_Icc.mp hh).1; simp only [hdh, ↓reduceIte]
  by_cases hmem : h ∈ lam.parts
  · rw [grnNormEsymmPart_def, partitionReplace₀_of_mem lam hdh hmem,
      normEsymmPart_partitionReplace ℂ lam hdh hmem, map_mul, map_mul]
    simp only [map_multiset_prod, Multiset.map_map, Function.comp_def, ← grnNormEsymm_def]
  · simp [Multiset.count_eq_zero.mpr hmem]

end Section5SymmetrizedAndLeibniz

end Papers.arxiv_2608_18139

end
