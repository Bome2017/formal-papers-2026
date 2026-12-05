module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Humeyra Bodur, Frederik Walter, and Antonia Wachter-Zeh, "Probabilistic GC-Constraints for
Composite DNA", arXiv:2610.09998 (v1), https://arxiv.org/abs/2610.09998. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.DNACode.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

/-!
# Composite DNA Model, Probability-Mass Binning, and Probabilistic GC Constraints

This module formalizes Section II (Definitions 1, 2, 3, and 5; Equations (1)–(4)) and the
three-bin deterministic partition type `DetBin` (Appendix B, Corollary 19) of H. Bodur, F. Walter,
and A. Wachter-Zeh, *"Probabilistic GC-Constraints for Composite DNA"* (`arXiv:2610.09998v1`):

1. Base nucleotide alphabet `InformationTheory.Coding.Nucleotide`
   ($\mathcal{X} = \{\mathrm{A}, \mathrm{C}, \mathrm{G}, \mathrm{T}\}$).
2. Composite DNA symbols `CompositeSymbol k` at resolution $k \in \mathbb{N}$, their empirical
   distributions `CompositeSymbol.empiricalProb` and `CompositeSymbol.empiricalPMF`, the composite
   alphabet `compositeAlphabet k` ($\mathcal{A}_k$), and $|\mathcal{A}_k| = \binom{k+3}{3}$.
3. Intrinsic GC counts `CompositeSymbol.gcCount`, GC probability masses `CompositeSymbol.gcProb`,
   probability-mass bins `probabilityBin k i` ($\mathcal{B}_i$), and
   $|\mathcal{B}_i| = (i+1)(k-i+1)$.
4. Three-bin deterministic partition `DetBin`
   ($\mathcal{B}_{\mathrm{AT}}, \mathcal{B}_{\mathrm{mix}}, \mathcal{B}_{\mathrm{GC}}$).
5. Worst-case indicator functions `CompositeSymbol.indMin` ($\mathbb{I}_{\min}$) and
   `CompositeSymbol.indMax` ($\mathbb{I}_{\max}$), global deterministic GC compliance
   `CompliesDetGC`, and $w$-windowed deterministic GC compliance `CompliesWindowDetGC`.
6. Poisson-binomial physical GC count measure `gcCountMeasure`, violation probability
   `gcViolationProb`, global $\epsilon$-probabilistic GC compliance `CompliesProbGC`, and
   $w$-windowed $\epsilon$-probabilistic GC compliance `CompliesWindowProbGC`.

## Source correspondence

* Section II.A: Definition 1 (`InformationTheory.Coding.Nucleotide`, `CompositeSymbol`,
  `CompositeSymbol.empiricalProb`, `CompositeSymbol.empiricalPMF`, `compositeAlphabet`,
  `card_compositeAlphabet`, `card_compositeSymbol`); Definition 2 & Eq. (1)
  (`CompositeSymbol.gcCount`, `CompositeSymbol.binIndex`, `CompositeSymbol.gcProb`,
  `CompositeSymbol.gcProbUnit`, `binProbUnit`, `probabilityBin`, `card_probabilityBin`,
  `sum_card_probabilityBin`).
* Section II.B: Eqs. (2)–(3) & Definition 3 (`\label{def:det_gc}`, `CompositeSymbol.indMin`,
  `CompositeSymbol.indMax`, `CompliesDetGC`, `subwindow`, `CompliesWindowDetGC`);
  Definition 5 & Eq. (4) (`gcCountMeasure`, `binGCCountMeasure`,
  `gcViolationProb`, `binGCViolationProb`, `CompliesProbGC`, `CompliesWindowProbGC`).
* Appendix B: Corollary 19 (`DetBin`, `card_detBin`, `sum_detBin`).

## Formalization Notes

None for the definitions and formulas in this module. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2610_09998

open InformationTheory.Coding MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory unitInterval

/-! ### 1. Base Nucleotide Alphabet Helper -/

/-- Evaluating a sum over the four DNA nucleotides expands to `f A + f C + f G + f T`. -/
theorem sum_nucleotide {M : Type*} [AddCommMonoid M] (f : Nucleotide → M) :
    ∑ x : Nucleotide, f x = f .A + f .C + f .G + f .T := by
  rw [← Equiv.sum_comp Nucleotide.equivFin4.symm, Fin.sum_univ_four]
  simp only [Nucleotide.equivFin4_symm_zero, Nucleotide.equivFin4_symm_one,
    Nucleotide.equivFin4_symm_two, Nucleotide.equivFin4_symm_three]
  ac_rfl

/-! ### 2. Composite DNA Symbols, Composite Alphabet, and Empirical Distributions -/

/-- A composite DNA symbol at resolution $k \in \mathbb{N}$ is a quadruple of nonnegative integer
counts $(n_A, n_C, n_G, n_T)$ summing to $k$. -/
@[ext]
structure CompositeSymbol (k : ℕ) where
  /-- Integer count $n_A$ of adenine (`A`). -/
  nA : ℕ
  /-- Integer count $n_C$ of cytosine (`C`). -/
  nC : ℕ
  /-- Integer count $n_G$ of guanine (`G`). -/
  nG : ℕ
  /-- Integer count $n_T$ of thymine (`T`). -/
  nT : ℕ
  /-- The four nucleotide counts sum to the resolution parameter $k$. -/
  sum_counts : nA + nC + nG + nT = k
  deriving DecidableEq, Repr

/-- Canonical inhabited instance on `CompositeSymbol k`, given by pure-A $(k, 0, 0, 0)$. -/
instance instInhabitedCompositeSymbol (k : ℕ) : Inhabited (CompositeSymbol k) :=
  ⟨⟨k, 0, 0, 0, by simp⟩⟩

/-- Embedding of a composite symbol at resolution $k$ into the product of four bounded index sets
`Fin (k + 1)`. -/
def CompositeSymbol.toFin4Tuple {k : ℕ} (S : CompositeSymbol k) :
    Fin (k + 1) × Fin (k + 1) × Fin (k + 1) × Fin (k + 1) :=
  (⟨S.nA, by have := S.sum_counts; omega⟩,
   ⟨S.nC, by have := S.sum_counts; omega⟩,
   ⟨S.nG, by have := S.sum_counts; omega⟩,
   ⟨S.nT, by have := S.sum_counts; omega⟩)

/-- The tuple embedding `CompositeSymbol.toFin4Tuple` is injective. -/
theorem CompositeSymbol.toFin4Tuple_injective (k : ℕ) :
    Function.Injective (CompositeSymbol.toFin4Tuple (k := k)) := by
  intro S₁ S₂ h
  simp only [toFin4Tuple, Prod.mk.injEq, Fin.mk.injEq] at h
  ext <;> omega

/-- Equivalence between `CompositeSymbol k` and the subtype of 4-tuples in `Fin (k + 1)` whose
entries sum to $k$. -/
def CompositeSymbol.equivSubtype (k : ℕ) :
    CompositeSymbol k ≃
      {t : Fin (k + 1) × Fin (k + 1) × Fin (k + 1) × Fin (k + 1) //
        t.1.1 + t.2.1.1 + t.2.2.1.1 + t.2.2.2.1 = k} where
  toFun S := ⟨S.toFin4Tuple, S.sum_counts⟩
  invFun t := ⟨t.1.1.1, t.1.2.1.1, t.1.2.2.1.1, t.1.2.2.2.1, t.2⟩
  left_inv S := by cases S; rfl
  right_inv t := by rcases t with ⟨⟨a, c, g, d⟩, h⟩; rfl

/-- Finite enumeration of all composite symbols at resolution $k$. -/
instance instFintypeCompositeSymbol (k : ℕ) : Fintype (CompositeSymbol k) :=
  Fintype.ofEquiv _ (CompositeSymbol.equivSubtype k).symm

/-- Equivalence between 4-tuples in `Fin (k + 1)` and a single flattened `Fin` index. -/
def CompositeSymbol.fin4TupleEquivFin (k : ℕ) :
    Fin (k + 1) × Fin (k + 1) × Fin (k + 1) × Fin (k + 1) ≃
      Fin ((k + 1) * ((k + 1) * ((k + 1) * (k + 1)))) :=
  (Equiv.prodCongrRight fun _ ↦
    (Equiv.prodCongrRight fun _ ↦ finProdFinEquiv).trans finProdFinEquiv).trans
    finProdFinEquiv

/-- Canonical linear order on `CompositeSymbol k` induced by lexicographic comparison of
$(n_A, n_C, n_G, n_T)$. -/
instance instLinearOrderCompositeSymbol (k : ℕ) : LinearOrder (CompositeSymbol k) :=
  LinearOrder.lift' (CompositeSymbol.fin4TupleEquivFin k ∘ CompositeSymbol.toFin4Tuple)
    ((CompositeSymbol.fin4TupleEquivFin k).injective.comp
      (CompositeSymbol.toFin4Tuple_injective k))

/-- The integer count $n_x$ of nucleotide $x \in \mathcal{X}$ in a composite symbol $S$. -/
def CompositeSymbol.count {k : ℕ} (S : CompositeSymbol k) : Nucleotide → ℕ
  | .A => S.nA
  | .C => S.nC
  | .G => S.nG
  | .T => S.nT

/-- Definitional expansion of `CompositeSymbol.count`. -/
theorem CompositeSymbol.count_def {k : ℕ} (S : CompositeSymbol k) (x : Nucleotide) :
    S.count x = match x with | .A => S.nA | .C => S.nC | .G => S.nG | .T => S.nT := rfl

@[simp]
theorem CompositeSymbol.count_A {k : ℕ} (S : CompositeSymbol k) : S.count .A = S.nA := rfl

@[simp]
theorem CompositeSymbol.count_C {k : ℕ} (S : CompositeSymbol k) : S.count .C = S.nC := rfl

@[simp]
theorem CompositeSymbol.count_G {k : ℕ} (S : CompositeSymbol k) : S.count .G = S.nG := rfl

@[simp]
theorem CompositeSymbol.count_T {k : ℕ} (S : CompositeSymbol k) : S.count .T = S.nT := rfl

/-- Each individual nucleotide count in a composite symbol at resolution $k$ is at most $k$. -/
theorem CompositeSymbol.count_le {k : ℕ} (S : CompositeSymbol k) (x : Nucleotide) :
    S.count x ≤ k := by
  have h := S.sum_counts
  cases x <;> simp <;> omega

/-- The sum of nucleotide counts over $\mathcal{X}$ equals the resolution parameter $k$. -/
@[simp]
theorem CompositeSymbol.sum_count {k : ℕ} (S : CompositeSymbol k) :
    ∑ x : Nucleotide, S.count x = k := by
  rw [sum_nucleotide]
  exact S.sum_counts

/-- The empirical probability $p_S(x) = n_x / k$ of nucleotide $x \in \mathcal{X}$ in a composite
symbol $S$ at resolution $k$. -/
noncomputable def CompositeSymbol.empiricalProb {k : ℕ} (S : CompositeSymbol k)
    (x : Nucleotide) : ℝ :=
  (S.count x : ℝ) / (k : ℝ)

/-- Definitional formula for `CompositeSymbol.empiricalProb`. -/
theorem CompositeSymbol.empiricalProb_def {k : ℕ} (S : CompositeSymbol k) (x : Nucleotide) :
    S.empiricalProb x = (S.count x : ℝ) / (k : ℝ) := rfl

/-- The empirical probability $p_S(x)$ of every nucleotide is nonnegative. -/
theorem CompositeSymbol.empiricalProb_nonneg {k : ℕ} (S : CompositeSymbol k) (x : Nucleotide) :
    0 ≤ S.empiricalProb x := by
  rw [empiricalProb_def]
  positivity

/-- The empirical probability $p_S(x)$ of every nucleotide is at most $1$. -/
theorem CompositeSymbol.empiricalProb_le_one {k : ℕ} (S : CompositeSymbol k) (x : Nucleotide) :
    S.empiricalProb x ≤ 1 := by
  rw [empiricalProb_def]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hk)]
    exact Nat.cast_le.mpr (S.count_le x)

/-- For any positive resolution $k > 0$, the empirical probabilities $p_S(x)$ over
$x \in \mathcal{X}$ sum to $1$. -/
theorem CompositeSymbol.sum_empiricalProb_eq_one {k : ℕ} (hk : 0 < k) (S : CompositeSymbol k) :
    ∑ x : Nucleotide, S.empiricalProb x = 1 := by
  simp only [empiricalProb_def, ← Finset.sum_div]
  have hsum : (∑ x : Nucleotide, (S.count x : ℝ)) = (k : ℝ) := by exact_mod_cast S.sum_count
  rw [hsum, div_self (Nat.cast_ne_zero.mpr hk.ne')]

/-- The empirical probability mass function (`PMF Nucleotide`) associated with a composite symbol
$S$ at positive resolution $k > 0$. -/
noncomputable def CompositeSymbol.empiricalPMF {k : ℕ} (hk : 0 < k) (S : CompositeSymbol k) :
    PMF Nucleotide :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (S.empiricalProb x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ S.empiricalProb_nonneg x),
      S.sum_empiricalProb_eq_one hk, ENNReal.ofReal_one])

/-- Definitional formula for `CompositeSymbol.empiricalPMF`. -/
theorem CompositeSymbol.empiricalPMF_def {k : ℕ} (hk : 0 < k) (S : CompositeSymbol k) :
    S.empiricalPMF hk =
      PMF.ofFintype (fun x ↦ ENNReal.ofReal (S.empiricalProb x)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ S.empiricalProb_nonneg x),
          S.sum_empiricalProb_eq_one hk, ENNReal.ofReal_one]) := rfl

@[simp]
theorem CompositeSymbol.empiricalPMF_apply {k : ℕ} (hk : 0 < k) (S : CompositeSymbol k)
    (x : Nucleotide) :
    S.empiricalPMF hk x = ENNReal.ofReal (S.empiricalProb x) :=
  PMF.ofFintype_apply _ x

/-- The composite alphabet $\mathcal{A}_k$ of all composite DNA symbols at resolution $k$. -/
def compositeAlphabet (k : ℕ) : Finset (CompositeSymbol k) :=
  Finset.univ

/-- Definitional expansion of `compositeAlphabet`. -/
theorem compositeAlphabet_def (k : ℕ) : compositeAlphabet k = Finset.univ := rfl

@[simp]
theorem mem_compositeAlphabet {k : ℕ} (S : CompositeSymbol k) : S ∈ compositeAlphabet k :=
  Finset.mem_univ S

/-! ### 3. Probability-Mass Binning and Bin Cardinalities -/

/-- The combined integer count $n_G + n_C$ of G and C nucleotides in a composite symbol $S$. -/
def CompositeSymbol.gcCount {k : ℕ} (S : CompositeSymbol k) : ℕ :=
  S.nG + S.nC

/-- Definitional expansion of `CompositeSymbol.gcCount`. -/
theorem CompositeSymbol.gcCount_def {k : ℕ} (S : CompositeSymbol k) :
    S.gcCount = S.nG + S.nC := rfl

/-- The GC count $n_G + n_C$ of a composite symbol at resolution $k$ is at most $k$. -/
theorem CompositeSymbol.gcCount_le {k : ℕ} (S : CompositeSymbol k) : S.gcCount ≤ k := by
  have := S.sum_counts; rw [gcCount_def]; omega

/-- The combined AT count $n_A + n_T$ of a composite symbol at resolution $k$ equals
$k - (n_G + n_C)$. -/
theorem CompositeSymbol.nA_add_nT_eq {k : ℕ} (S : CompositeSymbol k) :
    S.nA + S.nT = k - S.gcCount := by
  have := S.sum_counts; rw [gcCount_def]; omega

/-- The probability-bin index $i \in \{0, \dots, k\}$ of a composite symbol $S$, given by its
GC count $n_G + n_C \in \{0, \dots, k\}$. -/
def CompositeSymbol.binIndex {k : ℕ} (S : CompositeSymbol k) : Fin (k + 1) :=
  ⟨S.gcCount, Nat.lt_succ_of_le S.gcCount_le⟩

/-- Definitional expansion of `CompositeSymbol.binIndex`. -/
theorem CompositeSymbol.binIndex_def {k : ℕ} (S : CompositeSymbol k) :
    S.binIndex = ⟨S.gcCount, Nat.lt_succ_of_le S.gcCount_le⟩ := rfl

@[simp]
theorem CompositeSymbol.val_binIndex {k : ℕ} (S : CompositeSymbol k) :
    (S.binIndex : ℕ) = S.gcCount := rfl

/-- The GC probability mass $q(S) = p_S(\mathrm{G}) + p_S(\mathrm{C})$ of a composite symbol $S$. -/
noncomputable def CompositeSymbol.gcProb {k : ℕ} (S : CompositeSymbol k) : ℝ :=
  S.empiricalProb .G + S.empiricalProb .C

/-- Definitional formula for `CompositeSymbol.gcProb`. -/
theorem CompositeSymbol.gcProb_def {k : ℕ} (S : CompositeSymbol k) :
    S.gcProb = S.empiricalProb .G + S.empiricalProb .C := rfl

/-- The GC probability mass equals $(n_G + n_C) / k$. -/
theorem CompositeSymbol.gcProb_eq_gcCount_div {k : ℕ} (S : CompositeSymbol k) :
    S.gcProb = (S.gcCount : ℝ) / (k : ℝ) := by
  simp only [gcProb_def, empiricalProb_def, count_G, count_C, gcCount_def, Nat.cast_add, add_div]

/-- The GC probability mass $q(S)$ is nonnegative. -/
theorem CompositeSymbol.gcProb_nonneg {k : ℕ} (S : CompositeSymbol k) : 0 ≤ S.gcProb := by
  rw [gcProb_eq_gcCount_div]; positivity

/-- The GC probability mass $q(S)$ is at most $1$. -/
theorem CompositeSymbol.gcProb_le_one {k : ℕ} (S : CompositeSymbol k) : S.gcProb ≤ 1 := by
  rw [gcProb_eq_gcCount_div]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hk)]
    exact Nat.cast_le.mpr S.gcCount_le

/-- The GC probability mass $q(S) \in [0, 1]$ bundled as an element of `unitInterval`. -/
noncomputable def CompositeSymbol.gcProbUnit {k : ℕ} (S : CompositeSymbol k) : unitInterval :=
  ⟨S.gcProb, ⟨S.gcProb_nonneg, S.gcProb_le_one⟩⟩

/-- Definitional expansion of `CompositeSymbol.gcProbUnit`. -/
theorem CompositeSymbol.gcProbUnit_def {k : ℕ} (S : CompositeSymbol k) :
    S.gcProbUnit = ⟨S.gcProb, ⟨S.gcProb_nonneg, S.gcProb_le_one⟩⟩ := rfl

@[simp]
theorem CompositeSymbol.coe_gcProbUnit {k : ℕ} (S : CompositeSymbol k) :
    (S.gcProbUnit : ℝ) = S.gcProb := rfl

/-- The GC probability mass $i / k \in [0, 1]$ of probability bin $\mathcal{B}_i$ for
$i \in \{0, \dots, k\}$, bundled as an element of `unitInterval`. -/
noncomputable def binProbUnit (k : ℕ) (i : Fin (k + 1)) : unitInterval :=
  ⟨(i.1 : ℝ) / (k : ℝ), by
    refine ⟨by positivity, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [div_le_one (Nat.cast_pos.mpr hk)]
      exact Nat.cast_le.mpr (Nat.le_of_lt_succ i.2)⟩

/-- Definitional expansion of `binProbUnit`. -/
theorem binProbUnit_def (k : ℕ) (i : Fin (k + 1)) :
    (binProbUnit k i : ℝ) = (i.1 : ℝ) / (k : ℝ) := rfl

@[simp]
theorem coe_binProbUnit (k : ℕ) (i : Fin (k + 1)) :
    (binProbUnit k i : ℝ) = (i.1 : ℝ) / (k : ℝ) := rfl

@[simp]
theorem CompositeSymbol.gcProbUnit_eq_binProbUnit {k : ℕ} (S : CompositeSymbol k) :
    S.gcProbUnit = binProbUnit k S.binIndex := by
  ext; simp [gcProb_eq_gcCount_div]

/-- For positive resolution $k > 0$, `S.gcProbUnit = 0` holds if and only if $S$ has zero GC
count. -/
theorem CompositeSymbol.gcProbUnit_eq_zero_iff {k : ℕ} (hk : 0 < k) (S : CompositeSymbol k) :
    S.gcProbUnit = 0 ↔ S.gcCount = 0 := by
  rw [← Subtype.coe_inj, coe_gcProbUnit, Set.Icc.coe_zero, gcProb_eq_gcCount_div, div_eq_zero_iff]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp [hk']

/-- For positive resolution $k > 0$, `S.gcProbUnit = 1` holds if and only if $S$ has GC count
equal to $k$. -/
theorem CompositeSymbol.gcProbUnit_eq_one_iff {k : ℕ} (hk : 0 < k) (S : CompositeSymbol k) :
    S.gcProbUnit = 1 ↔ S.gcCount = k := by
  rw [← Subtype.coe_inj, coe_gcProbUnit, Set.Icc.coe_one, gcProb_eq_gcCount_div,
    div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hk.ne')]
  exact_mod_cast Iff.rfl

/-- The $i$-th probability-mass bin $\mathcal{B}_i \subseteq \mathcal{A}_k$, consisting of all
composite symbols with GC count $n_G + n_C = i$ (and hence GC probability mass $q(S) = i / k$
when $k > 0$). -/
def probabilityBin (k : ℕ) (i : Fin (k + 1)) : Finset (CompositeSymbol k) :=
  Finset.univ.filter (fun S ↦ S.binIndex = i)

/-- Definitional expansion of `probabilityBin`. -/
theorem probabilityBin_def (k : ℕ) (i : Fin (k + 1)) :
    probabilityBin k i = Finset.univ.filter (fun S ↦ S.binIndex = i) := rfl

@[simp]
theorem mem_probabilityBin {k : ℕ} {i : Fin (k + 1)} {S : CompositeSymbol k} :
    S ∈ probabilityBin k i ↔ S.binIndex = i := by
  simp [probabilityBin_def]

/-- A composite symbol belongs to bin $\mathcal{B}_i$ if and only if its GC count equals $i$. -/
theorem mem_probabilityBin_iff_gcCount {k : ℕ} {i : Fin (k + 1)} {S : CompositeSymbol k} :
    S ∈ probabilityBin k i ↔ S.gcCount = i.1 := by
  rw [mem_probabilityBin, Fin.ext_iff, CompositeSymbol.val_binIndex]

/-- For positive resolution $k > 0$, a composite symbol belongs to bin $\mathcal{B}_i$ if and only
if its GC probability mass $q(S)$ equals $i / k$. -/
theorem mem_probabilityBin_iff_gcProb {k : ℕ} (hk : 0 < k) {i : Fin (k + 1)}
    {S : CompositeSymbol k} :
    S ∈ probabilityBin k i ↔ S.gcProb = (i.1 : ℝ) / (k : ℝ) := by
  rw [mem_probabilityBin_iff_gcCount, S.gcProb_eq_gcCount_div,
    div_left_inj₀ (Nat.cast_ne_zero.mpr hk.ne')]
  exact_mod_cast Iff.rfl

/-- The probability-mass bins $\mathcal{B}_0, \dots, \mathcal{B}_k$ are pairwise disjoint. -/
theorem pairwiseDisjoint_probabilityBin (k : ℕ) :
    ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint
      (probabilityBin k) := by
  intro i _ j _ hij
  change Disjoint (probabilityBin k i) (probabilityBin k j)
  rw [Finset.disjoint_left]
  intro S hSi hSj
  rw [mem_probabilityBin] at hSi hSj
  exact hij (hSi.symm.trans hSj)

/-- The disjoint union of the probability-mass bins $\mathcal{B}_0, \dots, \mathcal{B}_k$ is the
entire composite alphabet $\mathcal{A}_k$. -/
theorem biUnion_probabilityBin (k : ℕ) :
    Finset.univ.biUnion (probabilityBin k) = compositeAlphabet k := by
  ext S; simp [probabilityBin_def, compositeAlphabet_def]

/-- Explicit bijection between the $i$-th probability-mass bin $\mathcal{B}_i$ and
`Fin (i + 1) × Fin (k - i + 1)`, sending $S \in \mathcal{B}_i$ to $(n_G, n_A)$ with
$n_C = i - n_G$ and $n_T = k - i - n_A$. -/
def probabilityBinEquiv (k : ℕ) (i : Fin (k + 1)) :
    probabilityBin k i ≃ Fin (i.1 + 1) × Fin (k - i.1 + 1) where
  toFun S :=
    (⟨S.1.nG, by
      have hgc := mem_probabilityBin_iff_gcCount.mp S.2
      have := S.1.gcCount_def; omega⟩,
     ⟨S.1.nA, by
      have hgc := mem_probabilityBin_iff_gcCount.mp S.2
      have := S.1.nA_add_nT_eq; omega⟩)
  invFun p :=
    ⟨⟨p.2.1, i.1 - p.1.1, p.1.1, k - i.1 - p.2.1, by
      have hi : i.1 ≤ k := Nat.le_of_lt_succ i.2
      have hp1 : p.1.1 ≤ i.1 := Nat.le_of_lt_succ p.1.2
      have hp2 : p.2.1 ≤ k - i.1 := Nat.le_of_lt_succ p.2.2; omega⟩, by
      rw [mem_probabilityBin_iff_gcCount, CompositeSymbol.gcCount_def]; dsimp
      have hp1 : p.1.1 ≤ i.1 := Nat.le_of_lt_succ p.1.2; omega⟩
  left_inv S := by
    rcases S with ⟨⟨nA, nC, nG, nT, hsum⟩, hS⟩
    rw [mem_probabilityBin_iff_gcCount, CompositeSymbol.gcCount_def] at hS
    dsimp at hS ⊢; ext <;> dsimp <;> omega
  right_inv p := by rcases p with ⟨⟨g, hg⟩, ⟨a, ha⟩⟩; ext <;> rfl

/-- The cardinality of probability-mass bin $\mathcal{B}_i$ is $|\mathcal{B}_i| = (i+1)(k-i+1)$. -/
theorem card_probabilityBin (k : ℕ) (i : Fin (k + 1)) :
    (probabilityBin k i).card = (i.1 + 1) * (k - i.1 + 1) := by
  rw [← Fintype.card_coe, Fintype.card_congr (probabilityBinEquiv k i), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- Every probability-mass bin $\mathcal{B}_i$ ($0 \le i \le k$) is nonempty. -/
theorem card_probabilityBin_pos (k : ℕ) (i : Fin (k + 1)) : 0 < (probabilityBin k i).card := by
  rw [card_probabilityBin]; positivity

/-- The bin cardinalities are symmetric under reversing the bin index ($i \mapsto k - i$). -/
theorem card_probabilityBin_rev (k : ℕ) (i : Fin (k + 1)) :
    (probabilityBin k (Fin.rev i)).card = (probabilityBin k i).card := by
  rw [card_probabilityBin, card_probabilityBin]
  have hi : i.1 ≤ k := Nat.le_of_lt_succ i.2
  have hrev : (Fin.rev i).1 = k - i.1 := by rw [Fin.val_rev]; omega
  rw [hrev, Nat.sub_sub_self hi, mul_comm]

/-- The pure-AT bin $\mathcal{B}_0$ has cardinality $k + 1$. -/
@[simp]
theorem card_probabilityBin_zero (k : ℕ) : (probabilityBin k 0).card = k + 1 := by
  rw [card_probabilityBin]; simp

/-- The pure-GC bin $\mathcal{B}_k$ has cardinality $k + 1$. -/
@[simp]
theorem card_probabilityBin_last (k : ℕ) : (probabilityBin k (Fin.last k)).card = k + 1 := by
  rw [card_probabilityBin]; simp

private lemma sum_range_add_one (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (i + 1) = Nat.choose (k + 2) 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    change Nat.choose (k + 2) 2 + (k + 1 + 1) = Nat.choose (k + 2 + 1) 2
    rw [Nat.choose_succ_succ (k + 2) 1, Nat.choose_one_right, add_comm (k + 2)]

private lemma sum_range_bin_card (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (i + 1) * (k - i + 1) = Nat.choose (k + 3) 3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsplit :
        ∑ i ∈ Finset.range (k + 1), (i + 1) * (k + 1 - i + 1) =
          (∑ i ∈ Finset.range (k + 1), (i + 1) * (k - i + 1)) +
            ∑ i ∈ Finset.range (k + 1), (i + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hsub : k + 1 - i + 1 = (k - i + 1) + 1 := by omega
      rw [hsub, mul_add, mul_one]
    rw [hsplit, ih, add_assoc]
    have hlast : (k + 1 + 1) * (k + 1 - (k + 1) + 1) = k + 1 + 1 := by simp
    rw [hlast, ← Finset.sum_range_succ (fun i ↦ i + 1) (k + 1), sum_range_add_one (k + 1)]
    change Nat.choose (k + 3) 3 + Nat.choose (k + 3) 2 = Nat.choose (k + 3 + 1) 3
    rw [Nat.choose_succ_succ (k + 3) 2, add_comm]

/-- The sum of the cardinalities of all $k + 1$ probability-mass bins equals $\binom{k+3}{3}$. -/
theorem sum_card_probabilityBin (k : ℕ) :
    ∑ i : Fin (k + 1), (probabilityBin k i).card = Nat.choose (k + 3) 3 := by
  simp only [card_probabilityBin]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (i + 1) * (k - i + 1))]
  exact sum_range_bin_card k

/-- The composite alphabet $\mathcal{A}_k$ has exact cardinality $\binom{k+3}{3}$. -/
theorem card_compositeAlphabet (k : ℕ) :
    (compositeAlphabet k).card = Nat.choose (k + 3) 3 := by
  rw [← biUnion_probabilityBin, Finset.card_biUnion (pairwiseDisjoint_probabilityBin k),
    sum_card_probabilityBin]

/-- The type `CompositeSymbol k` of composite DNA symbols at resolution $k$ has exact cardinality
$\binom{k+3}{3}$. -/
theorem card_compositeSymbol (k : ℕ) :
    Fintype.card (CompositeSymbol k) = Nat.choose (k + 3) 3 := by
  rw [← Finset.card_univ, ← compositeAlphabet_def, card_compositeAlphabet]

/-! ### 4. Three-Bin Deterministic Partition (`DetBin`, Corollary 19) -/

/-- The three-bin deterministic worst-case partition of the composite alphabet $\mathcal{A}_k$
from Corollary 19: pure A/T ($\mathcal{B}_{\mathrm{AT}} = \mathcal{B}_0$), mixed
($\mathcal{B}_{\mathrm{mix}} = \bigcup_{i=1}^{k-1} \mathcal{B}_i$), and pure G/C
($\mathcal{B}_{\mathrm{GC}} = \mathcal{B}_k$). -/
inductive DetBin : Type
  /-- Pure A/T bin $\mathcal{B}_{\mathrm{AT}} = \mathcal{B}_0$ ($q(S) = 0$). -/
  | pureAT
  /-- Mixed bin $\mathcal{B}_{\mathrm{mix}} = \bigcup_{i=1}^{k-1} \mathcal{B}_i$
  ($0 < q(S) < 1$). -/
  | mixed
  /-- Pure G/C bin $\mathcal{B}_{\mathrm{GC}} = \mathcal{B}_k$ ($q(S) = 1$). -/
  | pureGC
  deriving DecidableEq, Repr

/-- Finite enumeration of the three deterministic bin classes. -/
instance instFintypeDetBin : Fintype DetBin where
  elems := {.pureAT, .mixed, .pureGC}
  complete d := by cases d <;> decide

/-- Default inhabitant of `DetBin`. -/
instance instInhabitedDetBin : Inhabited DetBin := ⟨.pureAT⟩

/-- The deterministic bin alphabet `DetBin` has cardinality $3$. -/
@[simp]
theorem card_detBin : Fintype.card DetBin = 3 := rfl

/-- Evaluating a sum over `DetBin` expands to `f .pureAT + f .mixed + f .pureGC`. -/
theorem sum_detBin {M : Type*} [AddCommMonoid M] (f : DetBin → M) :
    ∑ d : DetBin, f d = f .pureAT + f .mixed + f .pureGC := by
  change (({.pureAT, .mixed, .pureGC} : Finset DetBin).sum f) = f .pureAT + f .mixed + f .pureGC
  simp [add_assoc]

/-! ### 5. Worst-Case Indicator Functions and Deterministic GC Constraints -/

/-- The guaranteed minimum physical GC indicator $\mathbb{I}_{\min}(S) \in \{0, 1\}$, equal to $1$
if $S$ is purely composed of G/C nucleotides ($n_G + n_C = k$) and $0$ otherwise. -/
def CompositeSymbol.indMin {k : ℕ} (S : CompositeSymbol k) : ℕ :=
  if S.gcCount = k then 1 else 0

/-- Definitional expansion of `CompositeSymbol.indMin`. -/
theorem CompositeSymbol.indMin_def {k : ℕ} (S : CompositeSymbol k) :
    S.indMin = if S.gcCount = k then 1 else 0 := rfl

@[simp]
theorem CompositeSymbol.indMin_eq_one_iff {k : ℕ} (S : CompositeSymbol k) :
    S.indMin = 1 ↔ S.gcCount = k := by simp [indMin_def]

@[simp]
theorem CompositeSymbol.indMin_eq_zero_iff {k : ℕ} (S : CompositeSymbol k) :
    S.indMin = 0 ↔ S.gcCount ≠ k := by simp [indMin_def]

/-- For positive resolution $k > 0$, $\mathbb{I}_{\min}(S)$ equals $1$ when $q(S) = 1$ and $0$
otherwise. -/
theorem CompositeSymbol.indMin_eq_ite_gcProb {k : ℕ} (hk : 0 < k) (S : CompositeSymbol k) :
    (S.indMin : ℝ) = if S.gcProb = 1 then 1 else 0 := by
  have hiff : S.gcCount = k ↔ S.gcProb = 1 := by
    rw [← S.gcProbUnit_eq_one_iff hk, ← Subtype.coe_inj, coe_gcProbUnit, Set.Icc.coe_one]
  by_cases h : S.gcCount = k
  · have h' : S.gcProb = 1 := hiff.mp h; simp [indMin_def, h, h']
  · have h' : S.gcProb ≠ 1 := mt hiff.mpr h; simp [indMin_def, h, h']

/-- The potential maximum physical GC indicator $\mathbb{I}_{\max}(S) \in \{0, 1\}$, equal to $1$
if $S$ has positive GC content ($n_G + n_C > 0$) and $0$ otherwise. -/
def CompositeSymbol.indMax {k : ℕ} (S : CompositeSymbol k) : ℕ :=
  if 0 < S.gcCount then 1 else 0

/-- Definitional expansion of `CompositeSymbol.indMax`. -/
theorem CompositeSymbol.indMax_def {k : ℕ} (S : CompositeSymbol k) :
    S.indMax = if 0 < S.gcCount then 1 else 0 := rfl

@[simp]
theorem CompositeSymbol.indMax_eq_one_iff {k : ℕ} (S : CompositeSymbol k) :
    S.indMax = 1 ↔ 0 < S.gcCount := by simp [indMax_def]

@[simp]
theorem CompositeSymbol.indMax_eq_zero_iff {k : ℕ} (S : CompositeSymbol k) :
    S.indMax = 0 ↔ S.gcCount = 0 := by simp [indMax_def]

/-- For positive resolution $k > 0$, $\mathbb{I}_{\max}(S)$ equals $1$ when $q(S) > 0$ and $0$
otherwise. -/
theorem CompositeSymbol.indMax_eq_ite_gcProb {k : ℕ} (hk : 0 < k) (S : CompositeSymbol k) :
    (S.indMax : ℝ) = if 0 < S.gcProb then 1 else 0 := by
  have hiff : 0 < S.gcCount ↔ 0 < S.gcProb := by
    rw [S.gcProb_eq_gcCount_div, div_pos_iff_of_pos_right (Nat.cast_pos.mpr hk), Nat.cast_pos]
  by_cases h : 0 < S.gcCount
  · have h' : 0 < S.gcProb := hiff.mp h; simp [indMax_def, h, h']
  · have h' : ¬ 0 < S.gcProb := mt hiff.mpr h; simp [indMax_def, h, h']

/-- A composite DNA sequence $\mathbf{S} \in \mathcal{A}_k^n$ complies with the deterministic
GC constraint with limits $\alpha, \beta \in \mathbb{R}$ if
$n\alpha \le \sum_{j=1}^n \mathbb{I}_{\min}(S_j)$ and
$\sum_{j=1}^n \mathbb{I}_{\max}(S_j) \le n\beta$. -/
def CompliesDetGC {k n : ℕ} (α β : ℝ) (S : Fin n → CompositeSymbol k) : Prop :=
  (n : ℝ) * α ≤ ∑ j : Fin n, ((S j).indMin : ℝ) ∧
    (∑ j : Fin n, ((S j).indMax : ℝ)) ≤ (n : ℝ) * β

/-- Definitional expansion of `CompliesDetGC`. -/
theorem compliesDetGC_def {k n : ℕ} (α β : ℝ) (S : Fin n → CompositeSymbol k) :
    CompliesDetGC α β S =
      ((n : ℝ) * α ≤ ∑ j : Fin n, ((S j).indMin : ℝ) ∧
        (∑ j : Fin n, ((S j).indMax : ℝ)) ≤ (n : ℝ) * β) := rfl

@[simp, grind =]
theorem compliesDetGC_iff {k n : ℕ} (α β : ℝ) (S : Fin n → CompositeSymbol k) :
    CompliesDetGC α β S ↔
      (n : ℝ) * α ≤ ∑ j : Fin n, ((S j).indMin : ℝ) ∧
        (∑ j : Fin n, ((S j).indMax : ℝ)) ≤ (n : ℝ) * β := Iff.rfl

/-- The contiguous subwindow $[S_i, \dots, S_{i+w-1}]$ of length $w$ starting at 0-based offset
$i$ (with $i + w \le n$) inside a sequence $\mathbf{S}$ of length $n$. -/
def subwindow {k n : ℕ} (S : Fin n → CompositeSymbol k) (w i : ℕ) (hi : i + w ≤ n) :
    Fin w → CompositeSymbol k :=
  fun j ↦ S ⟨i + j.1, by omega⟩

/-- Definitional expansion of `subwindow`. -/
theorem subwindow_def {k n : ℕ} (S : Fin n → CompositeSymbol k) (w i : ℕ) (hi : i + w ≤ n) :
    subwindow S w i hi = fun j ↦ S ⟨i + j.1, by omega⟩ := rfl

@[simp]
theorem subwindow_apply {k n : ℕ} (S : Fin n → CompositeSymbol k) (w i : ℕ) (hi : i + w ≤ n)
    (j : Fin w) : subwindow S w i hi j = S ⟨i + j.1, by omega⟩ := rfl

/-- A composite DNA sequence $\mathbf{S} \in \mathcal{A}_k^n$ complies with the $w$-windowed
deterministic GC constraint with limits $\alpha, \beta \in \mathbb{R}$ if every contiguous
subwindow of length $w$ complies with the deterministic GC constraint. -/
def CompliesWindowDetGC {k n : ℕ} (w : ℕ) (α β : ℝ) (S : Fin n → CompositeSymbol k) : Prop :=
  ∀ (i : ℕ) (hi : i + w ≤ n), CompliesDetGC α β (subwindow S w i hi)

/-- Definitional expansion of `CompliesWindowDetGC`. -/
theorem compliesWindowDetGC_def {k n : ℕ} (w : ℕ) (α β : ℝ) (S : Fin n → CompositeSymbol k) :
    CompliesWindowDetGC w α β S =
      (∀ (i : ℕ) (hi : i + w ≤ n), CompliesDetGC α β (subwindow S w i hi)) := rfl

@[simp, grind =]
theorem compliesWindowDetGC_iff {k n : ℕ} (w : ℕ) (α β : ℝ) (S : Fin n → CompositeSymbol k) :
    CompliesWindowDetGC w α β S ↔
      ∀ (i : ℕ) (hi : i + w ≤ n), CompliesDetGC α β (subwindow S w i hi) := Iff.rfl

/-! ### 6. Poisson-Binomial GC Count Measure and Probabilistic GC Constraints -/

/-- The probability distribution of the total physical GC count $Y = \sum_{j=1}^n X_j$ of a DNA
strand synthesized from the composite sequence $\mathbf{S} \in \mathcal{A}_k^n$, where the
independent Bernoulli trials $X_j \sim \mathrm{Bernoulli}(q(S_j))$ have success probabilities
$q(S_j)$. -/
noncomputable def gcCountMeasure {k n : ℕ} (S : Fin n → CompositeSymbol k) : Measure ℕ :=
  poissonBinomialMeasure (fun j : Fin n ↦ (S j).gcProbUnit)

/-- Definitional formula for `gcCountMeasure`. -/
theorem gcCountMeasure_def {k n : ℕ} (S : Fin n → CompositeSymbol k) :
    gcCountMeasure S = poissonBinomialMeasure (fun j : Fin n ↦ (S j).gcProbUnit) := rfl

/-- The physical GC count measure `gcCountMeasure S` is a probability measure on $\mathbb{N}$. -/
instance isProbabilityMeasure_gcCountMeasure {k n : ℕ} (S : Fin n → CompositeSymbol k) :
    IsProbabilityMeasure (gcCountMeasure S) :=
  isProbabilityMeasure_poissonBinomialMeasure _

/-- The physical GC count measure `gcCountMeasure S` is the pushforward under coordinate summation
of the product measure of independent Bernoulli trials $\mathrm{Ber}(1, 0, q(S_j))$. -/
theorem map_sum_pi_bernoulliMeasure_eq_gcCountMeasure {k n : ℕ} (S : Fin n → CompositeSymbol k) :
    (Measure.pi fun j : Fin n ↦ Ber((1 : ℕ), 0, (S j).gcProbUnit)).map
        (fun x : Fin n → ℕ ↦ ∑ j : Fin n, x j) =
      gcCountMeasure S :=
  map_sum_pi_bernoulliMeasure (fun j : Fin n ↦ (S j).gcProbUnit)

/-- The Poisson-binomial physical GC count measure associated directly with a sequence of
probability-bin indices $b \in \{0, \dots, k\}^n$, where position $j$ has GC success probability
$b_j / k$. -/
noncomputable def binGCCountMeasure {k n : ℕ} (b : Fin n → Fin (k + 1)) : Measure ℕ :=
  poissonBinomialMeasure (fun j : Fin n ↦ binProbUnit k (b j))

/-- Definitional formula for `binGCCountMeasure`. -/
theorem binGCCountMeasure_def {k n : ℕ} (b : Fin n → Fin (k + 1)) :
    binGCCountMeasure b = poissonBinomialMeasure (fun j : Fin n ↦ binProbUnit k (b j)) := rfl

/-- The bin-indexed physical GC count measure `binGCCountMeasure b` is a probability measure on
$\mathbb{N}$. -/
instance isProbabilityMeasure_binGCCountMeasure {k n : ℕ} (b : Fin n → Fin (k + 1)) :
    IsProbabilityMeasure (binGCCountMeasure b) :=
  isProbabilityMeasure_poissonBinomialMeasure _

/-- The physical GC count measure of a composite sequence $\mathbf{S}$ depends only on the
probability-bin index sequence $j \mapsto \mathrm{binIndex}(S_j)$. -/
theorem gcCountMeasure_eq_binGCCountMeasure {k n : ℕ} (S : Fin n → CompositeSymbol k) :
    gcCountMeasure S = binGCCountMeasure (fun j ↦ (S j).binIndex) := by
  simp [gcCountMeasure_def, binGCCountMeasure_def]

/-- The GC constraint violation probability $\Pr(Y < n\alpha) + \Pr(Y > n\beta)$ for a bin-index
sequence $b \in \{0, \dots, k\}^n$. -/
noncomputable def binGCViolationProb {k n : ℕ} (α β : ℝ) (b : Fin n → Fin (k + 1)) : ℝ :=
  (binGCCountMeasure b).real {y : ℕ | (y : ℝ) < (n : ℝ) * α} +
    (binGCCountMeasure b).real {y : ℕ | (n : ℝ) * β < (y : ℝ)}

/-- Definitional formula for `binGCViolationProb`. -/
theorem binGCViolationProb_def {k n : ℕ} (α β : ℝ) (b : Fin n → Fin (k + 1)) :
    binGCViolationProb α β b =
      (binGCCountMeasure b).real {y : ℕ | (y : ℝ) < (n : ℝ) * α} +
        (binGCCountMeasure b).real {y : ℕ | (n : ℝ) * β < (y : ℝ)} := rfl

/-- The GC violation probability of any bin-index sequence is nonnegative. -/
theorem binGCViolationProb_nonneg {k n : ℕ} (α β : ℝ) (b : Fin n → Fin (k + 1)) :
    0 ≤ binGCViolationProb α β b :=
  add_nonneg measureReal_nonneg measureReal_nonneg

/-- The GC constraint violation probability $\Pr(Y < n\alpha) + \Pr(Y > n\beta)$ of a composite
DNA sequence $\mathbf{S} \in \mathcal{A}_k^n$. -/
noncomputable def gcViolationProb {k n : ℕ} (α β : ℝ) (S : Fin n → CompositeSymbol k) : ℝ :=
  (gcCountMeasure S).real {y : ℕ | (y : ℝ) < (n : ℝ) * α} +
    (gcCountMeasure S).real {y : ℕ | (n : ℝ) * β < (y : ℝ)}

/-- Definitional formula for `gcViolationProb`. -/
theorem gcViolationProb_def {k n : ℕ} (α β : ℝ) (S : Fin n → CompositeSymbol k) :
    gcViolationProb α β S =
      (gcCountMeasure S).real {y : ℕ | (y : ℝ) < (n : ℝ) * α} +
        (gcCountMeasure S).real {y : ℕ | (n : ℝ) * β < (y : ℝ)} := rfl

/-- The GC violation probability of a composite sequence $\mathbf{S}$ depends only on its sequence
of probability-bin indices. -/
theorem gcViolationProb_eq_binGCViolationProb {k n : ℕ} (α β : ℝ)
    (S : Fin n → CompositeSymbol k) :
    gcViolationProb α β S = binGCViolationProb α β (fun j ↦ (S j).binIndex) := by
  rw [gcViolationProb_def, binGCViolationProb_def, gcCountMeasure_eq_binGCCountMeasure]

/-- The GC violation probability of any composite sequence is nonnegative. -/
theorem gcViolationProb_nonneg {k n : ℕ} (α β : ℝ) (S : Fin n → CompositeSymbol k) :
    0 ≤ gcViolationProb α β S :=
  add_nonneg measureReal_nonneg measureReal_nonneg

/-- A composite DNA sequence $\mathbf{S} \in \mathcal{A}_k^n$ complies with the
$\epsilon$-probabilistic GC constraint with limits $\alpha, \beta \in \mathbb{R}$ and error
tolerance $\epsilon \in \mathbb{R}$ if $\Pr(Y < n\alpha) + \Pr(Y > n\beta) \le \epsilon$. -/
def CompliesProbGC {k n : ℕ} (α β ε : ℝ) (S : Fin n → CompositeSymbol k) : Prop :=
  gcViolationProb α β S ≤ ε

/-- Definitional expansion of `CompliesProbGC`. -/
theorem compliesProbGC_def {k n : ℕ} (α β ε : ℝ) (S : Fin n → CompositeSymbol k) :
    CompliesProbGC α β ε S = (gcViolationProb α β S ≤ ε) := rfl

@[simp, grind =]
theorem compliesProbGC_iff {k n : ℕ} (α β ε : ℝ) (S : Fin n → CompositeSymbol k) :
    CompliesProbGC α β ε S ↔ gcViolationProb α β S ≤ ε := Iff.rfl

/-- A composite DNA sequence $\mathbf{S} \in \mathcal{A}_k^n$ complies with the $w$-windowed
$\epsilon$-probabilistic GC constraint with limits $\alpha, \beta \in \mathbb{R}$ and error
tolerance $\epsilon \in \mathbb{R}$ if every contiguous subwindow of length $w$ complies with the
$\epsilon$-probabilistic GC constraint. -/
def CompliesWindowProbGC {k n : ℕ} (w : ℕ) (α β ε : ℝ) (S : Fin n → CompositeSymbol k) : Prop :=
  ∀ (i : ℕ) (hi : i + w ≤ n), CompliesProbGC α β ε (subwindow S w i hi)

/-- Definitional expansion of `CompliesWindowProbGC`. -/
theorem compliesWindowProbGC_def {k n : ℕ} (w : ℕ) (α β ε : ℝ) (S : Fin n → CompositeSymbol k) :
    CompliesWindowProbGC w α β ε S =
      (∀ (i : ℕ) (hi : i + w ≤ n), CompliesProbGC α β ε (subwindow S w i hi)) := rfl

@[simp, grind =]
theorem compliesWindowProbGC_iff {k n : ℕ} (w : ℕ) (α β ε : ℝ) (S : Fin n → CompositeSymbol k) :
    CompliesWindowProbGC w α β ε S ↔
      ∀ (i : ℕ) (hi : i + w ≤ n), CompliesProbGC α β ε (subwindow S w i hi) := Iff.rfl

end Papers.arxiv_2610_09998
end
