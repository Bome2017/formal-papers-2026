module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel A. Cardona, Adam Marton, "Revisiting
   $\mathfrak b$ and $\mathfrak d$ through Interval Structures", arXiv:2605.21215,
   https://arxiv.org/abs/2605.21215. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_21215/README.md.
-/

public import PaperLib.SetTheory.Cardinal.RelationalSystem
public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Carriers, Interval Relational Systems, and Blass's Inclusion Relation

This module defines the combinatorial and measure-theoretic carriers and interval relational
systems studied in Cardona and Marton, *Revisiting $\mathfrak{b}$ and $\mathfrak{d}$ through
Interval Structures* (`arXiv:2605.21215`), together with increasing enumeration / interval-counting
lemmas and Blass's interval-inclusion Tukey equivalence $\mathbb{I} \cong_T \mathbf{D}$.

## Main declarations

- Carriers: `StrictMonoNat` ($\omega^{\uparrow\omega}$), `InfiniteNat` ($[\omega]^\omega$),
  `CoinfiniteNat` ($[\omega]^*$), `BoundedStepStrictMono` ($\mathbf{D}_k$),
  `VariableStepStrictMono` ($\omega^{>\mathrm{id}}$), `DivergingDiffSeq` ($\omega^\omega_\uparrow$),
  `IsFinNatPartition`, `FinNatPartition` ($\mathrm{Part}(\omega)$), `InfiniteLebesguePos`
  ($\mathcal{P}_\infty(\mathbb{R}_{\ge 0})$).
- Interval relational systems: `rRelForall`, `rRelExists` ($\mathbf{R}_\iota^k$),
  `blassInclusionRel` ($\mathbb{I}$), `rColRelForall`, `rColRelExists`
  ($\mathbf{R}_\iota^{\mathrm{col}, k}$), `lRelForall`, `lRelExists` ($\mathbf{L}_\iota^k$),
  `mRelForall`, `mRelExists` ($\mathbf{M}_\iota^\varepsilon$), `rIdRelForall`, `rIdRelExists`
  ($\mathbf{R}^{\mathrm{id}}_\iota$), `rBdRelForall`, `rBdRelExists`
  ($\mathbf{R}^{\mathrm{bd}}_\iota$), `mVanishingRel` ($\mathbf{M}^{\vec{\varepsilon}}_\forall$),
  `mSumRel` ($\mathbf{M}^{\mathrm{sum}}$).
- Enumeration, interval counting, and Blass's theorem: `enumInf`, `countLt`,
  `countLt_add_ico_ncard`, `ico_inter_ncard_ge_of_enumInf`, `intervalPartition`,
  `blassInclusionRel_tukeyEquiv`, `blassInclusionRel_boundingNumber`,
  `blassInclusionRel_dominatingNumber`.

## Source correspondence

- `arXivCM2026.tex` (`arXiv:2605.21215`):
  - Section 1 (`\label{s0}`): $\omega^{\uparrow\omega}$, $[\omega]^\omega$, $\mathrm{Part}(\omega)$,
    $\mathbf{D}_k$, $[\omega]^*$, $\omega^{>\mathrm{id}}$, $\omega^\omega_\uparrow$,
    $\mathbf{R}_\iota^k$, $\mathbf{R}_\iota^{\mathrm{col}, k}$, $\mathbf{L}_\iota^k$,
    $\mathbf{M}_\iota^\varepsilon$, $\mathbf{R}^{\mathrm{id}}_\iota$,
    $\mathbf{R}^{\mathrm{bd}}_\iota$, Example `\ref{b-d}` ($\mathbf{D}$).
  - Section 2: Definitions `\ref{def:bas}`, `\ref{a130}`, and Blass's relation $\mathbb{I}$
    (p. 6).
  - Section 3: $\vartriangleleft^{\vec{\varepsilon}}_\forall$ and $\vartriangleleft^{\mathrm{sum}}$.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Cardinal

namespace Papers.arxiv_2605_21215

/-! ### Carriers for sequences, subsets, partitions, and Lebesgue-infinite sets -/

/-- The family $\omega^{\uparrow\omega}$ of strictly increasing functions `ℕ → ℕ`. -/
abbrev StrictMonoNat : Type :=
  {f : ℕ → ℕ // StrictMono f}

/-- The family $[\omega]^\omega$ of infinite subsets of `ℕ`. -/
abbrev InfiniteNat : Type :=
  {X : Set ℕ // X.Infinite}

/-- The family $[\omega]^*$ of infinite, co-infinite subsets of `ℕ`. -/
abbrev CoinfiniteNat : Type :=
  {X : Set ℕ // X.Infinite ∧ Xᶜ.Infinite}

/-- The family $\mathbf{D}_k = \omega^\omega_{>k}$ of strictly increasing functions `f : ℕ → ℕ`
whose consecutive intervals `[f(n), f(n+1))` all have cardinality strictly greater than `k`. -/
abbrev BoundedStepStrictMono (k : ℕ) : Type :=
  {f : ℕ → ℕ // StrictMono f ∧ ∀ n : ℕ, k < f (n + 1) - f n}

/-- The family $\omega^{>\mathrm{id}}$ of strictly increasing functions `f : ℕ → ℕ` satisfying
`f(n + 1) - f(n) > n` for all `n`. -/
abbrev VariableStepStrictMono : Type :=
  {f : ℕ → ℕ // StrictMono f ∧ ∀ n : ℕ, n < f (n + 1) - f n}

/-- The family $\omega^\omega_\uparrow$ of functions `f : ℕ → ℕ` whose consecutive differences
`f(n + 1) - f(n)` tend to infinity as `n → ∞`. -/
abbrev DivergingDiffSeq : Type :=
  {f : ℕ → ℕ // Filter.Tendsto (fun n ↦ f (n + 1) - f n) Filter.atTop Filter.atTop}

/-- Predicate asserting that `P : Set (Set ℕ)` is an infinite partition of `ℕ` into nonempty
finite blocks. -/
def IsFinNatPartition (P : Set (Set ℕ)) : Prop :=
  P.Infinite ∧ (∀ B ∈ P, B.Nonempty ∧ B.Finite) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ

/-- Definitional formula for `IsFinNatPartition`. -/
theorem isFinNatPartition_def (P : Set (Set ℕ)) :
    IsFinNatPartition P =
      (P.Infinite ∧ (∀ B ∈ P, B.Nonempty ∧ B.Finite) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ) :=
  rfl

/-- Characterization of `IsFinNatPartition`. -/
@[simp, grind =]
theorem isFinNatPartition_iff (P : Set (Set ℕ)) :
    IsFinNatPartition P ↔
      P.Infinite ∧ (∀ B ∈ P, B.Nonempty ∧ B.Finite) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Set.univ :=
  Iff.rfl

/-- The family $\mathrm{Part}(\omega)$ of infinite partitions of `ℕ` into finite sets. -/
abbrev FinNatPartition : Type :=
  {P : Set (Set ℕ) // IsFinNatPartition P}

/-- The family $\mathcal{P}_\infty(\mathbb{R}_{\ge 0})$ of subsets of `[0, ∞)` having infinite
Lebesgue measure. -/
abbrev InfiniteLebesguePos : Type :=
  {Y : Set ℝ // Y ⊆ Set.Ici 0 ∧ MeasureTheory.volume Y = ⊤}

/-! ### Nonemptiness instances and canonical elements -/

/-- The carrier `StrictMonoNat` is nonempty (witnessed by the identity). -/
scoped instance instNonemptyStrictMonoNat : Nonempty StrictMonoNat :=
  ⟨⟨fun n ↦ n, strictMono_id⟩⟩

/-- The carrier `InfiniteNat` is nonempty (witnessed by `Set.univ`). -/
scoped instance instNonemptyInfiniteNat : Nonempty InfiniteNat :=
  ⟨⟨Set.univ, Set.infinite_univ⟩⟩

/-- The carrier `CoinfiniteNat` is nonempty (witnessed by the even numbers). -/
scoped instance instNonemptyCoinfiniteNat : Nonempty CoinfiniteNat :=
  ⟨⟨{n : ℕ | Even n},
    (Set.infinite_range_of_injective (f := fun n : ℕ ↦ 2 * n) fun a b h ↦ by
      dsimp only at h; omega).mono (by rintro _ ⟨k, rfl⟩; exact ⟨k, two_mul k⟩),
    (Set.infinite_range_of_injective (f := fun n : ℕ ↦ 2 * n + 1) fun a b h ↦ by
      dsimp only at h; omega).mono (by rintro _ ⟨k, rfl⟩; simp)⟩⟩

/-- The carrier `BoundedStepStrictMono k` is nonempty for every `k : ℕ`. -/
scoped instance instNonemptyBoundedStepStrictMono (k : ℕ) : Nonempty (BoundedStepStrictMono k) :=
  ⟨⟨fun n ↦ (k + 1) * n,
    strictMono_nat_of_lt_succ fun n ↦ by nlinarith,
    fun n ↦ by
      dsimp only
      have h : (k + 1) * (n + 1) - (k + 1) * n = k + 1 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel_left]
      omega⟩⟩

/-- The carrier `VariableStepStrictMono` is nonempty (witnessed by `n ↦ n * n + n`). -/
scoped instance instNonemptyVariableStepStrictMono : Nonempty VariableStepStrictMono :=
  ⟨⟨fun n ↦ n * n + n,
    strictMono_nat_of_lt_succ fun n ↦ by nlinarith,
    fun n ↦ by
      dsimp only
      have h1 : (n + 1) * (n + 1) + (n + 1) = (n * n + n) + (2 * n + 2) := by ring
      omega⟩⟩

/-- The carrier `DivergingDiffSeq` is nonempty (witnessed by `n ↦ n * n`). -/
scoped instance instNonemptyDivergingDiffSeq : Nonempty DivergingDiffSeq :=
  ⟨⟨fun n ↦ n * n, by
    refine Filter.tendsto_atTop.mpr fun b ↦ ?_
    refine Filter.eventually_atTop.mpr ⟨b, fun n hn ↦ ?_⟩
    dsimp only
    have h1 : (n + 1) * (n + 1) = n * n + (2 * n + 1) := by ring
    omega⟩⟩

/-- The carrier `InfiniteLebesguePos` is nonempty (witnessed by `Set.Ici 0`). -/
scoped instance instNonemptyInfiniteLebesguePos : Nonempty InfiniteLebesguePos :=
  ⟨⟨Set.Ici 0, Subset.rfl, Real.volume_Ici⟩⟩

/-- Canonical interval partition of `ℕ` generated by `g : StrictMonoNat`, with initial block
`[0, g(1))` and subsequent blocks `[g(i+1), g(i+2))`. -/
def intervalPartition (g : StrictMonoNat) : FinNatPartition := by
  let block : ℕ → Set ℕ
    | 0 => Set.Ico 0 (g.1 1)
    | i + 1 => Set.Ico (g.1 (i + 1)) (g.1 (i + 2))
  have hblock_eq : ∀ i : ℕ, block i = Set.Ico (if i = 0 then 0 else g.1 i) (g.1 (i + 1)) := by
    intro i
    cases i <;> rfl
  have hdisj : ∀ ⦃i j : ℕ⦄, i ≠ j → Disjoint (block i) (block j) := by
    intro i j hij
    wlog hlt : i < j
    · exact (this g hblock_eq hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    rw [Set.disjoint_left]
    intro x hxi hxj
    rw [hblock_eq i] at hxi
    rw [hblock_eq j] at hxj
    have hj0 : j ≠ 0 := by omega
    simp only [Set.mem_Ico] at hxi
    simp only [hj0, ↓reduceIte, Set.mem_Ico] at hxj
    have hle : g.1 (i + 1) ≤ g.1 j := g.2.monotone hlt
    omega
  have hinj : Function.Injective block := by
    intro i j heq
    by_contra hne
    have hne_ne : (block i).Nonempty := by
      cases i with
      | zero =>
        refine ⟨0, ?_⟩
        have hpos : 0 < g.1 1 := lt_of_le_of_lt (Nat.zero_le _) (g.2 zero_lt_one)
        simp [block, hpos]
      | succ k =>
        refine ⟨g.1 (k + 1), ?_⟩
        simp [block, g.2 (Nat.lt_succ_self (k + 1))]
    obtain ⟨x, hx⟩ := hne_ne
    exact Set.disjoint_left.mp (hdisj hne) hx (heq ▸ hx)
  refine ⟨Set.range block, ?_, ?_, ?_, ?_⟩
  · exact Set.infinite_range_of_injective hinj
  · rintro _ ⟨i, rfl⟩
    cases i with
    | zero =>
      have hpos : 0 < g.1 1 := lt_of_le_of_lt (Nat.zero_le _) (g.2 zero_lt_one)
      exact ⟨⟨0, by simp [block, hpos]⟩, Set.finite_Ico 0 (g.1 1)⟩
    | succ k =>
      exact ⟨⟨g.1 (k + 1), by simp [block, g.2 (Nat.lt_succ_self (k + 1))]⟩,
        Set.finite_Ico _ _⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hdisj fun hij ↦ hne (congrArg block hij)
  · ext x
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
    have hex : ∃ n : ℕ, x < g.1 (n + 1) :=
      ⟨x, lt_of_lt_of_le (Nat.lt_succ_self x) (g.2.id_le (x + 1))⟩
    have hm : x < g.1 (Nat.find hex + 1) := Nat.find_spec hex
    refine ⟨Nat.find hex, ?_⟩
    rcases hm_eq : Nat.find hex with _ | k
    · rw [hm_eq] at hm
      simp only [block, Set.mem_Ico, zero_le, true_and]
      exact hm
    · rw [hm_eq] at hm
      have hnot : ¬ x < g.1 (k + 1) :=
        Nat.find_min hex (hm_eq ▸ Nat.lt_succ_self k)
      simp only [block, Set.mem_Ico]
      exact ⟨not_lt.mp hnot, hm⟩

/-- The carrier `FinNatPartition` is nonempty (witnessed by `intervalPartition`). -/
scoped instance instNonemptyFinNatPartition : Nonempty FinNatPartition :=
  ⟨intervalPartition ⟨fun n ↦ n, strictMono_id⟩⟩

/-! ### Interval relational systems from Cardona–Marton (`arXiv:2605.21215`) -/

/-- Universal interval counting relation $f \sqsubset_\forall^k X$: for all sufficiently large
`n`, $|[f(n), f(n+1)) \cap X| \le k$. -/
def rRelForall (k : ℕ) (f : StrictMonoNat) (X : InfiniteNat) : Prop :=
  ∀ᶠ n in Filter.atTop, (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ X.1).ncard ≤ k

/-- Existential interval counting relation $f \sqsubset_\exists^k X$: for infinitely many `n`,
$|[f(n), f(n+1)) \cap X| \le k$. -/
def rRelExists (k : ℕ) (f : StrictMonoNat) (X : InfiniteNat) : Prop :=
  ∃ᶠ n in Filter.atTop, (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ X.1).ncard ≤ k

/-- Blass's interval inclusion relation $f \sqsubseteq g$: for all sufficiently large `n`,
there exists `m` with $[f(m), f(m+1)) \subseteq [g(n), g(n+1))$. -/
def blassInclusionRel (f g : StrictMonoNat) : Prop :=
  ∀ᶠ n in Filter.atTop, ∃ m : ℕ, Set.Ico (f.1 m) (f.1 (m + 1)) ⊆ Set.Ico (g.1 n) (g.1 (n + 1))

/-- Universal colored interval relation $f \sqsubset_\forall^{\mathrm{col}, k} \mathcal{P}$:
eventually $[f(n), f(n+1))$ meets at most `k` blocks of $\mathcal{P}$. -/
def rColRelForall (k : ℕ) (f : StrictMonoNat) (P : FinNatPartition) : Prop :=
  ∀ᶠ n in Filter.atTop, {B ∈ P.1 | (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ B).Nonempty}.ncard ≤ k

/-- Existential colored interval relation $f \sqsubset_\exists^{\mathrm{col}, k} \mathcal{P}$:
infinitely often $[f(n), f(n+1))$ meets at most `k` blocks of $\mathcal{P}$. -/
def rColRelExists (k : ℕ) (f : StrictMonoNat) (P : FinNatPartition) : Prop :=
  ∃ᶠ n in Filter.atTop, {B ∈ P.1 | (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ B).Nonempty}.ncard ≤ k

/-- Universal co-infinite interval relation $f \sqsubset_\forall^k X$ on $\mathbf{D}_k \times
[\omega]^*$. -/
def lRelForall (k : ℕ) (f : BoundedStepStrictMono k) (X : CoinfiniteNat) : Prop :=
  ∀ᶠ n in Filter.atTop, (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ X.1).ncard ≤ k

/-- Existential co-infinite interval relation $f \sqsubset_\exists^k X$ on $\mathbf{D}_k \times
[\omega]^*$. -/
def lRelExists (k : ℕ) (f : BoundedStepStrictMono k) (X : CoinfiniteNat) : Prop :=
  ∃ᶠ n in Filter.atTop, (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ X.1).ncard ≤ k

/-- Universal Lebesgue-measure interval relation $f \vartriangleleft_\forall^\varepsilon Y$ on
$\omega^{\uparrow\omega} \times \mathcal{P}_\infty(\mathbb{R}_{\ge 0})$. -/
def mRelForall (ε : ℝ) (f : StrictMonoNat) (Y : InfiniteLebesguePos) : Prop :=
  ∀ᶠ n in Filter.atTop,
    MeasureTheory.volume (Set.Ico (f.1 n : ℝ) (f.1 (n + 1) : ℝ) ∩ Y.1) ≤ ENNReal.ofReal ε

/-- Existential Lebesgue-measure interval relation $f \vartriangleleft_\exists^\varepsilon Y$ on
$\omega^{\uparrow\omega} \times \mathcal{P}_\infty(\mathbb{R}_{\ge 0})$. -/
def mRelExists (ε : ℝ) (f : StrictMonoNat) (Y : InfiniteLebesguePos) : Prop :=
  ∃ᶠ n in Filter.atTop,
    MeasureTheory.volume (Set.Ico (f.1 n : ℝ) (f.1 (n + 1) : ℝ) ∩ Y.1) ≤ ENNReal.ofReal ε

/-- Universal variable-threshold interval relation $f \sqsubset^{\mathrm{id}}_\forall X$ on
$\omega^{>\mathrm{id}} \times [\omega]^\omega$. -/
def rIdRelForall (f : VariableStepStrictMono) (X : InfiniteNat) : Prop :=
  ∀ᶠ n in Filter.atTop, (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ X.1).ncard ≤ n

/-- Existential variable-threshold interval relation $f \sqsubset^{\mathrm{id}}_\exists X$ on
$\omega^{>\mathrm{id}} \times [\omega]^\omega$. -/
def rIdRelExists (f : VariableStepStrictMono) (X : InfiniteNat) : Prop :=
  ∃ᶠ n in Filter.atTop, (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ X.1).ncard ≤ n

/-- Universal bounded-threshold interval relation $f \sqsubset^{\mathrm{bd}}_\forall X$ on
$\omega^\omega_\uparrow \times [\omega]^\omega$. -/
def rBdRelForall (f : DivergingDiffSeq) (X : InfiniteNat) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in Filter.atTop, (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ X.1).ncard ≤ k

/-- Existential bounded-threshold interval relation $f \sqsubset^{\mathrm{bd}}_\exists X$ on
$\omega^\omega_\uparrow \times [\omega]^\omega$. -/
def rBdRelExists (f : DivergingDiffSeq) (X : InfiniteNat) : Prop :=
  ∃ k : ℕ, ∃ᶠ n in Filter.atTop, (Set.Ico (f.1 n) (f.1 (n + 1)) ∩ X.1).ncard ≤ k

/-- Vanishing-sequence Lebesgue interval relation $f \vartriangleleft^{\vec{\varepsilon}}_\forall Y$
from Section 3. -/
def mVanishingRel (ε : ℕ → ℝ) (f : StrictMonoNat) (Y : InfiniteLebesguePos) : Prop :=
  ∀ᶠ n in Filter.atTop,
    MeasureTheory.volume (Set.Ico (f.1 n : ℝ) (f.1 (n + 1) : ℝ) ∩ Y.1) ≤ ENNReal.ofReal (ε n)

/-- Summable Lebesgue interval capture relation $f \vartriangleleft^{\mathrm{sum}} Y$ from
Section 3. -/
def mSumRel (f : StrictMonoNat) (Y : InfiniteLebesguePos) : Prop :=
  (∑' n : ℕ, MeasureTheory.volume (Set.Ico (f.1 n : ℝ) (f.1 (n + 1) : ℝ) ∩ Y.1)) < ⊤

/-! ### Increasing enumeration and interval counting helpers -/

/-- The strictly increasing enumeration `x₀ < x₁ < x₂ < ...` of an infinite subset
`X : InfiniteNat`. -/
noncomputable def enumInf (X : InfiniteNat) (n : ℕ) : ℕ :=
  Nat.nth (· ∈ X.1) n

/-- `enumInf X` is strictly increasing. -/
theorem strictMono_enumInf (X : InfiniteNat) : StrictMono (enumInf X) :=
  Nat.nth_strictMono X.2

/-- Every value `enumInf X n` belongs to `X.1`. -/
theorem enumInf_mem (X : InfiniteNat) (n : ℕ) : enumInf X n ∈ X.1 :=
  Nat.nth_mem_of_infinite X.2 n

/-- The range of `enumInf X` is infinite. -/
theorem infinite_range_enumInf (X : InfiniteNat) : (Set.range (enumInf X)).Infinite :=
  Set.infinite_range_of_injective (strictMono_enumInf X).injective

/-- Number of elements of `X.1` strictly less than `m`. -/
noncomputable def countLt (X : InfiniteNat) (m : ℕ) : ℕ := by
  classical
  exact Nat.count (· ∈ X.1) m

/-- `countLt X m` equals `(Set.Iio m ∩ X.1).ncard`. -/
theorem countLt_eq_ncard (X : InfiniteNat) (m : ℕ) :
    countLt X m = (Set.Iio m ∩ X.1).ncard := by
  classical
  change Nat.count (· ∈ X.1) m = _
  rw [Nat.count_eq_card_filter_range,
    ← Set.ncard_coe_finset ((Finset.range m).filter (· ∈ X.1))]
  congr 1
  ext x
  simp [Set.mem_Iio]

/-- Fundamental Galois connection between `countLt X` and `enumInf X`:
`countLt X a ≤ b ↔ a ≤ enumInf X b`. -/
theorem countLt_le_iff_le_enumInf (X : InfiniteNat) {a b : ℕ} :
    countLt X a ≤ b ↔ a ≤ enumInf X b := by
  classical
  change Nat.count (· ∈ X.1) a ≤ b ↔ a ≤ Nat.nth (· ∈ X.1) b
  exact Nat.count_le_iff_le_nth X.2

/-- Additivity of `countLt` across `[a, b)` for `a ≤ b`:
`countLt X a + (Set.Ico a b ∩ X.1).ncard = countLt X b`. -/
theorem countLt_add_ico_ncard (X : InfiniteNat) {a b : ℕ} (hab : a ≤ b) :
    countLt X a + (Set.Ico a b ∩ X.1).ncard = countLt X b := by
  rw [countLt_eq_ncard, countLt_eq_ncard, ← Set.ncard_union_eq]
  · congr 1
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
    refine ⟨?_, ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨_, h2⟩, h3⟩)
      · exact ⟨lt_of_lt_of_le h1 hab, h2⟩
      · exact ⟨h2, h3⟩
    · rintro ⟨h1, h2⟩
      by_cases hxa : x < a
      · exact Or.inl ⟨hxa, h2⟩
      · exact Or.inr ⟨⟨not_lt.mp hxa, h1⟩, h2⟩
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico] at hx1 hx2
    omega

/-- Any `m` consecutive elements of `enumInf X` starting at `i` lie inside
`[enumInf X i, enumInf X (i + m))`, so `(Set.Ico (enumInf X i) (enumInf X (i + m)) ∩ X.1).ncard ≥
m`. -/
theorem ico_inter_ncard_ge_of_enumInf (X : InfiniteNat) (i m : ℕ) :
    m ≤ (Set.Ico (enumInf X i) (enumInf X (i + m)) ∩ X.1).ncard := by
  classical
  have hle : enumInf X i ≤ enumInf X (i + m) :=
    (strictMono_enumInf X).monotone (Nat.le_add_right i m)
  have hadd := countLt_add_ico_ncard X hle
  have hc1 : countLt X (enumInf X i) = i := Nat.count_nth_of_infinite X.2 i
  have hc2 : countLt X (enumInf X (i + m)) = i + m := Nat.count_nth_of_infinite X.2 (i + m)
  omega

/-! ### Blass's interval inclusion relation $\mathbb{I} \cong_T \mathbf{D}$ -/

/-- Auxiliary rapidly growing sequence used to witness $\mathbb{I} \preceq_T \mathbf{D}$. -/
def blassSparseSeq (g : StrictMonoNat) : ℕ → ℕ
  | 0 => g.1 0
  | n + 1 => g.1 (blassSparseSeq g n + 1) + 1

/-- `blassSparseSeq g` is strictly monotone. -/
theorem strictMono_blassSparseSeq (g : StrictMonoNat) : StrictMono (blassSparseSeq g) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    simp only [blassSparseSeq]
    have h1 : blassSparseSeq g n < blassSparseSeq g n + 1 := Nat.lt_succ_self _
    have h2 : blassSparseSeq g n + 1 ≤ g.1 (blassSparseSeq g n + 1) :=
      g.2.id_le (blassSparseSeq g n + 1)
    omega

/-- Blass's interval inclusion relation $\mathbb{I}$ is Tukey equivalent to $\mathbf{D} =
\langle \omega^{\uparrow\omega}, \omega^{\uparrow\omega}, \le^* \rangle$ (Blass 2010). -/
theorem blassInclusionRel_tukeyEquiv :
    SetTheory.RelTukeyEquiv blassInclusionRel SetTheory.eventuallyLeStrictMono := by
  refine ⟨?_, ?_⟩
  · let ψMinus : StrictMonoNat → StrictMonoNat :=
      fun f ↦ ⟨fun n ↦ f.1 (n + 1), f.2.comp (fun a b hab ↦ Nat.add_lt_add_right hab 1)⟩
    let ψPlus : StrictMonoNat → StrictMonoNat :=
      fun g ↦ ⟨blassSparseSeq g, strictMono_blassSparseSeq g⟩
    refine ⟨ψMinus, ψPlus, fun f g hle ↦ ?_⟩
    rw [SetTheory.eventuallyLeStrictMono_iff, Filter.eventually_atTop] at hle
    obtain ⟨N₀, hN₀⟩ := hle
    have hgrow : ∃ N₁ : ℕ, N₀ ≤ (ψPlus g).1 N₁ :=
      ⟨N₀, (ψPlus g).2.id_le N₀⟩
    obtain ⟨N₁, hN₁⟩ := hgrow
    rw [blassInclusionRel, Filter.eventually_atTop]
    refine ⟨N₁, fun n hn ↦ ⟨(ψPlus g).1 n + 1, ?_⟩⟩
    intro x hx
    simp only [Set.mem_Ico] at hx ⊢
    have hge : N₀ ≤ (ψPlus g).1 n + 1 :=
      le_trans (le_trans hN₁ ((ψPlus g).2.monotone hn)) (Nat.le_succ _)
    have hstep1 : (ψPlus g).1 n < f.1 ((ψPlus g).1 n + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (f.2.id_le ((ψPlus g).1 n + 1))
    have hstep2 : f.1 ((ψPlus g).1 n + 1 + 1) < (ψPlus g).1 (n + 1) := by
      have hle' := hN₀ ((ψPlus g).1 n + 1) hge
      simp only [ψMinus, ψPlus, blassSparseSeq] at hle' ⊢
      omega
    omega
  · let ψMinus : StrictMonoNat → StrictMonoNat := id
    let ψPlus : StrictMonoNat → StrictMonoNat :=
      fun g ↦ ⟨fun n ↦ g.1 (2 * n + 1), strictMono_nat_of_lt_succ fun n ↦ g.2 (by omega)⟩
    refine ⟨ψMinus, ψPlus, fun f g hinc ↦ ?_⟩
    rw [blassInclusionRel, Filter.eventually_atTop] at hinc
    obtain ⟨N, hN⟩ := hinc
    rw [SetTheory.eventuallyLeStrictMono_iff, Filter.eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have hstep : ∀ d : ℕ, ∃ m : ℕ, d ≤ m ∧
        Set.Ico (f.1 m) (f.1 (m + 1)) ⊆ Set.Ico (g.1 (n + d)) (g.1 (n + d + 1)) := by
      intro d
      induction d with
      | zero =>
        obtain ⟨m₀, hm₀⟩ := hN n hn
        exact ⟨m₀, Nat.zero_le m₀, hm₀⟩
      | succ k ih =>
        obtain ⟨mk, hmk_ge, hmk⟩ := ih
        obtain ⟨mk', hmk'⟩ := hN (n + (k + 1)) (by omega)
        have hmem1 : f.1 mk ∈ Set.Ico (g.1 (n + k)) (g.1 (n + k + 1)) :=
          hmk ⟨le_rfl, f.2 (Nat.lt_succ_self mk)⟩
        have hmem2 : f.1 mk' ∈ Set.Ico (g.1 (n + (k + 1))) (g.1 (n + (k + 1) + 1)) :=
          hmk' ⟨le_rfl, f.2 (Nat.lt_succ_self mk')⟩
        simp only [Set.mem_Ico] at hmem1 hmem2
        have hlt_m : mk < mk' := by
          rw [← f.2.lt_iff_lt]
          have hg_eq : g.1 (n + k + 1) = g.1 (n + (k + 1)) := congrArg g.1 (by omega)
          omega
        exact ⟨mk', by omega, hmk'⟩
    obtain ⟨m, hm_ge, hm⟩ := hstep n
    have hmem : f.1 m ∈ Set.Ico (g.1 (n + n)) (g.1 (n + n + 1)) :=
      hm ⟨le_rfl, f.2 (Nat.lt_succ_self m)⟩
    simp only [Set.mem_Ico] at hmem
    have h2n : g.1 (n + n + 1) = (ψPlus g).1 n := congrArg g.1 (by omega)
    exact le_trans (f.2.monotone hm_ge) (le_of_lt (h2n ▸ hmem.2))

/-- `blassInclusionRel` admits an unbounded set. -/
theorem exists_isRelUnbounded_blassInclusionRel :
    ∃ F : Set StrictMonoNat, SetTheory.IsRelUnbounded blassInclusionRel F := by
  obtain ⟨ψMinus, _, hconn⟩ := blassInclusionRel_tukeyEquiv.2
  obtain ⟨F, hF⟩ := SetTheory.exists_isRelUnbounded_eventuallyLeStrictMono
  exact ⟨ψMinus '' F, hconn.image_isRelUnbounded hF⟩

/-- `blassInclusionRel` admits a dominating set. -/
theorem exists_isRelDominating_blassInclusionRel :
    ∃ D : Set StrictMonoNat, SetTheory.IsRelDominating blassInclusionRel D := by
  obtain ⟨_, ψPlus, hconn⟩ := blassInclusionRel_tukeyEquiv.1
  obtain ⟨D, hD⟩ := SetTheory.exists_isRelDominating_eventuallyLeStrictMono
  exact ⟨ψPlus '' D, hconn.image_isRelDominating hD⟩

/-- The bounding number of Blass's relation $\mathbb{I}$ equals $\mathfrak{b}$. -/
theorem blassInclusionRel_boundingNumber :
    SetTheory.relBoundingNumber blassInclusionRel = Cardinal.boundingNumber :=
  (blassInclusionRel_tukeyEquiv.relBoundingNumber_eq
    exists_isRelUnbounded_blassInclusionRel
    SetTheory.exists_isRelUnbounded_eventuallyLeStrictMono).trans
    SetTheory.relBoundingNumber_eventuallyLeStrictMono

/-- The dominating number of Blass's relation $\mathbb{I}$ equals $\mathfrak{d}$. -/
theorem blassInclusionRel_dominatingNumber :
    SetTheory.relDominatingNumber blassInclusionRel = Cardinal.dominatingNumber :=
  (blassInclusionRel_tukeyEquiv.relDominatingNumber_eq
    exists_isRelDominating_blassInclusionRel
    SetTheory.exists_isRelDominating_eventuallyLeStrictMono).trans
    SetTheory.relDominatingNumber_eventuallyLeStrictMono

end Papers.arxiv_2605_21215
