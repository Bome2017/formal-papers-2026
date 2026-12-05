module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurab Bardhan, Nipen Saikia, "Analytic
   proofs of Andrews-Bachraoui identities related to two-color partitions with evens in one
   color", arXiv:2607.07079, https://arxiv.org/abs/2607.07079. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Two-Color Partitions with Evens in One Color and Generating Functions
Formalization of the two-color partition functions $F(n)$, $F_0(n)$, $F_1(n)$, and $H(n)$
of Andrews and Bardhan--Saikia, their parity laws, overpartition formulas, formal $q$-series
identities, and analytic infinite-product generating functions on $\lVert q \rVert < 1$.
## Main declarations
- Combinatorial & overpartition results (`PartColor`, `TwoColorPartition`, `twoColorCount`,
  `evenRedCount`, `oddRedCount`, `colorDistinctCount`, `evenRedCount_two_mul_add_one`,
  `twoColorCount_eq_overpartitionCount`, `two_mul_evenRedCount_eq`, `two_mul_oddRedCount_eq`).
- Formal $q$-series & analytic identities (`evenRedSeries`, `oddRedSeries`, `colorDistinctSeries`,
  `evenRedSeries_mul_qPochhammer`, `oddRedSeries_mul_qPochhammer`, `tsum_twoColorCount`,
  `tsum_two_mul_evenRedCount`, `tsum_two_mul_oddRedCount`, `tsum_evenRedCount`, `tsum_oddRedCount`).
## Source correspondence & errata
Bardhan and Saikia, `2-color-ident.tex`. Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2607_07079
open PowerSeries (X expand rescale pentagonalSeries)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Two-Color Partitions with Evens in One Color -/
/-- Color assigned to a part in a two-color partition (`red` or `blue`). -/
inductive PartColor : Type | red : PartColor | blue : PartColor deriving DecidableEq, Repr
instance : Fintype PartColor where
  elems := {PartColor.red, PartColor.blue}
  complete c := by cases c <;> simp
@[simp] theorem PartColor.red_ne_blue : PartColor.red ≠ PartColor.blue := by decide
@[simp] theorem PartColor.blue_ne_red : PartColor.blue ≠ PartColor.red := by decide
theorem PartColor.eq_red_or_blue (c : PartColor) :
    c = PartColor.red ∨ c = PartColor.blue := by cases c <;> simp
@[simp] theorem PartColor.ne_blue_iff {c : PartColor} :
    c ≠ PartColor.blue ↔ c = PartColor.red := by cases c <;> simp
@[simp] theorem PartColor.ne_red_iff {c : PartColor} :
    c ≠ PartColor.red ↔ c = PartColor.blue := by cases c <;> simp
/-- Two-color partition of `n` where odd parts may be `red`/`blue` and even parts are `blue`. -/
@[ext] structure TwoColorPartition (n : ℕ) : Type where
  /-- Multiset of colored parts `(size, color)`. -/
  parts : Multiset (ℕ × PartColor)
  /-- Positivity of part sizes. -/
  parts_pos : ∀ p ∈ parts, 0 < p.1
  /-- Even parts are colored `PartColor.blue`. -/
  even_blue : ∀ p ∈ parts, Even p.1 → p.2 = PartColor.blue
  /-- Sum of part sizes equals `n`. -/
  parts_sum : (parts.map Prod.fst).sum = n
instance (n : ℕ) : DecidableEq (TwoColorPartition n) := fun p q ↦
  decidable_of_iff (p.parts = q.parts) TwoColorPartition.ext_iff.symm
theorem TwoColorPartition.parts_injective (n : ℕ) :
    Function.Injective (TwoColorPartition.parts (n := n)) := fun _ _ h ↦ TwoColorPartition.ext h
theorem TwoColorPartition.odd_of_mem_red {n : ℕ} {p : TwoColorPartition n} {a : ℕ}
    (ha : (a, PartColor.red) ∈ p.parts) : ¬ Even a :=
  fun hev ↦ PartColor.red_ne_blue (p.even_blue (a, PartColor.red) ha hev)
@[simp] theorem TwoColorPartition.parts_zero (p : TwoColorPartition 0) : p.parts = 0 := by
  by_contra h; obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h; have := p.parts_pos x hx
  have hle : x.1 ≤ (p.parts.map Prod.fst).sum :=
    Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) x.1 (Multiset.mem_map_of_mem Prod.fst hx)
  rw [p.parts_sum] at hle; omega
instance : Inhabited (TwoColorPartition 0) := ⟨⟨0, by simp, by simp, by simp⟩⟩
@[simp] theorem TwoColorPartition.default_parts : (default : TwoColorPartition 0).parts = 0 := rfl
instance : Unique (TwoColorPartition 0) where uniq p := TwoColorPartition.ext (by simp)
/-- Construct a `TwoColorPartition n` from an explicit list of `(size, color)` pairs. -/
@[expose] def TwoColorPartition.ofList (n : ℕ) (l : List (ℕ × PartColor))
    (hpos : ∀ p ∈ l, 0 < p.1) (heven : ∀ p ∈ l, Even p.1 → p.2 = PartColor.blue)
    (hsum : (l.map Prod.fst).sum = n) : TwoColorPartition n :=
  ⟨l, fun _ hp ↦ hpos _ (Multiset.mem_coe.mp hp),
    fun _ hp hev ↦ heven _ (Multiset.mem_coe.mp hp) hev, by simpa using hsum⟩
theorem TwoColorPartition.ofList_def (n : ℕ) (l : List (ℕ × PartColor))
    (hpos : ∀ p ∈ l, 0 < p.1) (heven : ∀ p ∈ l, Even p.1 → p.2 = PartColor.blue)
    (hsum : (l.map Prod.fst).sum = n) : TwoColorPartition.ofList n l hpos heven hsum =
      ⟨l, fun _ hp ↦ hpos _ (Multiset.mem_coe.mp hp),
        fun _ hp hev ↦ heven _ (Multiset.mem_coe.mp hp) hev, by simpa using hsum⟩ := rfl
@[simp] theorem TwoColorPartition.ofList_parts (n : ℕ) (l : List (ℕ × PartColor))
    (hpos : ∀ p ∈ l, 0 < p.1) (heven : ∀ p ∈ l, Even p.1 → p.2 = PartColor.blue)
    (hsum : (l.map Prod.fst).sum = n) :
    (TwoColorPartition.ofList n l hpos heven hsum).parts = l := rfl

/-! ### Parity-Splitting Equivalence and `Fintype` Instance -/
lemma filter_red_map_red_add_blue (r b : Multiset ℕ) :
    (r.map (·, PartColor.red) + b.map (·, PartColor.blue)).filter (fun x ↦ x.2 = PartColor.red) =
      r.map (·, PartColor.red) := by
  rw [Multiset.filter_add, Multiset.filter_eq_self.mpr (by simp),
    Multiset.filter_eq_nil.mpr (by simp), add_zero]
lemma filter_blue_map_red_add_blue (r b : Multiset ℕ) :
    (r.map (·, PartColor.red) + b.map (·, PartColor.blue)).filter (fun x ↦ x.2 = PartColor.blue) =
      b.map (·, PartColor.blue) := by
  rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr (by simp), zero_add,
    Multiset.filter_eq_self.mpr (by simp)]
lemma map_fst_map_color (s : Multiset ℕ) (c : PartColor) :
    (s.map (·, c)).map Prod.fst = s := by simp
lemma mem_map_fst_filter_pos {n : ℕ} (p : TwoColorPartition n) (c : PartColor)
    {a : ℕ} (ha : a ∈ (p.parts.filter fun x ↦ x.2 = c).map Prod.fst) : 0 < a := by
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
  exact p.parts_pos x (Multiset.mem_of_mem_filter hx)
lemma red_add_blue_parts_sum {n : ℕ} (p : TwoColorPartition n) :
    ((p.parts.filter fun x ↦ x.2 = PartColor.red).map Prod.fst).sum +
      ((p.parts.filter fun x ↦ x.2 = PartColor.blue).map Prod.fst).sum = n := by
  rw [← Multiset.sum_add, ← Multiset.map_add]; conv_rhs => rw [← p.parts_sum]
  congr 2; ext ⟨a, c⟩; cases c <;> simp [add_comm]
lemma prod_heq_of_parts_eq {n : ℕ} {P Q : ∀ k, Nat.Partition k → Prop} {k₁ k₂ : ℕ}
    (hk : k₁ = k₂) {r₁ : Subtype (P k₁)} {r₂ : Subtype (P k₂)}
    {b₁ : Subtype (Q (n - k₁))} {b₂ : Subtype (Q (n - k₂))}
    (h1 : r₁.1.parts = r₂.1.parts) (h2 : b₁.1.parts = b₂.1.parts) : HEq (r₁, b₁) (r₂, b₂) := by
  subst hk
  exact heq_of_eq
    (Prod.ext (Subtype.ext (Nat.Partition.ext h1)) (Subtype.ext (Nat.Partition.ext h2)))
lemma odds_part_heq {n k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {r₁ : {r // r ∈ Nat.Partition.odds k₁}} {r₂ : {r // r ∈ Nat.Partition.odds k₂}}
    {b₁ : Nat.Partition (n - k₁)} {b₂ : Nat.Partition (n - k₂)}
    (h1 : r₁.1.parts = r₂.1.parts) (h2 : b₁.parts = b₂.parts) : HEq (r₁, b₁) (r₂, b₂) := by
  subst hk; exact heq_of_eq (Prod.ext (Subtype.ext (Nat.Partition.ext h1)) (Nat.Partition.ext h2))
/-- Canonical bijection decomposing a two-color partition of `n` into its odd red parts
(summing to `k ≤ n`) and its blue parts (an unrestricted partition of `n - k`). -/
@[expose] def twoColorPartitionEquivOddsProd (n : ℕ) :
    TwoColorPartition n ≃
      Σ k : Fin (n + 1), {r // r ∈ Nat.Partition.odds k.1} × Nat.Partition (n - k.1) where
  toFun p :=
    have hsum := red_add_blue_parts_sum p
    ⟨⟨((p.parts.filter fun x ↦ x.2 = PartColor.red).map Prod.fst).sum,
        Nat.lt_succ_of_le (by omega)⟩,
      ⟨⟨(p.parts.filter fun x ↦ x.2 = PartColor.red).map Prod.fst,
        @fun _ ha ↦ mem_map_fst_filter_pos p PartColor.red ha, rfl⟩, by
        simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
          Finset.mem_univ, true_and]
        intro a ha hev; obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
        exact PartColor.red_ne_blue
          ((Multiset.mem_filter.mp hx).2 ▸ p.even_blue x (Multiset.mem_of_mem_filter hx) hev)⟩,
      ⟨(p.parts.filter fun x ↦ x.2 = PartColor.blue).map Prod.fst,
        @fun _ ha ↦ mem_map_fst_filter_pos p PartColor.blue ha, by dsimp only; omega⟩⟩
  invFun y := ⟨y.2.1.1.parts.map (·, PartColor.red) + y.2.2.parts.map (·, PartColor.blue),
      fun _ hx ↦ by
        rcases Multiset.mem_add.mp hx with hx | hx <;> obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
        exacts [y.2.1.1.parts_pos ha, y.2.2.parts_pos ha],
      fun _ hx hev ↦ by
        rcases Multiset.mem_add.mp hx with hx | hx <;> obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
        · have hy := y.2.1.2
          simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
            Finset.mem_univ, true_and] at hy
          exact absurd hev (hy a ha)
        · rfl,
      by simp [y.2.1.1.parts_sum, y.2.2.parts_sum, Nat.add_sub_of_le (Nat.lt_succ_iff.mp y.1.2)]⟩
  left_inv p := TwoColorPartition.ext <| by
    have hmap : ∀ c : PartColor, ((p.parts.filter fun x ↦ x.2 = c).map Prod.fst).map (·, c) =
        p.parts.filter fun x ↦ x.2 = c := fun c ↦ by
      rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id (p.parts.filter fun x ↦ x.2 = c)]
      exact Multiset.map_congr rfl fun x hx ↦ Prod.ext rfl (Multiset.mem_filter.mp hx).2.symm
    dsimp; rw [hmap PartColor.red, hmap PartColor.blue]; ext ⟨a, c⟩; cases c <;> simp [add_comm]
  right_inv y := by
    obtain ⟨⟨k, hk⟩, ⟨r, hr⟩, b⟩ := y
    have hk' : (((r.parts.map (·, PartColor.red) + b.parts.map (·, PartColor.blue)).filter
        fun x ↦ x.2 = PartColor.red).map Prod.fst).sum = k := by
      rw [filter_red_map_red_add_blue, map_fst_map_color, r.parts_sum]
    refine Sigma.ext (Fin.ext hk') (odds_part_heq hk' ?_ ?_)
    · dsimp; rw [filter_red_map_red_add_blue, map_fst_map_color]
    · dsimp; rw [filter_blue_map_red_add_blue, map_fst_map_color]
@[simp] theorem twoColorPartitionEquivOddsProd_apply_fst_val (n : ℕ) (p : TwoColorPartition n) :
    (twoColorPartitionEquivOddsProd n p).1.1 =
      ((p.parts.filter fun x ↦ x.2 = PartColor.red).map Prod.fst).sum := rfl
@[simp] theorem twoColorPartitionEquivOddsProd_apply_snd_fst_parts (n : ℕ)
    (p : TwoColorPartition n) : (twoColorPartitionEquivOddsProd n p).2.1.1.parts =
      (p.parts.filter fun x ↦ x.2 = PartColor.red).map Prod.fst := rfl
@[simp] theorem twoColorPartitionEquivOddsProd_apply_snd_snd_parts (n : ℕ)
    (p : TwoColorPartition n) : (twoColorPartitionEquivOddsProd n p).2.2.parts =
      (p.parts.filter fun x ↦ x.2 = PartColor.blue).map Prod.fst := rfl
@[simp] theorem twoColorPartitionEquivOddsProd_symm_apply_parts (n : ℕ)
    (y : Σ k : Fin (n + 1), {r // r ∈ Nat.Partition.odds k.1} × Nat.Partition (n - k.1)) :
    ((twoColorPartitionEquivOddsProd n).symm y).parts =
      y.2.1.1.parts.map (·, PartColor.red) + y.2.2.parts.map (·, PartColor.blue) := rfl
noncomputable instance (n : ℕ) : Fintype (TwoColorPartition n) :=
  Fintype.ofEquiv _ (twoColorPartitionEquivOddsProd n).symm

/-! ### Predicates and Counting Functions $F(n)$, $F_0(n)$, $F_1(n)$, $H(n)$ -/
/-- Number of odd parts colored `PartColor.red` in a two-color partition `p`. -/
@[expose] def redOddCount {n : ℕ} (p : TwoColorPartition n) : ℕ :=
  (p.parts.filter fun x ↦ Odd x.1 ∧ x.2 = PartColor.red).card
theorem redOddCount_def {n : ℕ} (p : TwoColorPartition n) :
    redOddCount p = (p.parts.filter fun x ↦ Odd x.1 ∧ x.2 = PartColor.red).card := rfl
theorem redOddCount_eq_filter_red {n : ℕ} (p : TwoColorPartition n) :
    redOddCount p = (p.parts.filter fun x ↦ x.2 = PartColor.red).card := by
  rw [redOddCount_def]; congr 1
  exact Multiset.filter_congr fun x hx ↦ ⟨fun h ↦ h.2, fun h ↦
    ⟨Nat.not_even_iff_odd.mp fun hev ↦ PartColor.red_ne_blue (h ▸ p.even_blue x hx hev), h⟩⟩
@[simp] theorem redOddCount_zero (p : TwoColorPartition 0) : redOddCount p = 0 := by
  rw [redOddCount_eq_filter_red]; simp
theorem twoColorPartitionEquivOddsProd_apply_redOddCount (n : ℕ)
    (p : TwoColorPartition n) :
    (twoColorPartitionEquivOddsProd n p).2.1.1.parts.card = redOddCount p := by
  rw [redOddCount_eq_filter_red, twoColorPartitionEquivOddsProd_apply_snd_fst_parts,
    Multiset.card_map]
@[simp] theorem redOddCount_twoColorPartitionEquivOddsProd_symm (n : ℕ)
    (y : Σ k : Fin (n + 1), {r // r ∈ Nat.Partition.odds k.1} × Nat.Partition (n - k.1)) :
    redOddCount ((twoColorPartitionEquivOddsProd n).symm y) = y.2.1.1.parts.card := by
  rw [redOddCount_eq_filter_red, twoColorPartitionEquivOddsProd_symm_apply_parts,
    filter_red_map_red_add_blue, Multiset.card_map]
/-- Predicate expressing that a two-color partition has an even number of red odd parts. -/
@[expose] def IsEvenRed {n : ℕ} (p : TwoColorPartition n) : Prop := Even (redOddCount p)
theorem IsEvenRed_def {n : ℕ} (p : TwoColorPartition n) :
    IsEvenRed p ↔ Even (redOddCount p) := Iff.rfl
@[simp, grind =] theorem isEvenRed_iff {n : ℕ} {p : TwoColorPartition n} :
    IsEvenRed p ↔ Even (redOddCount p) := Iff.rfl
instance {n : ℕ} (p : TwoColorPartition n) : Decidable (IsEvenRed p) :=
  inferInstanceAs (Decidable (Even (redOddCount p)))
/-- Predicate expressing that a two-color partition has an odd number of red odd parts. -/
@[expose] def IsOddRed {n : ℕ} (p : TwoColorPartition n) : Prop := Odd (redOddCount p)
theorem IsOddRed_def {n : ℕ} (p : TwoColorPartition n) : IsOddRed p ↔ Odd (redOddCount p) := Iff.rfl
@[simp, grind =] theorem isOddRed_iff {n : ℕ} {p : TwoColorPartition n} :
    IsOddRed p ↔ Odd (redOddCount p) := Iff.rfl
instance {n : ℕ} (p : TwoColorPartition n) : Decidable (IsOddRed p) :=
  inferInstanceAs (Decidable (Odd (redOddCount p)))
theorem not_isEvenRed_iff {n : ℕ} (p : TwoColorPartition n) :
    ¬ IsEvenRed p ↔ IsOddRed p := Nat.not_even_iff_odd
theorem not_isOddRed_iff {n : ℕ} (p : TwoColorPartition n) :
    ¬ IsOddRed p ↔ IsEvenRed p := Nat.not_odd_iff_even
/-- Predicate expressing that a two-color partition has no repeated parts of the same color. -/
@[expose] def IsColorDistinct {n : ℕ} (p : TwoColorPartition n) : Prop := p.parts.Nodup
theorem IsColorDistinct_def {n : ℕ} (p : TwoColorPartition n) :
    IsColorDistinct p ↔ p.parts.Nodup := Iff.rfl
@[simp, grind =] theorem isColorDistinct_iff {n : ℕ} {p : TwoColorPartition n} :
    IsColorDistinct p ↔ p.parts.Nodup := Iff.rfl
instance {n : ℕ} (p : TwoColorPartition n) : Decidable (IsColorDistinct p) :=
  inferInstanceAs (Decidable p.parts.Nodup)
/-- Total number `F(n)` of two-color partitions of `n` (even parts blue, odd parts red/blue). -/
@[expose] noncomputable def twoColorCount (n : ℕ) : ℕ := Fintype.card (TwoColorPartition n)
theorem twoColorCount_def (n : ℕ) : twoColorCount n = Fintype.card (TwoColorPartition n) := rfl
/-- Number `F_0(n)` of two-color partitions of `n` with an even number of red odd parts. -/
@[expose] noncomputable def evenRedCount (n : ℕ) : ℕ := #{p : TwoColorPartition n | IsEvenRed p}
theorem evenRedCount_def (n : ℕ) : evenRedCount n = #{p : TwoColorPartition n | IsEvenRed p} := rfl
/-- Number `F_1(n)` of two-color partitions of `n` with an odd number of red odd parts. -/
@[expose] noncomputable def oddRedCount (n : ℕ) : ℕ := #{p : TwoColorPartition n | IsOddRed p}
theorem oddRedCount_def (n : ℕ) : oddRedCount n = #{p : TwoColorPartition n | IsOddRed p} := rfl
/-- Number `H(n)` of two-color partitions of `n` with no repeated parts of the same color. -/
@[expose] noncomputable def colorDistinctCount (n : ℕ) : ℕ :=
  #{p : TwoColorPartition n | IsColorDistinct p}
theorem colorDistinctCount_def (n : ℕ) :
    colorDistinctCount n = #{p : TwoColorPartition n | IsColorDistinct p} := rfl
@[simp] theorem twoColorCount_zero : twoColorCount 0 = 1 :=
  (twoColorCount_def 0).trans Fintype.card_unique
@[simp] theorem evenRedCount_zero : evenRedCount 0 = 1 := by
  rw [evenRedCount_def, show (Finset.univ.filter (IsEvenRed (n := 0))) = {default} from by
    ext p; simp [Subsingleton.elim p default], Finset.card_singleton]
@[simp] theorem oddRedCount_zero : oddRedCount 0 = 0 := by
  rw [oddRedCount_def, show (Finset.univ.filter (IsOddRed (n := 0))) = ∅ from by
    ext p; simp [Subsingleton.elim p default], Finset.card_empty]
@[simp] theorem colorDistinctCount_zero : colorDistinctCount 0 = 1 := by
  rw [colorDistinctCount_def,
    show (Finset.univ.filter (IsColorDistinct (n := 0))) = {default} from by
      ext p; simp [Subsingleton.elim p default], Finset.card_singleton]
/-- Decomposition `F_0(n) + F_1(n) = F(n)` by parity of the number of red odd parts. -/
theorem evenRedCount_add_oddRedCount (n : ℕ) :
    evenRedCount n + oddRedCount n = twoColorCount n := by
  rw [evenRedCount_def, oddRedCount_def, twoColorCount_def, ← Finset.card_univ,
    show (Finset.univ.filter (IsOddRed (n := n))) = Finset.univ.filter (fun p ↦ ¬ IsEvenRed p)
      from by ext p; simp, Finset.card_filter_add_card_filter_not]

/-! ### Overpartition Bridges and Combinatorial Identities -/
/-- Exact bijection `F(n) = \overline{p}(n)` between two-color partitions with evens in one color
and overpartitions of `n`. -/
theorem twoColorCount_eq_overpartitionCount (n : ℕ) :
    twoColorCount n = Nat.Partition.overpartitionCount n := by
  rw [twoColorCount_def, Fintype.card_congr (twoColorPartitionEquivOddsProd n), Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe, Nat.Partition.card_odds_eq_card_distincts]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Nat.Partition.distincts k).card *
    Fintype.card (Nat.Partition (n - k))) (n + 1),
    ← Nat.Partition.overpartitionCount_eq_sum_distincts_mul_partition]
private lemma map_fst_filter_nodup {s : Multiset (ℕ × PartColor)} (hs : s.Nodup) (c : PartColor) :
    ((s.filter fun x ↦ x.2 = c).map Prod.fst).Nodup :=
  (hs.filter _).map_on fun _ hx _ hy hxy ↦
    Prod.ext hxy ((Multiset.mem_filter.mp hx).2.trans (Multiset.mem_filter.mp hy).2.symm)
private def colorDistinctEquiv (n : ℕ) :
    {p : TwoColorPartition n // IsColorDistinct p} ≃
      Σ k : Fin (n + 1), {r // r ∈ Nat.Partition.oddDistincts k.1} ×
          {b // b ∈ Nat.Partition.distincts (n - k.1)} where
  toFun p := ⟨(twoColorPartitionEquivOddsProd n p.1).1,
      ⟨(twoColorPartitionEquivOddsProd n p.1).2.1.1,
        Finset.mem_inter.mpr ⟨(twoColorPartitionEquivOddsProd n p.1).2.1.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_fst_filter_nodup p.2 PartColor.red⟩⟩⟩,
      ⟨(twoColorPartitionEquivOddsProd n p.1).2.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_fst_filter_nodup p.2 PartColor.blue⟩⟩⟩
  invFun y :=
    let hy1 : y.2.1.1 ∈ Nat.Partition.odds y.1.1 ∩ Nat.Partition.distincts y.1.1 := y.2.1.2
    let y' : Σ k : Fin (n + 1), {r // r ∈ Nat.Partition.odds k.1} × Nat.Partition (n - k.1) :=
      ⟨y.1, ⟨y.2.1.1, (Finset.mem_inter.mp hy1).1⟩, y.2.2.1⟩
    ⟨(twoColorPartitionEquivOddsProd n).symm y', by
      have hr_nd : y.2.1.1.parts.Nodup := (Finset.mem_filter.mp (Finset.mem_inter.mp hy1).2).2
      have hb_nd : y.2.2.1.parts.Nodup := (Finset.mem_filter.mp y.2.2.2).2
      rw [isColorDistinct_iff, twoColorPartitionEquivOddsProd_symm_apply_parts n y',
        Multiset.nodup_add]
      refine ⟨hr_nd.map (fun _ _ h ↦ (Prod.mk.inj h).1), hb_nd.map (fun _ _ h ↦ (Prod.mk.inj h).1),
        Multiset.disjoint_iff_ne.mpr fun a ha b hb h ↦ ?_⟩
      rw [Multiset.mem_map] at ha hb
      obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, rfl⟩ := hb
      exact PartColor.red_ne_blue (Prod.mk.inj h).2⟩
  left_inv p := Subtype.ext ((twoColorPartitionEquivOddsProd n).left_inv p.1)
  right_inv y := by
    obtain ⟨k, ⟨r, hr⟩, ⟨b, hb⟩⟩ := y
    have hr' : r ∈ Nat.Partition.odds k.1 ∩ Nat.Partition.distincts k.1 := hr
    let y' : Σ k : Fin (n + 1), {r // r ∈ Nat.Partition.odds k.1} × Nat.Partition (n - k.1) :=
      ⟨k, ⟨r, (Finset.mem_inter.mp hr').1⟩, b⟩
    have hinv := (twoColorPartitionEquivOddsProd n).apply_symm_apply y'
    have hk1 :
        (twoColorPartitionEquivOddsProd n ((twoColorPartitionEquivOddsProd n).symm y')).1 = k :=
      congrArg Sigma.fst hinv
    refine Sigma.ext hk1 ?_
    exact prod_heq_of_parts_eq (P := fun m r ↦ r ∈ Nat.Partition.oddDistincts m)
      (Q := fun m b ↦ b ∈ Nat.Partition.distincts m) (congrArg Fin.val hk1)
      (congrArg (fun z ↦ z.2.1.1.parts) hinv) (congrArg (fun z ↦ z.2.2.parts) hinv)
/-- Exact bijection `H(n) = \overline{p}_o(n)` between color-distinct two-color partitions and
odd overpartitions of `n`. -/
theorem colorDistinctCount_eq_oddOverpartitionCount (n : ℕ) :
    colorDistinctCount n = Nat.Partition.oddOverpartitionCount n := by
  rw [colorDistinctCount_def, ← Fintype.card_subtype, Fintype.card_congr (colorDistinctEquiv n),
    Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Nat.Partition.oddDistincts k).card *
    (Nat.Partition.distincts (n - k)).card) (n + 1),
    Nat.Partition.oddOverpartitionCount_eq_sum_oddDistincts_mul_odds]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.Partition.card_odds_eq_card_distincts]
private lemma evenRedCount_sub_oddRedCount_eq_sum (n : ℕ) :
    (evenRedCount n : ℤ) - (oddRedCount n : ℤ) =
      ∑ p : TwoColorPartition n, (-1 : ℤ) ^ redOddCount p := by
  rw [evenRedCount_def, oddRedCount_def, Finset.card_filter, Finset.card_filter,
    Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases Nat.even_or_odd (redOddCount p) with hev | hodd
  · have h1 : IsEvenRed p := hev
    have h2 : ¬ IsOddRed p := (not_isOddRed_iff p).mpr hev
    simp only [h1, ↓reduceIte, Nat.cast_one, h2, Nat.cast_zero, sub_zero, hev.neg_one_pow]
  · have h1 : ¬ IsEvenRed p := (not_isEvenRed_iff p).mpr hodd
    have h2 : IsOddRed p := hodd
    simp only [h1, ↓reduceIte, Nat.cast_zero, h2, Nat.cast_one, zero_sub, hodd.neg_one_pow]
private lemma sum_neg_one_pow_redOddCount_eq_antidiagonal (n : ℕ) :
    (∑ p : TwoColorPartition n, (-1 : ℤ) ^ redOddCount p) = ∑ x ∈ Finset.antidiagonal n,
        (∑ r ∈ Nat.Partition.odds x.1, (-1 : ℤ) ^ r.parts.card) *
          (Fintype.card (Nat.Partition x.2) : ℤ) := by
  rw [← Equiv.sum_comp (twoColorPartitionEquivOddsProd n).symm]
  simp_rw [redOddCount_twoColorPartitionEquivOddsProd_symm]; rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∑ r : {r // r ∈ Nat.Partition.odds k},
    ∑ _ : Nat.Partition (n - k), (-1 : ℤ) ^ r.1.parts.card) (n + 1),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (∑ r ∈ Nat.Partition.odds a, (-1 : ℤ) ^ r.parts.card) *
        (Fintype.card (Nat.Partition b) : ℤ))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm], ← Finset.sum_mul,
    Finset.sum_coe_sort (Nat.Partition.odds k) (fun r ↦ (-1 : ℤ) ^ r.parts.card)]
private noncomputable def signedOddsSeries : ℤ⟦X⟧ :=
  Nat.Partition.genFun fun i c ↦ if ¬ Even i then (-1 : ℤ) ^ c else 0
private lemma coeff_signedOddsSeries (n : ℕ) :
    PowerSeries.coeff n signedOddsSeries = ∑ r ∈ Nat.Partition.odds n, (-1 : ℤ) ^ r.parts.card := by
  rw [signedOddsSeries, Nat.Partition.coeff_genFun, Nat.Partition.odds,
    Nat.Partition.restricted, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hp
  · rw [Finsupp.prod]; simp_rw [Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
    have hcongr : (∏ i ∈ p.parts.toFinset, if ¬ Even i then (-1 : ℤ) ^ p.parts.count i else 0) =
        ∏ i ∈ p.parts.toFinset, (-1 : ℤ) ^ p.parts.count i :=
      Finset.prod_congr rfl fun i hi ↦ by simp [hp i (Multiset.mem_toFinset.mp hi)]
    rw [hcongr, Finset.prod_pow_eq_pow_sum, Multiset.toFinset_sum_count_eq]
  · push Not at hp; obtain ⟨i, hi, hev⟩ := hp
    exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hi) (by simp [hev])
private lemma eq_ringInverse_of_mul_eq_one_Z {a b : ℤ⟦X⟧} (h : a * b = 1) :
    Ring.inverse b = a :=
  have hb : IsUnit b := .of_mul_eq_one_right a h
  calc Ring.inverse b = (a * b) * Ring.inverse b := by rw [h, one_mul]
    _ = a := by rw [mul_assoc, Ring.mul_inverse_cancel b hb, mul_one]
private lemma signedOddsSeries_mul_oddDistinctsSeries {tZ : TopologicalSpace ℤ}
    [DiscreteTopology ℤ] : signedOddsSeries * Nat.Partition.oddDistinctsSeries ℤ = 1 := by
  have hgen := Nat.Partition.hasProd_genFun (R := ℤ)
    (fun i c ↦ if ¬ Even i then (-1 : ℤ) ^ c else 0)
  change HasProd _ signedOddsSeries at hgen
  have hterm : ∀ i : ℕ, (if ¬ Even (i + 1) then Ring.inverse (1 + (X : ℤ⟦X⟧) ^ (i + 1)) else 1) =
      ((1 : ℤ⟦X⟧) + ∑' j : ℕ, (if ¬ Even (i + 1) then (-1 : ℤ) ^ (j + 1) else 0) •
        (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) := fun i ↦ by
    symm; by_cases hev : Even (i + 1)
    · simp [hev]
    · have hif : (if ¬ Even (i + 1) then Ring.inverse (1 + (X : ℤ⟦X⟧) ^ (i + 1)) else 1) =
          Ring.inverse (1 + (X : ℤ⟦X⟧) ^ (i + 1)) := by split_ifs; rfl
      have hsumm : Summable fun j : ℕ ↦ (-(X : ℤ⟦X⟧) ^ (i + 1)) ^ j :=
        PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero (by simp)
      have hcc : PowerSeries.constantCoeff (-(X : ℤ⟦X⟧) ^ (i + 1)) = 0 := by
        rw [map_neg, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero i), neg_zero]
      have hinv : Ring.inverse (1 + (X : ℤ⟦X⟧) ^ (i + 1)) =
          ∑' j : ℕ, (-(X : ℤ⟦X⟧) ^ (i + 1)) ^ j := eq_ringInverse_of_mul_eq_one_Z <| by
        simpa [sub_neg_eq_add] using
          PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hcc
      have htsum : (∑' j : ℕ, (-(X : ℤ⟦X⟧) ^ (i + 1)) ^ (j + 1)) =
          ∑' j : ℕ, (if ¬ Even (i + 1) then (-1 : ℤ) ^ (j + 1) else 0) •
            (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)) := tsum_congr fun j ↦ by
        have hifj : (if ¬ Even (i + 1) then (-1 : ℤ) ^ (j + 1) else 0) = (-1 : ℤ) ^ (j + 1) := by
          split_ifs; rfl
        have hcast : (((-1 : ℤ) ^ (j + 1) : ℤ) : ℤ⟦X⟧) = (-1 : ℤ⟦X⟧) ^ (j + 1) := by
          push_cast; rfl
        rw [hifj, zsmul_eq_mul, hcast, neg_pow, ← pow_mul]
      rw [hif, hinv, hsumm.tsum_eq_zero_add, pow_zero, htsum]
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b h ↦ by dsimp at h; omega
  have hodd_prod : HasProd (fun n : ℕ ↦ Ring.inverse (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1)))
      signedOddsSeries := by
    refine ((hinj.hasProd_iff fun i hi ↦ ?_).mpr (hgen.congr_fun hterm)).congr_fun fun _ ↦ by simp
    have hev : Even (i + 1) := by
      by_contra hnot; obtain ⟨k, _⟩ := Nat.not_even_iff_odd.mp hnot; exact hi ⟨k, by dsimp; omega⟩
    simp [hev]
  exact (hodd_prod.mul (Nat.Partition.hasProd_oddDistinctsSeries ℤ)).unique
    (hasProd_one.congr_fun fun n ↦
      Ring.inverse_mul_cancel _ (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)))
private lemma signedOddsSeries_mul_partitionSeries :
    signedOddsSeries * Nat.Partition.partitionSeries ℤ =
      expand 2 (NeZero.ne 2) (Nat.Partition.overpartitionSeries ℤ) := by
  let _topZ : TopologicalSpace ℤ := ⊥; have _discZ : DiscreteTopology ℤ := ⟨rfl⟩
  let OD := Nat.Partition.oddDistinctsSeries ℤ; let OS := Nat.Partition.oddsSeries ℤ
  let PS := Nat.Partition.partitionSeries ℤ; let P := pentagonalSeries ℤ
  have h1 : signedOddsSeries * OD = 1 := signedOddsSeries_mul_oddDistinctsSeries
  have h2 : OS * rescale (-1) OD = 1 :=
    (Nat.Partition.hasProd_one_sub_X_pow_odd ℤ).tprod_eq ▸
      Nat.Partition.oddsSeries_mul_tprod_one_sub_odd ℤ
  have h3 : OD * rescale (-1) OD = expand 2 (NeZero.ne 2) (rescale (-1) OD) := by
    have h2_eq : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) = rescale (-1) OD :=
      (Nat.Partition.hasProd_one_sub_X_pow_odd ℤ).tprod_eq
    have hprod := PowerSeries.tprod_one_add_odd_mul_tprod_one_sub_odd (R := ℤ)
    rw [(Nat.Partition.hasProd_oddDistinctsSeries ℤ).tprod_eq, h2_eq] at hprod
    refine hprod.trans ?_
    rw [← h2_eq, PowerSeries.expand_tprod (Nat.Partition.hasProd_one_sub_X_pow_odd ℤ).multipliable]
    congr 1; funext n; simp [← pow_mul, show 2 * (2 * n + 1) = 4 * n + 2 by omega]
  have h4 : expand 2 (NeZero.ne 2) OS * expand 2 (NeZero.ne 2) (rescale (-1) OD) = 1 := by
    rw [← map_mul, h2, map_one]
  have hu_OD : IsUnit OD := PowerSeries.isUnit_iff_constantCoeff.mpr <| by
    dsimp only [OD]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Nat.Partition.coeff_oddDistinctsSeries]
    have h0 : Nat.Partition.oddDistincts 0 = {default} := by
      ext p; simp [Nat.Partition.oddDistincts, Nat.Partition.odds, Nat.Partition.restricted,
        Nat.Partition.distincts, Subsingleton.elim p default]
    rw [h0, Finset.card_singleton, Nat.cast_one]; exact isUnit_one
  have hodds : signedOddsSeries * OS = expand 2 (NeZero.ne 2) OS := by
    refine (hu_OD.mul ((rescale (-1 : ℤ)).isUnit_map hu_OD)).mul_right_cancel ?_
    calc (signedOddsSeries * OS) * (OD * rescale (-1) OD)
        = (signedOddsSeries * OD) * (OS * rescale (-1) OD) := by ring
      _ = expand 2 (NeZero.ne 2) OS * (OD * rescale (-1) OD) := by rw [h1, h2, mul_one, h3, h4]
  have hpart : PS = OS * expand 2 (NeZero.ne 2) PS := by
    refine (PowerSeries.isUnit_pentagonalSeries ℤ).mul_right_cancel ?_
    have hexpP : expand 2 (NeZero.ne 2) PS * expand 2 (NeZero.ne 2) P = 1 := by
      rw [← map_mul, Nat.Partition.partitionSeries_mul_pentagonalSeries ℤ, map_one]
    calc PS * P = (OS * (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)))) *
          (expand 2 (NeZero.ne 2) PS * expand 2 (NeZero.ne 2) P) := by
          rw [Nat.Partition.partitionSeries_mul_pentagonalSeries ℤ,
            Nat.Partition.oddsSeries_mul_tprod_one_sub_odd ℤ, hexpP, mul_one]
      _ = (OS * expand 2 (NeZero.ne 2) PS) * P := by
          dsimp only [P]
          nth_rw 2 [← PowerSeries.tprod_one_sub_odd_mul_expand_two (R := ℤ)]
          ring
  calc signedOddsSeries * PS
      = (signedOddsSeries * OS) * expand 2 (NeZero.ne 2) PS := by nth_rw 1 [hpart]; ring
    _ = expand 2 (NeZero.ne 2) (Nat.Partition.overpartitionSeries ℤ) := by
          rw [hodds, ← map_mul]; dsimp only [OS, PS]
          rw [Nat.Partition.oddsSeries_eq_distinctsSeries ℤ,
            ← Nat.Partition.overpartitionSeries_eq_distinctsSeries_mul_partitionSeries]
private lemma evenRedCount_sub_oddRedCount_int (n : ℕ) :
    (evenRedCount n : ℤ) - (oddRedCount n : ℤ) =
      if Even n then (Nat.Partition.overpartitionCount (n / 2) : ℤ) else 0 := by
  have hcoeff : PowerSeries.coeff n (signedOddsSeries * Nat.Partition.partitionSeries ℤ) =
      (evenRedCount n : ℤ) - (oddRedCount n : ℤ) := by
    rw [PowerSeries.coeff_mul, evenRedCount_sub_oddRedCount_eq_sum,
      sum_neg_one_pow_redOddCount_eq_antidiagonal]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [coeff_signedOddsSeries, Nat.Partition.coeff_partitionSeries]
  rw [← hcoeff, signedOddsSeries_mul_partitionSeries]
  by_cases hn : Even n
  · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn
    simp [PowerSeries.coeff_expand_mul, Nat.Partition.coeff_overpartitionSeries,
      show 2 * m / 2 = m by omega]
  · simp [hn, PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (mt even_iff_two_dvd.mpr hn)]
private lemma evenRedCount_add_oddRedCount_int (n : ℕ) :
    (evenRedCount n : ℤ) + (oddRedCount n : ℤ) = (Nat.Partition.overpartitionCount n : ℤ) := by
  exact_mod_cast (evenRedCount_add_oddRedCount n).trans (twoColorCount_eq_overpartitionCount n)
/-- Overpartition formula `2 * F_0(n) = \overline{p}(n) + \overline{p}(n / 2)`. -/
theorem two_mul_evenRedCount_eq (n : ℕ) :
    2 * evenRedCount n = Nat.Partition.overpartitionCount n +
        if Even n then Nat.Partition.overpartitionCount (n / 2) else 0 := by
  have hadd := evenRedCount_add_oddRedCount_int n; have hsub := evenRedCount_sub_oddRedCount_int n
  by_cases hn : Even n <;> simp only [hn, ↓reduceIte] at hsub ⊢ <;> omega
/-- Overpartition formula `2 * F_1(n) = \overline{p}(n) - \overline{p}(n / 2)`. -/
theorem two_mul_oddRedCount_eq (n : ℕ) :
    2 * oddRedCount n = Nat.Partition.overpartitionCount n -
        if Even n then Nat.Partition.overpartitionCount (n / 2) else 0 := by
  have hadd := evenRedCount_add_oddRedCount_int n; have hsub := evenRedCount_sub_oddRedCount_int n
  by_cases hn : Even n <;> simp only [hn, ↓reduceIte] at hsub ⊢ <;> omega
/-- Odd-argument parity symmetry `F_0(2n + 1) = F_1(2n + 1)` for all `n : ℕ`. -/
theorem evenRedCount_two_mul_add_one (n : ℕ) :
    evenRedCount (2 * n + 1) = oddRedCount (2 * n + 1) := by
  have h0 := two_mul_evenRedCount_eq (2 * n + 1); have h1 := two_mul_oddRedCount_eq (2 * n + 1)
  have hnot : ¬ Even (2 * n + 1) := by simp
  simp only [hnot, ↓reduceIte, add_zero, tsub_zero] at h0 h1; omega
private lemma overpartitionCount_three_and_six :
    Nat.Partition.overpartitionCount 3 = 8 ∧ Nat.Partition.overpartitionCount 6 = 40 := by
  let g : ℕ → ℤ := fun k ↦ if k = 0 then 1 else if k = 1 ∨ k = 2 then -1 else if k = 5 then 1 else 0
  let g2 : ℕ → ℤ := fun k ↦
    if k = 0 ∨ k = 4 then 1 else if k = 1 ∨ k = 6 then -2 else if k = 2 then -1
    else if k = 3 ∨ k = 5 then 2 else 0
  have hnot : ∀ n < 7, n ∉ ({0, 1, 2, 5} : Finset ℕ) → n ∉ Set.range pentagonal :=
    fun n hk hmem ⟨m, hm⟩ ↦ by
      have := two_mul_natCast_pentagonal m
      have : -2 < m := by by_contra! h; nlinarith
      have : m < 3 := by by_contra! h; nlinarith
      rcases (by omega : m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl | rfl <;>
        simp_all [show pentagonal (-1) = 2 from by have := two_mul_natCast_pentagonal (-1); omega,
          show pentagonal 0 = 0 from by have := two_mul_natCast_pentagonal 0; omega,
          show pentagonal 1 = 1 from by have := two_mul_natCast_pentagonal 1; omega,
          show pentagonal 2 = 5 from by have := two_mul_natCast_pentagonal 2; omega]
  have hp : ∀ (m : ℤ) (n : ℕ), m * (3 * m - 1) = 2 * (n : ℤ) → pentagonal m = n :=
    fun m n h ↦ by have := two_mul_natCast_pentagonal m; omega
  have cE : ∀ k < 7, PowerSeries.coeff k (pentagonalSeries ℤ) = g k := fun k hk ↦ by
    rcases k with _ | _ | _ | _ | _ | _ | _ | k
    · rw [← hp 0 0 (by decide), PowerSeries.coeff_pentagonalSeries_pentagonal, hp 0 0 (by decide)]
      simp [g]
    · rw [show (0 : ℕ) + 1 = 1 from rfl, ← hp 1 1 (by decide),
        PowerSeries.coeff_pentagonalSeries_pentagonal, hp 1 1 (by decide)]; simp [g]
    · rw [show (0 : ℕ) + 1 + 1 = 2 from rfl, ← hp (-1) 2 (by decide),
        PowerSeries.coeff_pentagonalSeries_pentagonal, hp (-1) 2 (by decide)]; simp [g]
    · exact (PowerSeries.coeff_pentagonalSeries_eq_zero ℤ
        (hnot 3 hk (by decide))).trans (by decide)
    · exact (PowerSeries.coeff_pentagonalSeries_eq_zero ℤ
        (hnot 4 hk (by decide))).trans (by decide)
    · rw [show (0 : ℕ) + 1 + 1 + 1 + 1 + 1 = 5 from rfl, ← hp 2 5 (by decide),
        PowerSeries.coeff_pentagonalSeries_pentagonal, hp 2 5 (by decide)]; simp [g]
    · exact (PowerSeries.coeff_pentagonalSeries_eq_zero ℤ
        (hnot 6 hk (by decide))).trans (by decide)
    · omega
  have cE2 : ∀ k < 7, PowerSeries.coeff k (pentagonalSeries ℤ ^ 2) = g2 k := fun k hk ↦ by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (pentagonalSeries ℤ) *
        PowerSeries.coeff j (pentagonalSeries ℤ))]
    simp_rw [Nat.succ_eq_add_one]
    have h1 : (∑ i ∈ Finset.range (k + 1), PowerSeries.coeff i (pentagonalSeries ℤ) *
        PowerSeries.coeff (k - i) (pentagonalSeries ℤ)) =
        ∑ i ∈ Finset.range (k + 1), g i * g (k - i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_range] at hi; rw [cE i (by omega), cE (k - i) (by omega)]
    have h2 : (∑ i ∈ Finset.range (k + 1), g i * g (k - i)) = g2 k := by
      rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> first | omega | decide
    exact h1.trans h2
  have hrec : ∀ k < 7, ∑ a ∈ Finset.range (k + 1),
      (Nat.Partition.overpartitionCount a : ℤ) * g2 (k - a) = if Even k then g (k / 2) else 0 := by
    intro k hk
    have hm := congrArg (PowerSeries.coeff k)
      (Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq ℤ)
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (Nat.Partition.overpartitionSeries ℤ) *
        PowerSeries.coeff j (pentagonalSeries ℤ ^ 2))] at hm
    simp_rw [Nat.succ_eq_add_one] at hm
    have h1 : (∑ a ∈ Finset.range (k + 1),
        PowerSeries.coeff a (Nat.Partition.overpartitionSeries ℤ) *
          PowerSeries.coeff (k - a) (pentagonalSeries ℤ ^ 2)) =
        ∑ a ∈ Finset.range (k + 1), (Nat.Partition.overpartitionCount a : ℤ) * g2 (k - a) :=
      Finset.sum_congr rfl fun a ha ↦ by
        rw [Finset.mem_range] at ha
        rw [Nat.Partition.coeff_overpartitionSeries, cE2 (k - a) (by omega)]
    rw [h1] at hm; rw [hm]; by_cases hev : Even k
    · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hev
      simp only [hev, ↓reduceIte, PowerSeries.coeff_expand_mul, show 2 * m / 2 = m by omega]
      exact cE m (by omega)
    · simp [hev,
        PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (mt even_iff_two_dvd.mpr hev)]
  have h2 := hrec 2 (by decide); have h3 := hrec 3 (by decide)
  have h4 := hrec 4 (by decide); have h5 := hrec 5 (by decide); have h6 := hrec 6 (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h2 h3 h4 h5 h6
  norm_num [g, g2, Nat.even_iff] at h2 h3 h4 h5 h6
  have c2 : Nat.Partition.overpartitionCount 2 = 4 := by omega
  have c3 : Nat.Partition.overpartitionCount 3 = 8 := by rw [c2] at h3; omega
  have c4 : Nat.Partition.overpartitionCount 4 = 14 := by rw [c2, c3] at h4; omega
  have c5 : Nat.Partition.overpartitionCount 5 = 24 := by rw [c2, c3, c4] at h5; omega
  rw [c2, c3, c4, c5] at h6; exact ⟨c3, by omega⟩
/-- Concrete witness at `n = 6`: `F_0(6) = 24`, `F_1(6) = 16`, and `F(6) = 40`. -/
theorem twoColorCount_six_witness :
    evenRedCount 6 = 24 ∧ oddRedCount 6 = 16 ∧ twoColorCount 6 = 40 := by
  obtain ⟨c3, c6⟩ := overpartitionCount_three_and_six
  have hev := two_mul_evenRedCount_eq 6
  have hodd := two_mul_oddRedCount_eq 6
  simp only [show Even 6 by decide, ↓reduceIte, show 6 / 2 = 3 by decide, c3, c6] at hev hodd
  exact ⟨by omega, by omega, (twoColorCount_eq_overpartitionCount 6).trans c6⟩
/-- Non-vacuity benchmark at `n = 6` for `IsEvenRed`, `IsOddRed`, and `¬ IsColorDistinct`. -/
theorem exists_isEvenRed_isOddRed_and_not_isColorDistinct_six :
    (∃ p : TwoColorPartition 6, IsEvenRed p ∧ IsColorDistinct p) ∧
      (∃ p : TwoColorPartition 6, IsOddRed p ∧ IsColorDistinct p) ∧
      (∃ p : TwoColorPartition 6, ¬ IsColorDistinct p) := by
  refine ⟨⟨TwoColorPartition.ofList 6 [(6, PartColor.blue)] (by decide) (by decide) rfl, ?_, ?_⟩,
    ⟨TwoColorPartition.ofList 6 [(5, PartColor.blue), (1, PartColor.red)]
      (by decide) (by decide) rfl, ?_, ?_⟩,
    ⟨TwoColorPartition.ofList 6 [(3, PartColor.blue), (3, PartColor.blue)]
      (by decide) (by decide) rfl, ?_⟩⟩ <;>
    simp [TwoColorPartition.ofList, isEvenRed_iff, isOddRed_iff, isColorDistinct_iff,
      redOddCount_eq_filter_red, Multiset.filter_singleton]

/-! ### Formal Power Series Identities in `R⟦X⟧` -/
/-- Ordinary generating series `∑_{n ≥ 0} F(n) X^n ∈ R⟦X⟧`. -/
@[expose] noncomputable def twoColorSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (twoColorCount n : R)
theorem twoColorSeries_def (R : Type*) [Semiring R] :
    twoColorSeries R = PowerSeries.mk fun n ↦ (twoColorCount n : R) := rfl
@[simp, grind =] theorem coeff_twoColorSeries (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (twoColorSeries R) = (twoColorCount n : R) := PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_twoColorSeries (R : Type*) [Semiring R] :
    PowerSeries.constantCoeff (twoColorSeries R) = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]
@[simp] theorem map_twoColorSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (twoColorSeries R) = twoColorSeries S := PowerSeries.ext fun _ ↦ by simp
/-- Ordinary generating series `∑_{n ≥ 0} F_0(n) X^n ∈ R⟦X⟧`. -/
@[expose] noncomputable def evenRedSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (evenRedCount n : R)
theorem evenRedSeries_def (R : Type*) [Semiring R] :
    evenRedSeries R = PowerSeries.mk fun n ↦ (evenRedCount n : R) := rfl
@[simp, grind =] theorem coeff_evenRedSeries (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (evenRedSeries R) = (evenRedCount n : R) := PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_evenRedSeries (R : Type*) [Semiring R] :
    PowerSeries.constantCoeff (evenRedSeries R) = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]
@[simp] theorem map_evenRedSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (evenRedSeries R) = evenRedSeries S := PowerSeries.ext fun _ ↦ by simp
/-- Ordinary generating series `∑_{n ≥ 0} F_1(n) X^n ∈ R⟦X⟧`. -/
@[expose] noncomputable def oddRedSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (oddRedCount n : R)
theorem oddRedSeries_def (R : Type*) [Semiring R] :
    oddRedSeries R = PowerSeries.mk fun n ↦ (oddRedCount n : R) := rfl
@[simp, grind =] theorem coeff_oddRedSeries (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (oddRedSeries R) = (oddRedCount n : R) := PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_oddRedSeries (R : Type*) [Semiring R] :
    PowerSeries.constantCoeff (oddRedSeries R) = 0 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]
@[simp] theorem map_oddRedSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (oddRedSeries R) = oddRedSeries S := PowerSeries.ext fun _ ↦ by simp
/-- Ordinary generating series `∑_{n ≥ 0} H(n) X^n ∈ R⟦X⟧`. -/
@[expose] noncomputable def colorDistinctSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (colorDistinctCount n : R)
theorem colorDistinctSeries_def (R : Type*) [Semiring R] :
    colorDistinctSeries R = PowerSeries.mk fun n ↦ (colorDistinctCount n : R) := rfl
@[simp, grind =] theorem coeff_colorDistinctSeries (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (colorDistinctSeries R) = (colorDistinctCount n : R) :=
  PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_colorDistinctSeries (R : Type*) [Semiring R] :
    PowerSeries.constantCoeff (colorDistinctSeries R) = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]
@[simp] theorem map_colorDistinctSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (colorDistinctSeries R) = colorDistinctSeries S :=
  PowerSeries.ext fun _ ↦ by simp
/-- Generating-series decomposition `evenRedSeries R + oddRedSeries R = twoColorSeries R`. -/
theorem evenRedSeries_add_oddRedSeries (R : Type*) [Semiring R] :
    evenRedSeries R + oddRedSeries R = twoColorSeries R := by
  ext n; simp [← Nat.cast_add, evenRedCount_add_oddRedCount]
/-- Equality `twoColorSeries R = Nat.Partition.overpartitionSeries R` in `R⟦X⟧`. -/
theorem twoColorSeries_eq_overpartitionSeries (R : Type*) [Semiring R] :
    twoColorSeries R = Nat.Partition.overpartitionSeries R := by
  ext n; simp [twoColorCount_eq_overpartitionCount]
/-- Equality `colorDistinctSeries R = Nat.Partition.oddOverpartitionSeries R`. -/
theorem colorDistinctSeries_eq_oddOverpartitionSeries (R : Type*) [Semiring R] :
    colorDistinctSeries R = Nat.Partition.oddOverpartitionSeries R := by
  ext n; simp [colorDistinctCount_eq_oddOverpartitionCount]
private lemma map_expand_ringHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m : ℕ) (hm : m ≠ 0) (f : R⟦X⟧) :
    PowerSeries.map φ (expand m hm f) = expand m hm (PowerSeries.map φ f) := by
  ext n; rw [PowerSeries.coeff_map]
  by_cases h : m ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_map]
  · rw [PowerSeries.coeff_expand_of_not_dvd m hm f h,
      PowerSeries.coeff_expand_of_not_dvd m hm (PowerSeries.map φ f) h, map_zero]
/-- Generating-series relation expressing `2 • evenRedSeries R` via `overpartitionSeries`. -/
theorem two_smul_evenRedSeries_eq_overpartitionSeries (R : Type*) [CommRing R] :
    2 • evenRedSeries R = Nat.Partition.overpartitionSeries R +
        expand 2 (NeZero.ne 2) (Nat.Partition.overpartitionSeries R) := by
  ext n
  rw [map_add, map_nsmul, coeff_evenRedSeries, Nat.Partition.coeff_overpartitionSeries,
    nsmul_eq_mul, ← Nat.cast_mul, two_mul_evenRedCount_eq]
  by_cases hn : Even n
  · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn
    simp [PowerSeries.coeff_expand_mul, Nat.Partition.coeff_overpartitionSeries,
      show 2 * m / 2 = m by omega]
  · simp [hn, PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (mt even_iff_two_dvd.mpr hn)]
/-- Generating-series relation expressing `2 • oddRedSeries R` via `overpartitionSeries`. -/
theorem two_smul_oddRedSeries_eq_overpartitionSeries (R : Type*) [CommRing R] :
    2 • oddRedSeries R = Nat.Partition.overpartitionSeries R -
        expand 2 (NeZero.ne 2) (Nat.Partition.overpartitionSeries R) := by
  have hZ : (2 : ℕ) • oddRedSeries ℤ = Nat.Partition.overpartitionSeries ℤ -
        expand 2 (NeZero.ne 2) (Nat.Partition.overpartitionSeries ℤ) := by
    ext n
    rw [map_sub, map_nsmul, coeff_oddRedSeries, Nat.Partition.coeff_overpartitionSeries,
      nsmul_eq_mul, ← Nat.cast_mul]
    have hadd := evenRedCount_add_oddRedCount_int n
    have hsub := evenRedCount_sub_oddRedCount_int n
    split_ifs at hsub with hev
    · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hev
      rw [show 2 * m / 2 = m by omega] at hsub
      rw [PowerSeries.coeff_expand_mul, Nat.Partition.coeff_overpartitionSeries]; omega
    · rw [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (mt even_iff_two_dvd.mpr hev),
        sub_zero]
      omega
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  simp only [map_nsmul, map_sub, map_oddRedSeries, Nat.Partition.map_overpartitionSeries,
    map_expand_ringHom] at hmap
  exact hmap
private lemma two_smul_redSeries_mul_pentagonalSeries (R : Type*) [CommRing R]
    (S : R⟦X⟧) (s : ℤ)
    (hS : (2 : ℕ) • S = Nat.Partition.overpartitionSeries R +
      s • expand 2 (NeZero.ne 2) (Nat.Partition.overpartitionSeries R)) :
    2 • S * pentagonalSeries R ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 +
        s • (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R)) := by
  have hexp4 : expand 2 (NeZero.ne 2) (Nat.Partition.overpartitionSeries R) *
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
    rw [← map_pow, ← map_mul, Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq R,
      ← PowerSeries.expand_mul 2 (NeZero.ne 2) 2 (NeZero.ne 2)]
  calc 2 • S * pentagonalSeries R ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2
      = (Nat.Partition.overpartitionSeries R * pentagonalSeries R ^ 2) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 +
          s • (pentagonalSeries R ^ 2 *
            (expand 2 (NeZero.ne 2) (Nat.Partition.overpartitionSeries R) *
              expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2)) := by
          rw [hS]; simp only [zsmul_eq_mul]; ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 +
          s • (pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R)) := by
          rw [Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq R, hexp4]
          simp only [zsmul_eq_mul]; ring
/-- Denominator-free Euler pentagonal relation for `evenRedSeries R`. -/
theorem two_smul_evenRedSeries_mul_pentagonalSeries (R : Type*) [CommRing R] :
    2 • evenRedSeries R * pentagonalSeries R ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 +
        pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
  simpa using two_smul_redSeries_mul_pentagonalSeries R (evenRedSeries R) 1
    (by simpa using two_smul_evenRedSeries_eq_overpartitionSeries R)
/-- Denominator-free Euler pentagonal relation for `oddRedSeries R`. -/
theorem two_smul_oddRedSeries_mul_pentagonalSeries (R : Type*) [CommRing R] :
    2 • oddRedSeries R * pentagonalSeries R ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 -
        pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
  simpa [sub_eq_add_neg] using two_smul_redSeries_mul_pentagonalSeries R (oddRedSeries R) (-1)
    (by simpa [sub_eq_add_neg] using two_smul_oddRedSeries_eq_overpartitionSeries R)
private noncomputable def quadSeries (R : Type*) [Semiring R] (l s : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ g ∈ Finset.Icc (-(n : ℤ)) n,
    if Int.toNat ((s : ℤ) * g ^ 2 + l * g * (g + 1)) = n then (1 : R) else 0
@[simp] private lemma map_quadSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (l s : ℕ) : PowerSeries.map φ (quadSeries R l s) = quadSeries S l s := by
  ext n; simp [quadSeries]
private lemma natAbs_le_quadExp {l s : ℕ} (hl : 0 < l) (hs : 0 < s) (g : ℤ) :
    g.natAbs ≤ Int.toNat ((s : ℤ) * g ^ 2 + l * g * (g + 1)) := by
  have hg1 : 0 ≤ g * (g + 1) := by rcases le_or_gt 0 g with h | h <;> nlinarith
  have hs1 : (1 : ℤ) ≤ s := by exact_mod_cast hs
  have hl0 : (0 : ℤ) ≤ l := by exact_mod_cast hl.le
  have hsq : (g.natAbs : ℤ) ≤ g ^ 2 := by
    rw [← Int.natAbs_sq]; exact_mod_cast Nat.le_self_pow two_ne_zero g.natAbs
  have hle : (g.natAbs : ℤ) ≤ (s : ℤ) * g ^ 2 + l * g * (g + 1) := by nlinarith
  omega
private lemma natAbs_le_quad_even (g : ℤ) :
    g.natAbs ≤ Int.toNat ((6 : ℤ) * g ^ 2 + (2 : ℤ) * g * (g + 1)) := by
  simpa only [Nat.cast_ofNat] using natAbs_le_quadExp (l := 2) (s := 6) (by decide) (by decide) g
private lemma natAbs_le_quad_odd (g : ℤ) :
    g.natAbs ≤ Int.toNat ((2 : ℤ) * g ^ 2 + (6 : ℤ) * g * (g + 1)) := by
  simpa only [Nat.cast_ofNat] using natAbs_le_quadExp (l := 6) (s := 2) (by decide) (by decide) g
private lemma quadSeries_eq_tsum {R : Type*} [Semiring R] [TopologicalSpace R] [T2Space R]
    {l s : ℕ} (hl : 0 < l) (hs : 0 < s) :
    quadSeries R l s = ∑' g : ℤ, (X : R⟦X⟧) ^ Int.toNat ((s : ℤ) * g ^ 2 + l * g * (g + 1)) := by
  symm; refine HasSum.tsum_eq ?_; rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  rw [show PowerSeries.coeff n (quadSeries R l s) = ∑ g ∈ Finset.Icc (-(n : ℤ)) n,
      PowerSeries.coeff n ((X : R⟦X⟧) ^ Int.toNat ((s : ℤ) * g ^ 2 + l * g * (g + 1))) from by
    rw [quadSeries, PowerSeries.coeff_mk]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [PowerSeries.coeff_X_pow]
    by_cases h : Int.toNat ((s : ℤ) * g ^ 2 + l * g * (g + 1)) = n <;> simp [h, Ne.symm]]
  refine hasSum_sum_of_ne_finset_zero fun g hg ↦ ?_; rw [PowerSeries.coeff_X_pow]
  split_ifs with h
  · exact absurd (Finset.mem_Icc.mpr (by have := natAbs_le_quadExp hl hs g; omega)) hg
  · rfl
private lemma tri_strictMono : StrictMono (fun k : ℕ ↦ k * (k + 1) / 2) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
    have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 1))); nlinarith
private def quadToNat : ℤ ⊕ ℤ → ℕ
  | Sum.inl (Int.ofNat m) => 4 * m
  | Sum.inl (Int.negSucc m) => 4 * m + 3
  | Sum.inr (Int.ofNat m) => 4 * m + 1
  | Sum.inr (Int.negSucc m) => 4 * m + 2
private lemma quadToNat_injective : Function.Injective quadToNat := by
  rintro (⟨m₁ | m₁⟩ | ⟨m₁ | m₁⟩) (⟨m₂ | m₂⟩ | ⟨m₂ | m₂⟩) h <;> simp [quadToNat] at h ⊢ <;> omega
private lemma quadToNat_surjective : Function.Surjective quadToNat := fun k ↦ by
  obtain ⟨q, r, _, rfl⟩ : ∃ q r, r < 4 ∧ k = 4 * q + r :=
    ⟨k / 4, k % 4, Nat.mod_lt _ (by decide), (Nat.div_add_mod k 4).symm⟩
  rcases r with _ | _ | _ | _ | r
  exacts [⟨Sum.inl q, by simp [quadToNat]⟩, ⟨Sum.inr q, by simp [quadToNat]⟩,
    ⟨Sum.inr (Int.negSucc q), by simp [quadToNat]⟩, ⟨Sum.inl (Int.negSucc q), by simp [quadToNat]⟩,
    by omega]
private lemma negOnePow_two_mul (k : ℤ) : ((2 * k).negOnePow : ℤ) = 1 := by
  rw [Int.negOnePow_def]; rcases k with n | n
  · rw [Int.ofNat_eq_natCast, show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, pow_mul]; simp
  · rw [show 2 * Int.negSucc n = Int.negSucc (2 * n + 1) by omega]
    simp [zpow_negSucc, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, pow_mul]
private lemma negOnePow_two_mul_add_one (k : ℤ) : ((2 * k + 1).negOnePow : ℤ) = -1 := by
  rw [Int.negOnePow_def]; rcases k with n | n
  · rw [Int.ofNat_eq_natCast, show 2 * (n : ℤ) + 1 = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, pow_add, pow_mul]; simp
  · rw [show 2 * Int.negSucc n + 1 = Int.negSucc (2 * n) by omega]
    simp [zpow_negSucc, pow_add, pow_mul]
private lemma quad_tri_even_toNat {k t : ℕ} {e : ℤ} (hk : k * (k + 1) = 2 * (2 * t))
    (he : e = ((2 * t : ℕ) : ℤ)) :
    k * (k + 1) / 2 = Int.toNat e ∧ ((Int.ceilHalf (k : ℤ)).negOnePow : ℤ) = 1 :=
  have h1 : k * (k + 1) / 2 = 2 * t := by rw [hk, Nat.mul_div_cancel_left _ two_pos]
  ⟨by rw [h1, he, Int.toNat_natCast], by
    rw [Int.negOnePow_ceilHalf_eq_negOnePow_tri, h1, Nat.cast_mul, Nat.cast_ofNat,
      negOnePow_two_mul]⟩
private lemma quad_tri_odd_toNat {k t : ℕ} {e : ℤ} (hk : k * (k + 1) = 2 * (2 * t + 1))
    (he : e = ((2 * t : ℕ) : ℤ)) :
    k * (k + 1) / 2 = Int.toNat e + 1 ∧ ((Int.ceilHalf (k : ℤ)).negOnePow : ℤ) = -1 :=
  have h1 : k * (k + 1) / 2 = 2 * t + 1 := by rw [hk, Nat.mul_div_cancel_left _ two_pos]
  ⟨by rw [h1, he, Int.toNat_natCast], by
    rw [Int.negOnePow_ceilHalf_eq_negOnePow_tri, h1, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one, negOnePow_two_mul_add_one]⟩
private lemma quadToNat_inl_spec (g : ℤ) :
    quadToNat (Sum.inl g) * (quadToNat (Sum.inl g) + 1) / 2 =
      Int.toNat ((6 : ℤ) * g ^ 2 + (2 : ℤ) * g * (g + 1)) ∧
    ((Int.ceilHalf (quadToNat (Sum.inl g) : ℤ)).negOnePow : ℤ) = 1 := by
  rcases g with m | m
  · exact quad_tri_even_toNat (t := m * (4 * m + 1)) (by dsimp [quadToNat]; ring)
      (by rw [Int.ofNat_eq_natCast]; push_cast; ring)
  · exact quad_tri_even_toNat (t := (4 * m + 3) * (m + 1)) (by dsimp [quadToNat]; ring)
      (by rw [Int.negSucc_eq]; push_cast; ring)
private lemma quadToNat_inr_spec (g : ℤ) :
    quadToNat (Sum.inr g) * (quadToNat (Sum.inr g) + 1) / 2 =
      Int.toNat ((2 : ℤ) * g ^ 2 + (6 : ℤ) * g * (g + 1)) + 1 ∧
    ((Int.ceilHalf (quadToNat (Sum.inr g) : ℤ)).negOnePow : ℤ) = -1 := by
  rcases g with m | m
  · exact quad_tri_odd_toNat (t := m * (4 * m + 3)) (by dsimp [quadToNat]; ring)
      (by rw [Int.ofNat_eq_natCast]; push_cast; ring)
  · exact quad_tri_odd_toNat (t := 4 * m ^ 2 + 5 * m + 1) (by dsimp [quadToNat]; ring)
      (by rw [Int.negSucc_eq]; push_cast; ring)
private lemma quad_even_injective :
    Function.Injective (fun g : ℤ ↦ Int.toNat ((6 : ℤ) * g ^ 2 + (2 : ℤ) * g * (g + 1))) :=
  fun g₁ g₂ (h : Int.toNat ((6 : ℤ) * g₁ ^ 2 + (2 : ℤ) * g₁ * (g₁ + 1)) =
      Int.toNat ((6 : ℤ) * g₂ ^ 2 + (2 : ℤ) * g₂ * (g₂ + 1))) ↦
    Sum.inl.inj (quadToNat_injective (tri_strictMono.injective
      (by rw [(quadToNat_inl_spec g₁).1, (quadToNat_inl_spec g₂).1, h])))
private lemma quad_odd_injective :
    Function.Injective (fun g : ℤ ↦ Int.toNat ((2 : ℤ) * g ^ 2 + (6 : ℤ) * g * (g + 1))) :=
  fun g₁ g₂ (h : Int.toNat ((2 : ℤ) * g₁ ^ 2 + (6 : ℤ) * g₁ * (g₁ + 1)) =
      Int.toNat ((2 : ℤ) * g₂ ^ 2 + (6 : ℤ) * g₂ * (g₂ + 1))) ↦
    Sum.inr.inj (quadToNat_injective (tri_strictMono.injective
      (by rw [(quadToNat_inr_spec g₁).1, (quadToNat_inr_spec g₂).1, h])))
private lemma sqrt_tri_eq {m n : ℕ} (h : m * (m + 1) / 2 = n) :
    (Nat.sqrt (8 * n + 1) - 1) / 2 = m := by
  have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
  have hsq : 8 * n + 1 = (2 * m + 1) * (2 * m + 1) := by nlinarith
  rw [hsq, Nat.sqrt_eq]; omega
private lemma not_exists_of_tri_ne {f : ℤ → ℕ} (hf : ∀ g, ∃ k, f g = k * (k + 1) / 2)
    {n : ℕ} (htri : ((Nat.sqrt (8 * n + 1) - 1) / 2) *
      (((Nat.sqrt (8 * n + 1) - 1) / 2) + 1) / 2 ≠ n) : ¬ ∃ g : ℤ, f g = n := by
  rintro ⟨g, hg⟩; obtain ⟨k, hk⟩ := hf g; have h1 : k * (k + 1) / 2 = n := hk.symm.trans hg
  exact htri ((sqrt_tri_eq h1).symm ▸ h1)
private lemma sum_Icc_eq_ite_of_inj {e : ℤ → ℕ} (he : Function.Injective e)
    (hle : ∀ g : ℤ, g.natAbs ≤ e g) (m : ℕ) [Decidable (∃ g : ℤ, e g = m)] :
    (∑ g ∈ Finset.Icc (-(m : ℤ)) m, if e g = m then (1 : ℤ) else 0) =
      if ∃ g : ℤ, e g = m then 1 else 0 := by
  split_ifs with hex
  · obtain ⟨g₀, hg₀⟩ := hex
    have hmem : g₀ ∈ Finset.Icc (-(m : ℤ)) m := Finset.mem_Icc.mpr (by have := hle g₀; omega)
    rw [Finset.sum_eq_single g₀ (fun g _ hne ↦ by
        simp only [ite_eq_right_iff]; exact fun hg ↦ absurd (he (hg.trans hg₀.symm)) hne)
      (fun hnot ↦ absurd hmem hnot)]
    simp [hg₀]
  · exact Finset.sum_eq_zero fun g _ ↦ by
      simp only [ite_eq_right_iff]; exact fun hg ↦ absurd ⟨g, hg⟩ hex
private lemma ramanujanPsi_add_signedTriangularSeries_int :
    PowerSeries.ramanujanPsi ℤ + PowerSeries.signedTriangularSeries ℤ =
      (2 : ℕ) • quadSeries ℤ 2 6 := by
  classical
  ext n
  rw [map_add, map_nsmul, PowerSeries.coeff_ramanujanPsi,
    PowerSeries.coeff_signedTriangularSeries, quadSeries, PowerSeries.coeff_mk, nsmul_eq_mul]
  simp only [Nat.cast_ofNat]; rw [sum_Icc_eq_ite_of_inj quad_even_injective natAbs_le_quad_even n]
  generalize hk_def : (Nat.sqrt (8 * n + 1) - 1) / 2 = k at *
  split_ifs with h1 h2 h2
  · obtain ⟨g | g, hk⟩ := quadToNat_surjective k
    · rw [← hk, (quadToNat_inl_spec g).2]; norm_num
    · obtain ⟨g', hg'⟩ := h2
      have heq : quadToNat (Sum.inr g) * (quadToNat (Sum.inr g) + 1) / 2 =
          quadToNat (Sum.inl g') * (quadToNat (Sum.inl g') + 1) / 2 := by
        rw [hk, h1, (quadToNat_inl_spec g').1, hg']
      exact absurd (quadToNat_injective (tri_strictMono.injective heq)) (by simp)
  · obtain ⟨g | g, hk⟩ := quadToNat_surjective k
    · exact absurd ⟨g, (quadToNat_inl_spec g).1.symm.trans (hk ▸ h1)⟩ h2
    · rw [← hk, (quadToNat_inr_spec g).2]; norm_num
  · exact absurd h2
      (not_exists_of_tri_ne (fun g ↦ ⟨_, (quadToNat_inl_spec g).1.symm⟩) (hk_def ▸ h1))
  · rfl
private lemma ramanujanPsi_sub_signedTriangularSeries_int :
    PowerSeries.ramanujanPsi ℤ - PowerSeries.signedTriangularSeries ℤ =
      (2 : ℕ) • (X * quadSeries ℤ 6 2) := by
  classical
  ext n; rcases n with _ | m
  · simp
  · set n := m + 1
    rw [map_sub, map_nsmul, PowerSeries.coeff_ramanujanPsi,
      PowerSeries.coeff_signedTriangularSeries, nsmul_eq_mul,
      show PowerSeries.coeff n (X * quadSeries ℤ 6 2) = PowerSeries.coeff m (quadSeries ℤ 6 2)
        from by rw [← pow_one (X : ℤ⟦X⟧), PowerSeries.coeff_X_pow_mul']; simp [n],
      quadSeries, PowerSeries.coeff_mk]
    simp only [Nat.cast_ofNat]; rw [sum_Icc_eq_ite_of_inj quad_odd_injective natAbs_le_quad_odd m]
    generalize hk_def : (Nat.sqrt (8 * n + 1) - 1) / 2 = k at *
    split_ifs with h1 h2 h2
    · obtain ⟨g | g, hk⟩ := quadToNat_surjective k
      · obtain ⟨g', hg'⟩ := h2
        have heq : quadToNat (Sum.inl g) * (quadToNat (Sum.inl g) + 1) / 2 =
            quadToNat (Sum.inr g') * (quadToNat (Sum.inr g') + 1) / 2 := by
          rw [hk, h1, (quadToNat_inr_spec g').1, hg']
        exact absurd (quadToNat_injective (tri_strictMono.injective heq)) (by simp)
      · rw [← hk, (quadToNat_inr_spec g).2]; norm_num
    · obtain ⟨g | g, hk⟩ := quadToNat_surjective k
      · rw [← hk, (quadToNat_inl_spec g).2]; norm_num
      · have hspec := (quadToNat_inr_spec g).1; rw [hk, h1] at hspec; exact absurd ⟨g, by omega⟩ h2
    · obtain ⟨g, hg⟩ := h2
      have htri : quadToNat (Sum.inr g) * (quadToNat (Sum.inr g) + 1) / 2 = n := by
        rw [(quadToNat_inr_spec g).1, hg]
      exact absurd ((sqrt_tri_eq htri).symm ▸ htri) (hk_def ▸ h1)
    · rfl
private lemma redSeries_mul_rescale_int (S Q : ℤ⟦X⟧) (s : ℤ)
    (hS : (2 : ℕ) • S * pentagonalSeries ℤ ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 3 +
        s • (pentagonalSeries ℤ ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries ℤ)))
    (hQ : PowerSeries.ramanujanPsi ℤ + s • PowerSeries.signedTriangularSeries ℤ = (2 : ℕ) • Q) :
    S * rescale (-1) (Nat.Partition.oddDistinctsSeries ℤ) *
        expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 = Q := by
  let _topZ : TopologicalSpace ℤ := ⊥; have _discZ : DiscreteTopology ℤ := ⟨rfl⟩
  let P := pentagonalSeries ℤ; let E2 := expand 2 (NeZero.ne 2) P
  let E4 := expand 4 (NeZero.ne 4) P; let O := rescale (-1) (Nat.Partition.oddDistinctsSeries ℤ)
  have hO_prod : O = ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) :=
    (Nat.Partition.hasProd_one_sub_X_pow_odd ℤ).tprod_eq.symm
  have hP : P = O * E2 :=
    hO_prod ▸ (PowerSeries.tprod_one_sub_odd_mul_expand_two (R := ℤ)).symm
  have huE2 : IsUnit E2 := PowerSeries.isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)
  have hPsi : O * PowerSeries.ramanujanPsi ℤ = E2 := huE2.mul_left_cancel <| by
    calc E2 * (O * PowerSeries.ramanujanPsi ℤ) = (O * E2) * PowerSeries.ramanujanPsi ℤ := by ring
      _ = E2 * E2 := by rw [← hP, PowerSeries.pentagonalSeries_mul_ramanujanPsi (R := ℤ), sq]
  have hST : PowerSeries.signedTriangularSeries ℤ = O * E4 :=
    hO_prod ▸ PowerSeries.signedTriangularSeries_eq_tprod_odd_mul_expand_four (R := ℤ)
  have huO : IsUnit O := PowerSeries.isUnit_iff_constantCoeff.mpr <| by
    dsimp only [O]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
      Nat.Partition.coeff_oddDistinctsSeries]
    have h0 : Nat.Partition.oddDistincts 0 = {default} := by
      ext p; simp [Nat.Partition.oddDistincts, Nat.Partition.odds, Nat.Partition.restricted,
        Nat.Partition.distincts, Subsingleton.elim p default]
    rw [h0, Finset.card_singleton, Nat.cast_one]; exact isUnit_one
  have htwo : (2 : ℕ) • (S * O * E2 ^ 2) = (2 : ℕ) • Q := by
    rw [← hQ]; refine (huO.mul (huE2.pow 2)).mul_right_cancel ?_
    calc ((2 : ℕ) • (S * O * E2 ^ 2)) * (O * E2 ^ 2)
        = ((2 : ℕ) • S) * P ^ 2 * E2 ^ 2 := by rw [hP]; simp only [nsmul_eq_mul]; ring
      _ = E2 ^ 3 + s • (P ^ 2 * E4) := hS
      _ = E2 ^ 2 * (O * PowerSeries.ramanujanPsi ℤ) + s • ((O * E2) ^ 2 * E4) := by
          rw [hPsi, ← hP]; ring
      _ = (PowerSeries.ramanujanPsi ℤ + s • PowerSeries.signedTriangularSeries ℤ) *
            (O * E2 ^ 2) := by rw [hST]; simp only [zsmul_eq_mul]; ring
  ext n; have hn := congrArg (PowerSeries.coeff n) htwo
  change PowerSeries.coeff n ((2 : ℕ) • (S * O * E2 ^ 2)) = PowerSeries.coeff n ((2 : ℕ) • Q) at hn
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hn
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hn
private lemma evenRedSeries_mul_rescale_int :
    evenRedSeries ℤ * rescale (-1) (Nat.Partition.oddDistinctsSeries ℤ) *
        expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 = quadSeries ℤ 2 6 :=
  redSeries_mul_rescale_int (evenRedSeries ℤ) (quadSeries ℤ 2 6) 1
    (by simpa using two_smul_evenRedSeries_mul_pentagonalSeries ℤ)
    (by simpa using ramanujanPsi_add_signedTriangularSeries_int)
private lemma oddRedSeries_mul_rescale_int :
    oddRedSeries ℤ * rescale (-1) (Nat.Partition.oddDistinctsSeries ℤ) *
        expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 = X * quadSeries ℤ 6 2 :=
  redSeries_mul_rescale_int (oddRedSeries ℤ) (X * quadSeries ℤ 6 2) (-1)
    (by simpa [sub_eq_add_neg] using two_smul_oddRedSeries_mul_pentagonalSeries ℤ)
    (by simpa [sub_eq_add_neg] using ramanujanPsi_sub_signedTriangularSeries_int)
private lemma map_pentagonalSeries_ringHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [PowerSeries.coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn; simp
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero R hn,
      PowerSeries.coeff_pentagonalSeries_eq_zero S hn, map_zero]
private lemma map_rescale_ringHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R)
    (f : R⟦X⟧) : PowerSeries.map φ (rescale a f) = rescale (φ a) (PowerSeries.map φ f) := by
  ext n; simp [PowerSeries.coeff_map, PowerSeries.coeff_rescale]
private lemma map_redSeries_mul_rescale (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (S : ℤ⟦X⟧) :
    PowerSeries.map (Int.castRingHom R) (S * rescale (-1) (Nat.Partition.oddDistinctsSeries ℤ) *
        expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2) =
      PowerSeries.map (Int.castRingHom R) S * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 := by
  simp only [map_mul, map_pow, map_rescale_ringHom, map_neg, map_one,
    Nat.Partition.map_oddDistinctsSeries, map_expand_ringHom, map_pentagonalSeries_ringHom,
    (Nat.Partition.hasProd_one_sub_X_pow_odd R).tprod_eq]
/-- Jacobi triple product $q$-Pochhammer identity for `evenRedSeries R` in `R⟦X⟧`. -/
theorem evenRedSeries_mul_qPochhammer (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    evenRedSeries R * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 =
      expand 16 (NeZero.ne 16) (pentagonalSeries R) * (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 6))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 10))) := by
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) evenRedSeries_mul_rescale_int
  have h10 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (6 + 2 * 2 + 2 * (6 + 2) * n))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 10)) := by congr 1; funext n; congr 2; omega
  have h6 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (6 + 2 * (6 + 2) * n))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 6)) := by congr 1; funext n; congr 2; omega
  rw [map_redSeries_mul_rescale, map_evenRedSeries, map_quadSeries,
    quadSeries_eq_tsum (by decide) (by decide), PowerSeries.tsum_pow_quadratic_eq_tprod
      (R := R) (l := 2) (s := 6) (by decide) (by decide), h10, h6] at hmap
  rw [hmap]; ac_rfl
/-- Jacobi triple product $q$-Pochhammer identity for `oddRedSeries R` in `R⟦X⟧`. -/
theorem oddRedSeries_mul_qPochhammer (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    oddRedSeries R * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 =
      X * expand 16 (NeZero.ne 16) (pentagonalSeries R) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 2))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 14))) := by
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) oddRedSeries_mul_rescale_int
  have h14 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 + 2 * 6 + 2 * (2 + 6) * n))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 14)) := by congr 1; funext n; congr 2; omega
  have h2 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 + 2 * (2 + 6) * n))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (16 * n + 2)) := by congr 1; funext n; congr 2; omega
  rw [map_redSeries_mul_rescale, map_oddRedSeries, map_mul, PowerSeries.map_X, map_quadSeries,
    quadSeries_eq_tsum (by decide) (by decide), PowerSeries.tsum_pow_quadratic_eq_tprod
      (R := R) (l := 6) (s := 2) (by decide) (by decide), h14, h2] at hmap
  rw [hmap]; ac_rfl

/-! ### Analytic Generating Functions and Product Identities on `‖q‖ < 1` -/
section AnalyticIdentities
private lemma norm_pow_lt_one_of_pos {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {m : ℕ} (hm : 0 < m) : ‖q ^ m‖ < 1 :=
  norm_pow q m ▸ pow_lt_one₀ (norm_nonneg q) hq hm.ne'
private lemma norm_intCast_le_natAbs (𝕜 : Type*) [NormedField 𝕜] (m : ℤ) :
    ‖(m : 𝕜)‖ ≤ (m.natAbs : ℝ) := by
  have hnat : ∀ n : ℕ, ‖(n : 𝕜)‖ ≤ (n : ℝ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, Nat.cast_succ]; exact (norm_add_le _ 1).trans (by simp [ih])
  rcases m with n | n
  · simpa using hnat n
  · rw [Int.negSucc_eq, Int.cast_neg, norm_neg, show (-(n + 1 : ℤ)).natAbs = n + 1 by omega]
    simpa using hnat (n + 1)
private def HasEval {𝕜 : Type*} [NormedField 𝕜] (F : ℤ⟦X⟧) (q v : 𝕜) : Prop :=
  HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n F : ℤ) : 𝕜) * q ^ n) v ∧
    Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n F : ℤ) : 𝕜) * q ^ n‖)
private lemma HasEval.unique {𝕜 : Type*} [NormedField 𝕜] {F : ℤ⟦X⟧} {q u v : 𝕜}
    (hu : HasEval F q u) (hv : HasEval F q v) : u = v := hu.1.unique hv.1
private lemma hasEval_of_le_partition {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (F : ℤ⟦X⟧) {q : 𝕜} (hq : ‖q‖ < 1)
    (hle : ∀ n : ℕ, (PowerSeries.coeff n F).natAbs ≤ Fintype.card (Nat.Partition n)) :
    HasEval F q (∑' n : ℕ, ((PowerSeries.coeff n F : ℤ) : 𝕜) * q ^ n) :=
  have hs : Summable fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : ℝ) * ‖q‖ ^ n := by
    simpa only [Combinatorics.weightedPartitionCount_const_one] using
      Combinatorics.summable_weightedPartitionCount_mul_pow
        Combinatorics.hasPolyWeightGrowth_const_one
        (by rwa [Real.norm_of_nonneg (norm_nonneg q)] : ‖‖q‖‖ < 1)
  have hn : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n F : ℤ) : 𝕜) * q ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right
          ((norm_intCast_le_natAbs 𝕜 _).trans (Nat.cast_le.mpr (hle n)))
          (pow_nonneg (norm_nonneg q) n)) hs
  ⟨hn.of_norm.hasSum, hn⟩
private lemma hasEval_of_le_one {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (F : ℤ⟦X⟧) {q : 𝕜} (hq : ‖q‖ < 1) (hle : ∀ n : ℕ, (PowerSeries.coeff n F).natAbs ≤ 1) :
    HasEval F q (∑' n : ℕ, ((PowerSeries.coeff n F : ℤ) : 𝕜) * q ^ n) :=
  hasEval_of_le_partition F hq fun n ↦ (hle n).trans (Fintype.card_pos_iff.mpr ⟨.indiscrete n⟩)
private lemma hasEval_one {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) : HasEval (1 : ℤ⟦X⟧) q 1 :=
  ⟨by rw [← show ((PowerSeries.coeff 0 (1 : ℤ⟦X⟧) : ℤ) : 𝕜) * q ^ 0 = 1 by simp]
      exact hasSum_single 0 fun n hn ↦ by simp [PowerSeries.coeff_one, hn],
   summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      rw [Finset.mem_singleton] at hn; simp [PowerSeries.coeff_one, hn]⟩
private lemma HasEval.add {𝕜 : Type*} [NormedField 𝕜] {F G : ℤ⟦X⟧} {q u v : 𝕜}
    (hF : HasEval F q u) (hG : HasEval G q v) : HasEval (F + G) q (u + v) :=
  ⟨by simpa only [map_add, Int.cast_add, add_mul] using hF.1.add hG.1,
   Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [map_add, Int.cast_add, add_mul]; exact norm_add_le _ _) (hF.2.add hG.2)⟩
private lemma HasEval.sub {𝕜 : Type*} [NormedField 𝕜] {F G : ℤ⟦X⟧} {q u v : 𝕜}
    (hF : HasEval F q u) (hG : HasEval G q v) : HasEval (F - G) q (u - v) :=
  ⟨by simpa only [map_sub, Int.cast_sub, sub_mul] using hF.1.sub hG.1,
   Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [map_sub, Int.cast_sub, sub_mul]; exact norm_sub_le _ _) (hF.2.add hG.2)⟩
private lemma HasEval.nsmul {𝕜 : Type*} [NormedField 𝕜] (c : ℕ) {F : ℤ⟦X⟧} {q u : 𝕜}
    (hF : HasEval F q u) : HasEval (c • F) q ((c : 𝕜) * u) :=
  ⟨(hF.1.mul_left (c : 𝕜)).congr_fun fun n ↦ by
      rw [nsmul_eq_mul, PowerSeries.coeff_natCast_mul, Int.cast_mul, Int.cast_natCast]; ring,
   (hF.2.mul_left ‖(c : 𝕜)‖).congr fun n ↦ by
      rw [nsmul_eq_mul, PowerSeries.coeff_natCast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]
      simp only [norm_mul]⟩
private lemma coeff_mul_mul_pow {𝕜 : Type*} [CommRing 𝕜] (F G : ℤ⟦X⟧) (q : 𝕜) (n : ℕ) :
    ((PowerSeries.coeff n (F * G) : ℤ) : 𝕜) * q ^ n = ∑ kl ∈ Finset.antidiagonal n,
        (((PowerSeries.coeff kl.1 F : ℤ) : 𝕜) * q ^ kl.1) *
          (((PowerSeries.coeff kl.2 G : ℤ) : 𝕜) * q ^ kl.2) := by
  rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun kl hkl ↦ by
    rw [Finset.mem_antidiagonal] at hkl; rw [Int.cast_mul, ← hkl, pow_add]; ring
private lemma HasEval.mul {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {F G : ℤ⟦X⟧} {q u v : 𝕜} (hF : HasEval F q u) (hG : HasEval G q v) :
    HasEval (F * G) q (u * v) :=
  have hn : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n (F * G) : ℤ) : 𝕜) * q ^ n‖ :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hF.2 hG.2).congr fun n ↦ by
      rw [coeff_mul_mul_pow]
  ⟨(by simp_rw [coeff_mul_mul_pow]
       exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hF.2 hG.2).symm.trans
         (by rw [hF.1.tsum_eq, hG.1.tsum_eq]) :
    (∑' n : ℕ, ((PowerSeries.coeff n (F * G) : ℤ) : 𝕜) * q ^ n) = u * v) ▸
    hn.of_norm.hasSum, hn⟩
private lemma HasEval.pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {F : ℤ⟦X⟧} {q u : 𝕜} (hF : HasEval F q u) : ∀ k : ℕ, HasEval (F ^ k) q (u ^ k)
  | 0 => by simpa using hasEval_one q
  | k + 1 => by rw [pow_succ', pow_succ']; exact hF.mul (hF.pow k)
private lemma HasEval.X_mul {𝕜 : Type*} [NormedField 𝕜] {F : ℤ⟦X⟧} {q u : 𝕜}
    (hF : HasEval F q u) : HasEval (X * F) q (q * u) :=
  ⟨by rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
      have h0 : ((PowerSeries.coeff 0 (X * F) : ℤ) : 𝕜) * q ^ 0 = 0 := by simp
      rw [h0, sub_zero]; exact (hF.1.mul_left q).congr_fun fun n ↦ by
        rw [← pow_one (X : ℤ⟦X⟧), PowerSeries.coeff_X_pow_mul']; simp [pow_succ']; ring,
   by rw [← summable_nat_add_iff 1]; exact (hF.2.mul_left ‖q‖).congr fun n ↦ by
        rw [← pow_one (X : ℤ⟦X⟧), PowerSeries.coeff_X_pow_mul']
        simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
        rw [pow_succ', mul_left_comm]; simp only [norm_mul]⟩
private lemma HasEval.expand {𝕜 : Type*} [NormedField 𝕜] {F : ℤ⟦X⟧} {q u : 𝕜} {m : ℕ}
    (hm : m ≠ 0) (hF : HasEval F (q ^ m) u) : HasEval (expand m hm F) q u :=
  have hinj : Function.Injective (fun k : ℕ ↦ m * k) := fun _ _ h ↦ mul_left_cancel₀ hm h
  ⟨by rw [← hinj.hasSum_iff fun _ hn ↦ by
        simp [PowerSeries.coeff_expand_of_not_dvd m hm F (fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩)]]
      exact hF.1.congr_fun fun _ ↦ by simp [PowerSeries.coeff_expand_mul, pow_mul],
   by rw [← hinj.summable_iff fun _ hn ↦ by
        simp [PowerSeries.coeff_expand_of_not_dvd m hm F (fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩)]]
      exact hF.2.congr fun _ ↦ by simp [PowerSeries.coeff_expand_mul, pow_mul]⟩
private lemma HasEval.rescale_neg_one {𝕜 : Type*} [NormedField 𝕜] {F : ℤ⟦X⟧} {q u : 𝕜}
    (hF : HasEval F (-q) u) : HasEval (rescale (-1) F) q u :=
  have hc : ∀ n : ℕ, ((PowerSeries.coeff n (rescale (-1) F) : ℤ) : 𝕜) * q ^ n =
      (-1 : 𝕜) ^ n * (((PowerSeries.coeff n F : ℤ) : 𝕜) * q ^ n) := fun n ↦ by
    rw [PowerSeries.coeff_rescale, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]; ring
  ⟨hF.1.congr_fun fun n ↦ by rw [hc, neg_pow]; ring,
   hF.2.congr fun n ↦ by
      rw [hc]
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]⟩
private lemma hasEval_pentagonalSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEval (pentagonalSeries ℤ) q (TauCeti.qPochhammerInf q q) := by
  have ha := hasEval_of_le_one (pentagonalSeries ℤ) hq fun n ↦ by
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hn; rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.negOnePow_def]
      rcases k with m | m <;> simp [zpow_negSucc]
    · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hn]; simp
  have hterm : ∀ k : ℤ,
      ((PowerSeries.coeff (pentagonal k) (pentagonalSeries ℤ) : ℤ) : 𝕜) * q ^ pentagonal k =
        (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) := fun k ↦ by
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
    change ((k.negOnePow : ℤ) : 𝕜) * q ^ pentagonal k = _
    rw [Int.negOnePow_def, ← natCast_pentagonal k, zpow_natCast]
    rcases k with m | m
    · simp
    · rw [zpow_negSucc, ← inv_pow, inv_neg, inv_one, zpow_negSucc, ← inv_pow, inv_neg, inv_one]
      simp
  exact ⟨(pentagonal_injective.hasSum_iff fun n hn ↦ by
    rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hn, Int.cast_zero, zero_mul]).mp <| by
      rw [← QCalculus.tsum_pentagonal_eq_qPochhammerInf hq]
      exact (ha.2.of_norm.comp_injective pentagonal_injective).congr hterm |>.hasSum.congr_fun
        fun k ↦ by dsimp [Function.comp_def]; exact hterm k,
    ha.2⟩
private lemma hasEval_partitionSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEval (Nat.Partition.partitionSeries ℤ) q (TauCeti.qPochhammerInf q q)⁻¹ := by
  have hp := hasEval_of_le_partition (Nat.Partition.partitionSeries ℤ) hq fun n ↦ by
    rw [Nat.Partition.coeff_partitionSeries, Int.natAbs_natCast]
  have hmul := hp.mul (hasEval_pentagonalSeries hq)
  rw [Nat.Partition.partitionSeries_mul_pentagonalSeries ℤ] at hmul
  exact (eq_inv_of_mul_eq_one_left (hmul.unique (hasEval_one q))) ▸ hp
private lemma hasEval_distinctsSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEval (Nat.Partition.distinctsSeries ℤ) q (TauCeti.qPochhammerInf (-q) q) := by
  have hd := hasEval_of_le_partition (Nat.Partition.distinctsSeries ℤ) hq fun n ↦ by
    rw [Nat.Partition.coeff_distinctsSeries, Int.natAbs_natCast, Nat.Partition.distincts]
    exact Finset.card_filter_le _ _
  have hmul := hd.mul (hasEval_pentagonalSeries hq)
  rw [Nat.Partition.distinctsSeries_mul_pentagonalSeries ℤ] at hmul
  have heq := hmul.unique
    ((hasEval_pentagonalSeries (norm_pow_lt_one_of_pos hq two_pos)).expand (NeZero.ne 2))
  rw [QSeries.qPochhammerInf_sq_eq_mul_neg hq, mul_comm (TauCeti.qPochhammerInf q q)] at heq
  exact (mul_right_cancel₀ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq) heq.symm) ▸ hd
private lemma hasEval_oddDistinctsSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEval (Nat.Partition.oddDistinctsSeries ℤ) q (TauCeti.qPochhammerInf (-q) (q ^ 2)) := by
  have hq2 := norm_pow_lt_one_of_pos hq two_pos
  have ho := hasEval_of_le_partition (Nat.Partition.oddDistinctsSeries ℤ) hq fun n ↦ by
    rw [Nat.Partition.coeff_oddDistinctsSeries, Int.natAbs_natCast, Nat.Partition.oddDistincts]
    exact (Finset.card_le_card Finset.inter_subset_left).trans
      (by rw [Nat.Partition.odds, Nat.Partition.restricted]; exact Finset.card_filter_le _ _)
  have hmul := ho.mul ((hasEval_distinctsSeries hq2).expand (NeZero.ne 2))
  rw [← Nat.Partition.distinctsSeries_eq_oddDistinctsSeries_mul_expand ℤ] at hmul
  have heq := (hasEval_distinctsSeries hq).unique hmul
  have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by rwa [norm_neg])
  rw [← div_mul_cancel₀ (TauCeti.qPochhammerInf (-q) q) hne,
    ← QSeries.qPochhammerInf_neg_odd_eq_div hq] at heq
  exact ((mul_right_cancel₀ hne heq).symm) ▸ ho
private lemma hasEval_quadSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {l s : ℕ} (hl : 0 < l) (hs : 0 < s)
    (hinj : Function.Injective (fun g : ℤ ↦ Int.toNat ((s : ℤ) * g ^ 2 + l * g * (g + 1))))
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEval (quadSeries ℤ l s) q
      (∑' g : ℤ, q ^ Int.toNat ((s : ℤ) * g ^ 2 + l * g * (g + 1))) := by
  classical
  have ha := hasEval_of_le_one (quadSeries ℤ l s) hq fun n ↦ by
    rw [quadSeries, PowerSeries.coeff_mk, sum_Icc_eq_ite_of_inj hinj (natAbs_le_quadExp hl hs) n]
    split_ifs <;> simp
  refine ⟨?_, ha.2⟩
  set e : ℤ → ℕ := fun g ↦ Int.toNat ((s : ℤ) * g ^ 2 + l * g * (g + 1))
  have hnorm : Summable fun g : ℤ ↦ ‖q ^ e g‖ := by
    have hnat : Summable fun g : ℤ ↦ ‖q‖ ^ g.natAbs :=
      summable_int_iff_summable_nat_and_neg.mpr
        ⟨by simpa using summable_geometric_of_lt_one (norm_nonneg q) hq,
         by simpa using summable_geometric_of_lt_one (norm_nonneg q) hq⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun g ↦ ?_) hnat
    rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (natAbs_le_quadExp hl hs g)
  have hfib := hnorm.of_norm.hasSum.tsum_fiberwise e
  have hcongr : (fun n : ℕ ↦ ∑' b : e ⁻¹' {n}, q ^ e b) =
      fun n : ℕ ↦ ((PowerSeries.coeff n (quadSeries ℤ l s) : ℤ) : 𝕜) * q ^ n := by
    ext n; let S : Finset ℤ := (Finset.Icc (-(n : ℤ)) n).filter (fun g ↦ e g = n)
    let eqv : (e ⁻¹' {n}) ≃ S :=
      { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by
          have hle := natAbs_le_quadExp hl hs x.1; have hx : e x.1 = n := x.2
          dsimp only [e] at hx; omega), x.2⟩⟩
        invFun := fun y ↦ ⟨y.1, (Finset.mem_filter.mp y.2).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hsort : (∑ b : S, q ^ e b.1) = ∑ g ∈ S, q ^ e g :=
      Finset.sum_coe_sort S (fun g ↦ q ^ e g)
    rw [← eqv.symm.tsum_eq, tsum_fintype, quadSeries, PowerSeries.coeff_mk, Int.cast_sum,
      Finset.sum_mul]; dsimp only [eqv, Equiv.coe_fn_symm_mk]
    rw [hsort, Finset.sum_filter _ _]
    exact Finset.sum_congr rfl fun g _ ↦ by split_ifs with hg <;> simp [e, hg]
  rwa [← hcongr]
private lemma hasEval_countSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (f : ℕ → ℕ) (hf : ∀ n : ℕ, f n ≤ twoColorCount n) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEval (PowerSeries.mk fun n ↦ (f n : ℤ)) q (∑' n : ℕ, (f n : 𝕜) * q ^ n) := by
  have hovp := (hasEval_distinctsSeries (𝕜 := ℝ) (q := ‖q‖) (by simpa using hq)).mul
    (hasEval_partitionSeries (𝕜 := ℝ) (q := ‖q‖) (by simpa using hq))
  rw [← Nat.Partition.overpartitionSeries_eq_distinctsSeries_mul_partitionSeries] at hovp
  have hn : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n (PowerSeries.mk fun k ↦ (f k : ℤ)) : ℤ) : 𝕜) * q ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hovp.2
    simp only [PowerSeries.coeff_mk, Nat.Partition.coeff_overpartitionSeries, Int.cast_natCast,
      norm_mul, norm_pow]
    have hle : ‖(f n : 𝕜)‖ ≤ (Nat.Partition.overpartitionCount n : ℝ) := by
      have h0 := norm_intCast_le_natAbs 𝕜 (f n : ℤ); rw [Int.cast_natCast, Int.natAbs_natCast] at h0
      exact h0.trans (Nat.cast_le.mpr ((hf n).trans_eq (twoColorCount_eq_overpartitionCount n)))
    rw [Real.norm_natCast, norm_norm]
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg q) n)
  exact ⟨(by simp : (∑' n : ℕ, ((PowerSeries.coeff n (PowerSeries.mk fun k ↦ (f k : ℤ)) : ℤ) : 𝕜) *
    q ^ n) = ∑' n : ℕ, (f n : 𝕜) * q ^ n) ▸ hn.of_norm.hasSum, hn⟩
private lemma qPochhammerInf_odd_mul_even_sq_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 ≠ 0 :=
  have hq2 := norm_pow_lt_one_of_pos hq two_pos
  mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq)
    (pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2))
variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
/-- Analytic generating function `∑_{n ≥ 0} F(n) q^n = (-q; q)_∞ / (q; q)_∞` (`HasSum`). -/
theorem hasSum_twoColorCount {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (twoColorCount n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q) := by
  have hev := (hasEval_distinctsSeries hq).mul (hasEval_partitionSeries hq)
  rw [← Nat.Partition.overpartitionSeries_eq_distinctsSeries_mul_partitionSeries,
    ← div_eq_mul_inv] at hev
  exact hev.1.congr_fun fun n ↦ by
    simp [Nat.Partition.coeff_overpartitionSeries, twoColorCount_eq_overpartitionCount]
theorem summable_twoColorCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (twoColorCount n : 𝕜) * q ^ n := (hasSum_twoColorCount hq).summable
/-- Analytic generating function `∑_{n ≥ 0} F(n) q^n = (-q; q)_∞ / (q; q)_∞` (`tsum`). -/
theorem tsum_twoColorCount {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (twoColorCount n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q :=
  (hasSum_twoColorCount hq).tsum_eq
private lemma summable_of_le_twoColorCount (f : ℕ → ℕ) (hf : ∀ n, f n ≤ twoColorCount n)
    {q : 𝕜} (hq : ‖q‖ < 1) : Summable fun n : ℕ ↦ (f n : 𝕜) * q ^ n :=
  (hasEval_countSeries f hf hq).1.summable.congr fun _ ↦ by simp
theorem summable_evenRedCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (evenRedCount n : 𝕜) * q ^ n :=
  summable_of_le_twoColorCount evenRedCount (fun n ↦ by
    rw [evenRedCount_def, twoColorCount_def]; exact Finset.card_filter_le _ _) hq
theorem summable_oddRedCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (oddRedCount n : 𝕜) * q ^ n :=
  summable_of_le_twoColorCount oddRedCount (fun n ↦ by
    rw [oddRedCount_def, twoColorCount_def]; exact Finset.card_filter_le _ _) hq
/-- Analytic generating function `∑_{n ≥ 0} F(n) q^n = ((q^2; q^2)_∞ (q; q^2)_∞^2)⁻¹` (`tsum`). -/
theorem tsum_twoColorCount_eq_inv {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (twoColorCount n : 𝕜) * q ^ n) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2)⁻¹ := by
  have hq2 := norm_pow_lt_one_of_pos hq two_pos
  have hne1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hne2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  rw [tsum_twoColorCount hq, ← QSeries.qPochhammerInf_odd_mul_even hq]
  have hneg := QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq
  field_simp [hne1, hne2]; linear_combination hneg
theorem hasSum_twoColorCount_eq_inv {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (twoColorCount n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2)⁻¹ :=
  tsum_twoColorCount_eq_inv hq ▸ (summable_twoColorCount_mul_pow hq).hasSum
/-- Analytic generating function `∑_{n ≥ 0} H(n) q^n = (-q^2; q^2)_∞ (-q; q^2)_∞^2` (`HasSum`). -/
theorem hasSum_colorDistinctCount {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (colorDistinctCount n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2) := by
  have hev := (hasEval_oddDistinctsSeries hq).mul (hasEval_distinctsSeries hq)
  rw [← Nat.Partition.oddOverpartitionSeries_eq_oddDistinctsSeries_mul_distinctsSeries,
    QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq, neg_mul, ← sq,
    show TauCeti.qPochhammerInf (-q) (q ^ 2) *
      (TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2)) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2
      by ring] at hev
  exact hev.1.congr_fun fun n ↦ by
    simp [Nat.Partition.coeff_oddOverpartitionSeries, colorDistinctCount_eq_oddOverpartitionCount]
theorem summable_colorDistinctCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (colorDistinctCount n : 𝕜) * q ^ n :=
  (hasSum_colorDistinctCount hq).summable
/-- Analytic generating function `∑_{n ≥ 0} H(n) q^n = (-q^2; q^2)_∞ (-q; q^2)_∞^2` (`tsum`). -/
theorem tsum_colorDistinctCount {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (colorDistinctCount n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 :=
  (hasSum_colorDistinctCount hq).tsum_eq
theorem hasSum_colorDistinctCount_sub_one {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (colorDistinctCount (n + 1) : 𝕜) * q ^ (n + 1))
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 - 1) := by
  simpa [sub_eq_add_neg, add_comm] using
    (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ (colorDistinctCount n : 𝕜) * q ^ n)).mpr
      (hasSum_colorDistinctCount hq)
theorem tsum_colorDistinctCount_sub_one {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (colorDistinctCount (n + 1) : 𝕜) * q ^ (n + 1)) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 - 1 :=
  (hasSum_colorDistinctCount_sub_one hq).tsum_eq
private lemma two_mul_tsum_red_mul_qPochhammer {f : ℕ → ℕ} (hf : ∀ n, f n ≤ twoColorCount n)
    {q : 𝕜} (hq : ‖q‖ < 1) (rhs : ℤ⟦X⟧) (v : 𝕜)
    (hser : (2 : ℕ) • (PowerSeries.mk fun n ↦ (f n : ℤ)) * pentagonalSeries ℤ ^ 2 *
        expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 = rhs) (hrhs : HasEval rhs q v) :
    2 * (∑' n : ℕ, (f n : 𝕜) * q ^ n) *
        TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 = v :=
  (((((hasEval_countSeries f hf hq).nsmul 2).mul ((hasEval_pentagonalSeries hq).pow 2)).mul
    (((hasEval_pentagonalSeries (norm_pow_lt_one_of_pos hq two_pos)).expand
      (NeZero.ne 2)).pow 2)).unique (hser ▸ hrhs))
private lemma hasEval_euler_rhs {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEval (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 3 +
        pentagonalSeries ℤ ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries ℤ)) q
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 +
        TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4)) :=
  (((hasEval_pentagonalSeries (norm_pow_lt_one_of_pos hq two_pos)).expand
    (NeZero.ne 2)).pow 3).add (((hasEval_pentagonalSeries hq).pow 2).mul
      ((hasEval_pentagonalSeries (norm_pow_lt_one_of_pos hq (by decide : 0 < 4))).expand
        (NeZero.ne 4)))
/-- Analytic Euler pentagonal relation for `evenRedCount` on `‖q‖ < 1`. -/
theorem two_mul_tsum_evenRedCount_mul_qPochhammer {q : 𝕜} (hq : ‖q‖ < 1) :
    2 * (∑' n : ℕ, (evenRedCount n : 𝕜) * q ^ n) *
        TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 +
        TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) :=
  two_mul_tsum_red_mul_qPochhammer
    (fun n ↦ by rw [evenRedCount_def, twoColorCount_def]; exact Finset.card_filter_le _ _) hq _ _
    (two_smul_evenRedSeries_mul_pentagonalSeries ℤ) (hasEval_euler_rhs hq)
/-- Analytic Euler pentagonal relation for `oddRedCount` on `‖q‖ < 1`. -/
theorem two_mul_tsum_oddRedCount_mul_qPochhammer {q : 𝕜} (hq : ‖q‖ < 1) :
    2 * (∑' n : ℕ, (oddRedCount n : 𝕜) * q ^ n) *
        TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 -
        TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) :=
  two_mul_tsum_red_mul_qPochhammer
    (fun n ↦ by rw [oddRedCount_def, twoColorCount_def]; exact Finset.card_filter_le _ _) hq _ _
    (two_smul_oddRedSeries_mul_pentagonalSeries ℤ)
    ((((hasEval_pentagonalSeries (norm_pow_lt_one_of_pos hq two_pos)).expand
      (NeZero.ne 2)).pow 3).sub (((hasEval_pentagonalSeries hq).pow 2).mul
        ((hasEval_pentagonalSeries (norm_pow_lt_one_of_pos hq (by decide : 0 < 4))).expand
          (NeZero.ne 4))))
omit [CompleteSpace 𝕜] in
private lemma tsum_two_mul_count_of_qPochhammer {f : ℕ → ℕ} {q s : 𝕜} (hq : ‖q‖ < 1)
    (hid : 2 * (∑' n : ℕ, (f n : 𝕜) * q ^ n) * TauCeti.qPochhammerInf q q ^ 2 *
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 +
        s * (TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4))) :
    (∑' n : ℕ, (2 : 𝕜) * (f n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q q ^ 2 +
        s * (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) := by
  have hne1 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq2 := norm_pow_lt_one_of_pos hq two_pos
  have hne2 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  simp_rw [mul_assoc, tsum_mul_left]; field_simp [hne1, hne2]; linear_combination hid
/-- Euler pentagonal formula (`tsum`) for `2 * F_0(n)` on `‖q‖ < 1`. -/
theorem tsum_two_mul_evenRedCount {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (2 : 𝕜) * (evenRedCount n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q q ^ 2 +
        TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 := by
  simpa using tsum_two_mul_count_of_qPochhammer hq (s := 1)
    (by simpa using two_mul_tsum_evenRedCount_mul_qPochhammer hq)
theorem hasSum_two_mul_evenRedCount {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (2 : 𝕜) * (evenRedCount n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q q ^ 2 +
        TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) :=
  (tsum_two_mul_evenRedCount hq) ▸
    (((summable_evenRedCount_mul_pow hq).mul_left 2).congr fun _ ↦ (mul_assoc _ _ _).symm).hasSum
/-- Euler pentagonal formula (`tsum`) for `2 * F_1(n)` on `‖q‖ < 1`. -/
theorem tsum_two_mul_oddRedCount {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (2 : 𝕜) * (oddRedCount n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q q ^ 2 -
        TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 := by
  simpa [sub_eq_add_neg, neg_mul] using tsum_two_mul_count_of_qPochhammer hq (s := -1)
    (by simpa [sub_eq_add_neg, neg_mul] using two_mul_tsum_oddRedCount_mul_qPochhammer hq)
theorem hasSum_two_mul_oddRedCount {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (2 : 𝕜) * (oddRedCount n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q q ^ 2 -
        TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) :=
  (tsum_two_mul_oddRedCount hq) ▸
    (((summable_oddRedCount_mul_pow hq).mul_left 2).congr fun _ ↦ (mul_assoc _ _ _).symm).hasSum
private lemma tsum_redCount_mul_qPochhammer_of_quad {f : ℕ → ℕ} (hf : ∀ n, f n ≤ twoColorCount n)
    {q : 𝕜} (hq : ‖q‖ < 1) {l s : ℕ} (hl : 0 < l) (hs : 0 < s)
    (hinj : Function.Injective (fun g : ℤ ↦ Int.toNat ((s : ℤ) * g ^ 2 + l * g * (g + 1))))
    (rhs : ℤ⟦X⟧) (v : 𝕜)
    (hser : (PowerSeries.mk fun n ↦ (f n : ℤ)) * rescale (-1) (Nat.Partition.oddDistinctsSeries ℤ) *
        expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 = rhs)
    (hrhs : HasEval (quadSeries ℤ l s) q
        (∑' g : ℤ, q ^ Int.toNat ((s : ℤ) * g ^ 2 + l * g * (g + 1))) → HasEval rhs q v) :
    (∑' n : ℕ, (f n : 𝕜) * q ^ n) *
        TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 = v :=
  have hO := (hasEval_oddDistinctsSeries (by rwa [norm_neg] : ‖-q‖ < 1)).rescale_neg_one
  (((hasEval_countSeries f hf hq).mul (by rwa [neg_neg, neg_sq] at hO)).mul
    (((hasEval_pentagonalSeries (norm_pow_lt_one_of_pos hq two_pos)).expand
      (NeZero.ne 2)).pow 2)).unique (hser ▸ hrhs (hasEval_quadSeries hl hs hinj hq))
/-- Analytic Jacobi triple product identity for `evenRedCount` on `‖q‖ < 1`. -/
theorem tsum_evenRedCount_mul_qPochhammer {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (evenRedCount n : 𝕜) * q ^ n) *
        TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 =
      TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) * TauCeti.qPochhammerInf (-q ^ 6) (q ^ 16) *
        TauCeti.qPochhammerInf (-q ^ 10) (q ^ 16) := by
  have hqtp := QSeries.tsum_pow_quadratic_eq_qPochhammerInf (l := 2) (s := 6) (by decide)
    (by decide) hq
  rw [tsum_redCount_mul_qPochhammer_of_quad
    (fun n ↦ by rw [evenRedCount_def, twoColorCount_def]; exact Finset.card_filter_le _ _)
    hq (by decide) (by decide) quad_even_injective _ _ evenRedSeries_mul_rescale_int
    (fun hR ↦ by rw [hqtp] at hR; exact hR)]; ring
/-- $q$-Pochhammer product (`tsum`) for `evenRedCount` on `‖q‖ < 1`. -/
theorem tsum_evenRedCount {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (evenRedCount n : 𝕜) * q ^ n) =
      (TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) * TauCeti.qPochhammerInf (-q ^ 6) (q ^ 16) *
        TauCeti.qPochhammerInf (-q ^ 10) (q ^ 16)) /
        (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) :=
  eq_div_of_mul_eq (qPochhammerInf_odd_mul_even_sq_ne_zero hq)
    (by rw [← mul_assoc]; exact tsum_evenRedCount_mul_qPochhammer hq)
theorem hasSum_evenRedCount {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (evenRedCount n : 𝕜) * q ^ n)
      ((TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) * TauCeti.qPochhammerInf (-q ^ 6) (q ^ 16) *
        TauCeti.qPochhammerInf (-q ^ 10) (q ^ 16)) /
        (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2)) :=
  tsum_evenRedCount hq ▸ (summable_evenRedCount_mul_pow hq).hasSum
/-- Analytic Jacobi triple product identity for `oddRedCount` on `‖q‖ < 1`. -/
theorem tsum_oddRedCount_mul_qPochhammer {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (oddRedCount n : 𝕜) * q ^ n) *
        TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 =
      q * (TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 16) *
        TauCeti.qPochhammerInf (-q ^ 14) (q ^ 16)) := by
  have hqtp := QSeries.tsum_pow_quadratic_eq_qPochhammerInf (l := 6) (s := 2) (by decide)
    (by decide) hq
  rw [tsum_redCount_mul_qPochhammer_of_quad
    (fun n ↦ by rw [oddRedCount_def, twoColorCount_def]; exact Finset.card_filter_le _ _)
    hq (by decide) (by decide) quad_odd_injective _ _ oddRedSeries_mul_rescale_int
    (fun hR ↦ by have h := hR.X_mul; rw [hqtp] at h; exact h)]; ring
/-- $q$-Pochhammer product (`tsum`) for `oddRedCount` on `‖q‖ < 1`. -/
theorem tsum_oddRedCount {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (oddRedCount n : 𝕜) * q ^ n) =
      (q * (TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 16) *
        TauCeti.qPochhammerInf (-q ^ 14) (q ^ 16))) /
        (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) :=
  eq_div_of_mul_eq (qPochhammerInf_odd_mul_even_sq_ne_zero hq)
    (by rw [← mul_assoc]; exact tsum_oddRedCount_mul_qPochhammer hq)
theorem hasSum_oddRedCount {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (oddRedCount n : 𝕜) * q ^ n)
      ((q * (TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 16) *
        TauCeti.qPochhammerInf (-q ^ 14) (q ^ 16))) /
        (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2)) :=
  tsum_oddRedCount hq ▸ (summable_oddRedCount_mul_pow hq).hasSum

end AnalyticIdentities

end Papers.arxiv_2607_07079
