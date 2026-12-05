module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Quan-Hui Yang, "On a
   problem of Erdős and Nathanson related to minimal asymptotic bases of order $h$",
   arXiv:2609.08706, https://arxiv.org/abs/2609.08706. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08706.LacunarySequence
public import Papers.arxiv_2609_08706.WeylEquidistribution

import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Denumerable

/-!
# Explicit Construction of $B$, $C$, and $A = B \cup C$ with Unbounded Disjoint Representations

Formalizes the constructive sequence step in the proof of Theorem 1 (Section 2,
`lines 183–333`, equations `\eqref{eq1}`–`\eqref{eq7}`) of Shi-Qiang Chen and Quan-Hui Yang,
*On a problem of Erdős and Nathanson related to minimal asymptotic bases of order $h$*
(`arXiv:2609.08706`), under standard Lean axioms:

1. **Enumeration of rational subintervals and residue parities (`RatInterval`, `intervalEpsSeq`)**:
   enumerates $\mathcal{I} \times \{0, 1\}$, where
   $\mathcal{I} = \{(a, b) : a, b \in \mathbb{Q} \cap [0, 1],\; a < b\}$, so that every pair
   $(I, \varepsilon)$ occurs infinitely often (`infinite_intervalEpsSeq_eq`).
2. **Recursive lacunary sequence (`qSeq`, `bSeq`)**: constructs $q_i \ge 1$ and
   $b_i = h q_i + \varepsilon_i$ recursively via Weyl equidistribution (`infinite_fract_mem_Ioo`)
   so that $\{q_i \theta\} \in I_i$ and $b_{i+1} > (2h - 1) b_i$ (`\eqref{eq1}`,
   `bSeq_lacunary`), yielding infinite visitation of every open subinterval
   $(a, b) \subseteq (0, 1)$ for each residue parity $\varepsilon \in \{0, 1\}$ (`\eqref{eq2}`,
   `infinite_qSeq_fract_mem_Ioo`).
3. **Sets $B$, $B_0$, $B_1$, $C_0$, $C$, $A$ and asymptotic density (`\eqref{eq3}`)**: defines
   $B = \{b_i\}$, $B_\varepsilon = \{x \in B : x \equiv \varepsilon \pmod h\}$,
   $C_0 = \{h m : \{m \theta\} < h \alpha\}$, $C = C_0 \setminus B_0$, and $A = B \cup C$,
   proving $B \cap C = \emptyset$ (`disjoint_BSet_CSet`) and $d(C) = d(A) = \alpha$
   (`hasAsymptoticDensity_CSet`, `hasAsymptoticDensity_ASet`).
4. **Unbounded disjoint representation multiplicity (`\eqref{eq4}`–`\eqref{eq7}`)**: proves
   $r(n) \to \infty$ as $n \to \infty$ (`tendsto_disjointRepCount`) by assembling $M + 1$
   pairwise disjoint $(h - 1)$-element blocks $T_{e, k, j} \subseteq B$ in each residue class
   $e \in \{0, \ldots, h - 1\}$ and fractional-part bucket $k \in \{0, \ldots, K - 1\}$, and
   using the $B_h$-property of $B$ to show at most one remainder $c_j = n - s_{e, k, j} \in C_0$
   can lie in $B_0$.

## Main declarations

* `Papers.arxiv_2609_08706.RatInterval`, `Papers.arxiv_2609_08706.intervalEpsSeq`,
  `Papers.arxiv_2609_08706.infinite_intervalEpsSeq_eq`.
* `Papers.arxiv_2609_08706.qSeq`, `Papers.arxiv_2609_08706.bSeq`,
  `Papers.arxiv_2609_08706.one_le_qSeq`, `Papers.arxiv_2609_08706.bSeq_eq`,
  `Papers.arxiv_2609_08706.qSeq_fract_mem_Ioo`, `Papers.arxiv_2609_08706.bSeq_lacunary`.
* `Papers.arxiv_2609_08706.BSet`, `Papers.arxiv_2609_08706.BPart0`,
  `Papers.arxiv_2609_08706.BPart1`, `Papers.arxiv_2609_08706.C0Set`,
  `Papers.arxiv_2609_08706.CSet`, `Papers.arxiv_2609_08706.ASet`.
* `Papers.arxiv_2609_08706.bSeq_pos`, `Papers.arxiv_2609_08706.bSeq_strictMono`,
  `Papers.arxiv_2609_08706.bSeq_lacunary_2h_sub_2`, `Papers.arxiv_2609_08706.bSeq_mod_eq`,
  `Papers.arxiv_2609_08706.bSeq_injective`, `Papers.arxiv_2609_08706.disjoint_BSet_CSet`,
  `Papers.arxiv_2609_08706.infinite_qSeq_fract_mem_Ioo`.
* `Papers.arxiv_2609_08706.hasAsymptoticDensity_CSet`,
  `Papers.arxiv_2609_08706.hasAsymptoticDensity_ASet`,
  `Papers.arxiv_2609_08706.tendsto_disjointRepCount`.

## Source correspondence

Corresponds to Section 2 (`lines 183–333`, `\eqref{eq1}`–`\eqref{eq7}`) of
`Chenyang20260908.tex` (`arXiv:2609.08706`).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2609_08706

/-! ### 1. Enumeration of $\mathcal{I} \times \{0, 1\}$ with infinitely many occurrences -/

section IntervalEnumeration

/-- Rational open subintervals $(a, b) \subseteq (0, 1)$ with endpoints
$a, b \in \mathbb{Q} \cap [0, 1]$ and $a < b$. -/
abbrev RatInterval : Type :=
  {p : ℚ × ℚ // 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1}

/-- Sequence in `RatInterval × Fin 2` in which every pair `(I, ε)` occurs infinitely often
(at every Cantor-paired index `Nat.pair (Encodable.encode (I, ε)) m`). -/
def intervalEpsSeq (i : ℕ) : RatInterval × Fin 2 :=
  (Encodable.decode₂ (RatInterval × Fin 2) (Nat.unpair i).1).getD
    ⟨⟨(0, 1), by norm_num⟩, 0⟩

/-- Every rational subinterval `I : RatInterval` and residue parity `ε : Fin 2` occur at
infinitely many indices of `intervalEpsSeq`. -/
theorem infinite_intervalEpsSeq_eq (I : RatInterval) (ε : Fin 2) :
    {i : ℕ | intervalEpsSeq i = (I, ε)}.Infinite := by
  let x : RatInterval × Fin 2 := (I, ε)
  let f : ℕ → ℕ := fun m ↦ Nat.pair (Encodable.encode x) m
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ h
    have hu := congrArg (fun k ↦ (Nat.unpair k).2) h
    simpa [f] using hu
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨m, rfl⟩
  change (Encodable.decode₂ (RatInterval × Fin 2) (Nat.unpair (f m)).1).getD _ = (I, ε)
  rw [Nat.unpair_pair, Encodable.decode₂_encode]
  rfl

end IntervalEnumeration

/-! ### 2. Recursive construction of `(qSeq, bSeq)` and properties `\eqref{eq1}`–`\eqref{eq2}` -/

section SequenceDefinition

private lemma exists_next_q {h : ℕ} (hh : 1 ≤ h) {θ : ℝ} (hθ : Irrational θ)
    (i prevB : ℕ) :
    ∃ q : ℕ, (1 ≤ q ∧ Int.fract ((q : ℝ) * θ) ∈
        Set.Ioo ((intervalEpsSeq i).1.1.1 : ℝ) ((intervalEpsSeq i).1.1.2 : ℝ)) ∧
      (2 * h - 1) * prevB < h * q + ((intervalEpsSeq i).2 : ℕ) := by
  let I := (intervalEpsSeq i).1
  have hinf : {q : ℕ | 1 ≤ q ∧
      Int.fract ((q : ℝ) * θ) ∈ Set.Ioo (I.1.1 : ℝ) (I.1.2 : ℝ)}.Infinite :=
    infinite_fract_mem_Ioo hθ (by exact_mod_cast I.2.1)
      (by exact_mod_cast I.2.2.1) (by exact_mod_cast I.2.2.2)
  obtain ⟨q, hqS, hqgt⟩ := hinf.exists_notMem_finset (Finset.Iic ((2 * h - 1) * prevB))
  rw [Finset.mem_Iic, not_le] at hqgt
  refine ⟨q, hqS, ?_⟩
  have h1 : q ≤ h * q := Nat.le_mul_of_pos_left q hh
  omega

/-- Auxiliary selection of the next `q_i` exceeding `(2 * h - 1) * prevB / h` with fractional part
in `(intervalEpsSeq i).1`. -/
private noncomputable def chooseNextQ (h : ℕ) (θ : ℝ) (i prevB : ℕ) : ℕ :=
  @dite ℕ (Irrational θ ∧ 1 ≤ h) (Classical.propDecidable _)
    (fun hcond ↦ Classical.choose (exists_next_q hcond.2 hcond.1 i prevB))
    (fun _ ↦ 1)

private lemma one_le_chooseNextQ (h : ℕ) (θ : ℝ) (i prevB : ℕ) :
    1 ≤ chooseNextQ h θ i prevB := by
  dsimp only [chooseNextQ]
  split_ifs with hcond
  · exact (Classical.choose_spec (exists_next_q hcond.2 hcond.1 i prevB)).1.1
  · exact le_rfl

private lemma chooseNextQ_fract_mem_Ioo {h : ℕ} (hh : 1 ≤ h) {θ : ℝ} (hθ : Irrational θ)
    (i prevB : ℕ) :
    Int.fract ((chooseNextQ h θ i prevB : ℝ) * θ) ∈
      Set.Ioo ((intervalEpsSeq i).1.1.1 : ℝ) ((intervalEpsSeq i).1.1.2 : ℝ) := by
  dsimp only [chooseNextQ]
  split_ifs with hcond
  · exact (Classical.choose_spec (exists_next_q hcond.2 hcond.1 i prevB)).1.2
  · exact absurd ⟨hθ, hh⟩ hcond

private lemma chooseNextQ_gt {h : ℕ} (hh : 1 ≤ h) {θ : ℝ} (hθ : Irrational θ)
    (i prevB : ℕ) :
    (2 * h - 1) * prevB < h * chooseNextQ h θ i prevB + ((intervalEpsSeq i).2 : ℕ) := by
  dsimp only [chooseNextQ]
  split_ifs with hcond
  · exact (Classical.choose_spec (exists_next_q hcond.2 hcond.1 i prevB)).2
  · exact absurd ⟨hθ, hh⟩ hcond

attribute [local irreducible] chooseNextQ

/-- Auxiliary recursive pair `(qSeq h θ i, bSeq h θ i)`. -/
private noncomputable def qbPair (h : ℕ) (θ : ℝ) (i : ℕ) : ℕ × ℕ :=
  Nat.rec
    (⟨chooseNextQ h θ 0 0, h * chooseNextQ h θ 0 0 + ((intervalEpsSeq 0).2 : ℕ)⟩)
    (fun j prev ↦
      ⟨chooseNextQ h θ (j + 1) prev.2,
        h * chooseNextQ h θ (j + 1) prev.2 + ((intervalEpsSeq (j + 1)).2 : ℕ)⟩)
    i

/-- The auxiliary sequence $q_i \ge 1$ in the recursive construction of $B$. -/
noncomputable def qSeq (h : ℕ) (θ : ℝ) (i : ℕ) : ℕ :=
  (qbPair h θ i).1

/-- The sequence $b_i = h q_i + \varepsilon_i$ generating the lacunary set $B$. -/
noncomputable def bSeq (h : ℕ) (θ : ℝ) (i : ℕ) : ℕ :=
  (qbPair h θ i).2

/-- Every term of `qSeq` is positive (`1 ≤ qSeq h θ i`). -/
theorem one_le_qSeq (h : ℕ) (θ : ℝ) (i : ℕ) : 1 ≤ qSeq h θ i := by
  cases i with
  | zero => exact one_le_chooseNextQ h θ 0 0
  | succ i => exact one_le_chooseNextQ h θ (i + 1) (qbPair h θ i).2

/-- Recurrence relation `bSeq h θ i = h * qSeq h θ i + ((intervalEpsSeq i).2 : ℕ)`. -/
theorem bSeq_eq (h : ℕ) (θ : ℝ) (i : ℕ) :
    bSeq h θ i = h * qSeq h θ i + ((intervalEpsSeq i).2 : ℕ) := by
  cases i <;> rfl

/-- Fractional-part containment for `qSeq h θ i` inside `(intervalEpsSeq i).1`. -/
theorem qSeq_fract_mem_Ioo {h : ℕ} (hh : 1 ≤ h) {θ : ℝ} (hθ : Irrational θ) (i : ℕ) :
    Int.fract ((qSeq h θ i : ℝ) * θ) ∈
      Set.Ioo ((intervalEpsSeq i).1.1.1 : ℝ) ((intervalEpsSeq i).1.1.2 : ℝ) := by
  cases i with
  | zero => exact chooseNextQ_fract_mem_Ioo hh hθ 0 0
  | succ i => exact chooseNextQ_fract_mem_Ioo hh hθ (i + 1) (qbPair h θ i).2

/-- Lacunary growth condition `(2 * h - 1) * bSeq h θ i < bSeq h θ (i + 1)`. -/
theorem bSeq_lacunary {h : ℕ} (hh : 1 ≤ h) {θ : ℝ} (hθ : Irrational θ) (i : ℕ) :
    (2 * h - 1) * bSeq h θ i < bSeq h θ (i + 1) :=
  chooseNextQ_gt hh hθ (i + 1) (qbPair h θ i).2

/-- Lower bound `h ≤ bSeq h θ i`. -/
theorem bSeq_pos (h : ℕ) (θ : ℝ) (i : ℕ) : h ≤ bSeq h θ i := by
  rw [bSeq_eq]
  have h1 : h ≤ h * qSeq h θ i := Nat.le_mul_of_pos_right h (one_le_qSeq h θ i)
  omega

/-- Strict monotonicity of `bSeq h θ` for `3 ≤ h` and irrational `θ`. -/
theorem bSeq_strictMono {h : ℕ} (hh : 3 ≤ h) {θ : ℝ} (hθ : Irrational θ) :
    StrictMono (bSeq h θ) :=
  strictMono_of_lacunary (k := 2 * h - 1) (by omega)
    (le_trans (by omega) (bSeq_pos h θ 0))
    (bSeq_lacunary (by omega) hθ)

/-- Injectivity of `bSeq h θ` for `3 ≤ h` and irrational `θ`. -/
theorem bSeq_injective {h : ℕ} (hh : 3 ≤ h) {θ : ℝ} (hθ : Irrational θ) :
    Function.Injective (bSeq h θ) :=
  (bSeq_strictMono hh hθ).injective

/-- Weakened lacunary growth `(2 * h - 2) * bSeq h θ i < bSeq h θ (i + 1)` for `3 ≤ h`. -/
theorem bSeq_lacunary_2h_sub_2 {h : ℕ} (hh : 3 ≤ h) {θ : ℝ} (hθ : Irrational θ) (i : ℕ) :
    (2 * h - 2) * bSeq h θ i < bSeq h θ (i + 1) := by
  have hpos : 0 < bSeq h θ i := lt_of_lt_of_le (by omega) (bSeq_pos h θ i)
  have hmul : (2 * h - 2) * bSeq h θ i < (2 * h - 1) * bSeq h θ i :=
    Nat.mul_lt_mul_of_pos_right (by omega) hpos
  exact lt_trans hmul (bSeq_lacunary (by omega) hθ i)

/-- Residue modulo `h` of `bSeq h θ i` equals `((intervalEpsSeq i).2 : ℕ)` whenever `3 ≤ h`. -/
theorem bSeq_mod_eq {h : ℕ} (hh : 3 ≤ h) (θ : ℝ) (i : ℕ) :
    bSeq h θ i % h = ((intervalEpsSeq i).2 : ℕ) := by
  rw [bSeq_eq, Nat.mul_add_mod_self_left]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (intervalEpsSeq i).2.2 (by omega))

/-- For each residue parity `ε : Fin 2` and every nonempty open subinterval `(a, b) ⊆ (0, 1)`,
infinitely many indices `i` have `(intervalEpsSeq i).2 = ε` and `{q_i θ} ∈ (a, b)`. -/
theorem infinite_qSeq_fract_mem_Ioo {h : ℕ} (hh : 3 ≤ h) {θ : ℝ} (hθ : Irrational θ)
    (ε : Fin 2) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Set.Infinite
      {i : ℕ | (intervalEpsSeq i).2 = ε ∧ Int.fract ((qSeq h θ i : ℝ) * θ) ∈ Set.Ioo a b} := by
  obtain ⟨r₁, har₁, hr₁b⟩ := exists_rat_btwn hab
  obtain ⟨r₂, hr₁r₂, hr₂b⟩ := exists_rat_btwn hr₁b
  have hr₁_nonneg : (0 : ℚ) ≤ r₁ := Rat.cast_nonneg.mp (ha.trans har₁.le)
  have hr₁_lt_r₂ : r₁ < r₂ := Rat.cast_lt.mp hr₁r₂
  have hr₂_le_one : r₂ ≤ (1 : ℚ) := Rat.cast_le.mp (by exact_mod_cast (hr₂b.le.trans hb))
  let I : RatInterval := ⟨(r₁, r₂), ⟨hr₁_nonneg, hr₁_lt_r₂, hr₂_le_one⟩⟩
  refine (infinite_intervalEpsSeq_eq I ε).mono fun i hi ↦ ?_
  rw [Set.mem_ofPred_eq] at hi ⊢
  have hmem := qSeq_fract_mem_Ioo (by omega : 1 ≤ h) hθ i
  rw [hi] at hmem
  exact ⟨congrArg Prod.snd hi, ⟨har₁.trans hmem.1, hmem.2.trans hr₂b⟩⟩

end SequenceDefinition

/-! ### 3. Sets $B, B_0, B_1, C_0, C, A$ and asymptotic density `\eqref{eq3}` -/

section ConstructedSets

/-- The thin lacunary set $B = \mathrm{range}(b)$. -/
@[expose] noncomputable def BSet (h : ℕ) (θ : ℝ) : Set ℕ :=
  Set.range (bSeq h θ)

/-- Definitional unfolding of `BSet`. -/
theorem BSet_def (h : ℕ) (θ : ℝ) : BSet h θ = Set.range (bSeq h θ) := rfl

/-- Membership characterization for `BSet`. -/
@[simp]
theorem mem_BSet_iff {h : ℕ} {θ : ℝ} {x : ℕ} :
    x ∈ BSet h θ ↔ ∃ i : ℕ, bSeq h θ i = x :=
  Iff.rfl

/-- Every term `bSeq h θ i` belongs to `BSet h θ`. -/
theorem bSeq_mem_BSet (h : ℕ) (θ : ℝ) (i : ℕ) : bSeq h θ i ∈ BSet h θ :=
  ⟨i, rfl⟩

/-- The residue-$0$ part $B_0 = \{x \in B : x \equiv 0 \pmod h\}$. -/
@[expose] noncomputable def BPart0 (h : ℕ) (θ : ℝ) : Set ℕ :=
  {x ∈ BSet h θ | x % h = 0}

/-- Definitional unfolding of `BPart0`. -/
theorem BPart0_def (h : ℕ) (θ : ℝ) : BPart0 h θ = {x ∈ BSet h θ | x % h = 0} := rfl

/-- Membership characterization for `BPart0`. -/
@[simp]
theorem mem_BPart0_iff {h : ℕ} {θ : ℝ} {x : ℕ} :
    x ∈ BPart0 h θ ↔ x ∈ BSet h θ ∧ x % h = 0 :=
  Iff.rfl

/-- The residue-$1$ part $B_1 = \{x \in B : x \equiv 1 \pmod h\}$. -/
@[expose] noncomputable def BPart1 (h : ℕ) (θ : ℝ) : Set ℕ :=
  {x ∈ BSet h θ | x % h = 1}

/-- Definitional unfolding of `BPart1`. -/
theorem BPart1_def (h : ℕ) (θ : ℝ) : BPart1 h θ = {x ∈ BSet h θ | x % h = 1} := rfl

/-- Membership characterization for `BPart1`. -/
@[simp]
theorem mem_BPart1_iff {h : ℕ} {θ : ℝ} {x : ℕ} :
    x ∈ BPart1 h θ ↔ x ∈ BSet h θ ∧ x % h = 1 :=
  Iff.rfl

/-- The initial reservoir $C_0 = \{h m : m \in \mathbb{N},\ \{m \theta\} < h \alpha\}$. -/
@[expose] def C0Set (h : ℕ) (θ α : ℝ) : Set ℕ :=
  {n : ℕ | ∃ m : ℕ, n = h * m ∧ Int.fract ((m : ℝ) * θ) < (h : ℝ) * α}

/-- Definitional unfolding of `C0Set`. -/
theorem C0Set_def (h : ℕ) (θ α : ℝ) :
    C0Set h θ α = {n : ℕ | ∃ m : ℕ, n = h * m ∧ Int.fract ((m : ℝ) * θ) < (h : ℝ) * α} :=
  rfl

/-- Membership characterization for `C0Set`. -/
@[simp]
theorem mem_C0Set_iff {h : ℕ} {θ α : ℝ} {n : ℕ} :
    n ∈ C0Set h θ α ↔ ∃ m : ℕ, n = h * m ∧ Int.fract ((m : ℝ) * θ) < (h : ℝ) * α :=
  Iff.rfl

/-- The pruned reservoir $C = C_0 \setminus B_0$. -/
@[expose] noncomputable def CSet (h : ℕ) (θ α : ℝ) : Set ℕ :=
  C0Set h θ α \ BPart0 h θ

/-- Definitional unfolding of `CSet`. -/
theorem CSet_def (h : ℕ) (θ α : ℝ) : CSet h θ α = C0Set h θ α \ BPart0 h θ := rfl

/-- Membership characterization for `CSet`. -/
@[simp]
theorem mem_CSet_iff {h : ℕ} {θ α : ℝ} {n : ℕ} :
    n ∈ CSet h θ α ↔ n ∈ C0Set h θ α ∧ n ∉ BPart0 h θ :=
  Iff.rfl

/-- The target asymptotic basis $A = B \cup C$. -/
@[expose] noncomputable def ASet (h : ℕ) (θ α : ℝ) : Set ℕ :=
  BSet h θ ∪ CSet h θ α

/-- Definitional unfolding of `ASet`. -/
theorem ASet_def (h : ℕ) (θ α : ℝ) : ASet h θ α = BSet h θ ∪ CSet h θ α := rfl

/-- Membership characterization for `ASet`. -/
@[simp]
theorem mem_ASet_iff {h : ℕ} {θ α : ℝ} {n : ℕ} :
    n ∈ ASet h θ α ↔ n ∈ BSet h θ ∨ n ∈ CSet h θ α :=
  Iff.rfl

/-- Disjointness of `BSet h θ` and `CSet h θ α`. -/
theorem disjoint_BSet_CSet (h : ℕ) (θ α : ℝ) :
    Disjoint (BSet h θ) (CSet h θ α) := by
  rw [Set.disjoint_left]
  rintro x hxB ⟨⟨m, rfl, _⟩, hxnotB0⟩
  exact hxnotB0 ⟨hxB, Nat.mul_mod_right h m⟩

private lemma hasAsymptoticDensity_zero_of_subset {S T : Set ℕ}
    (hT : ProbabilityTheory.HasAsymptoticDensity T 0) (hST : S ⊆ T) :
    ProbabilityTheory.HasAsymptoticDensity S 0 := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff] at hT ⊢
  exact squeeze_zero (ProbabilityTheory.natInitialDensity_nonneg S)
    (ProbabilityTheory.natInitialDensity_mono_set hST) hT

/-- Asymptotic density $d(C) = \alpha$ for $3 \le h$, irrational $\theta$, and
$0 < \alpha < 1 / h$. -/
theorem hasAsymptoticDensity_CSet {h : ℕ} (hh : 3 ≤ h) {θ : ℝ} (hθ : Irrational θ)
    {α : ℝ} (hα0 : 0 < α) (hαh : α < 1 / (h : ℝ)) :
    ProbabilityTheory.HasAsymptoticDensity (CSet h θ α) α := by
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ0 : 0 < (h : ℝ) * α := mul_pos hhpos hα0
  have hρ1 : (h : ℝ) * α < 1 := (lt_div_iff₀' hhpos).mp hαh
  have hC0_raw := hasAsymptoticDensity_mul_fract_lt (by omega : 1 ≤ h) hθ hρ0 hρ1
  have hdiv : ((h : ℝ) * α) / (h : ℝ) = α := mul_div_cancel_left₀ α hhpos.ne'
  have hC0 : ProbabilityTheory.HasAsymptoticDensity (C0Set h θ α) α := by
    simpa [C0Set, hdiv] using hC0_raw
  have hB : ProbabilityTheory.HasAsymptoticDensity (BSet h θ) 0 :=
    hasAsymptoticDensity_zero_of_lacunary (le_trans (by omega) (bSeq_pos h θ 0))
      fun i ↦ lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2 * h - 1))
        (bSeq_lacunary (by omega) hθ i)
  have hsub : C0Set h θ α ∩ BPart0 h θ ⊆ BSet h θ := fun _ hx ↦ hx.2.1
  have hdiff_zero := hasAsymptoticDensity_zero_of_subset hB hsub
  have hunion : CSet h θ α ∪ (C0Set h θ α ∩ BPart0 h θ) = C0Set h θ α :=
    Set.sdiff_union_inter _ _
  have hdisj : Disjoint (CSet h θ α) (C0Set h θ α ∩ BPart0 h θ) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2 hx2.2
  rw [ProbabilityTheory.hasAsymptoticDensity_iff] at hC0 hdiff_zero ⊢
  have hadd : ∀ n : ℕ, ProbabilityTheory.natInitialDensity (CSet h θ α) n =
      ProbabilityTheory.natInitialDensity (C0Set h θ α) n -
        ProbabilityTheory.natInitialDensity (C0Set h θ α ∩ BPart0 h θ) n := by
    intro n
    have h1 := ProbabilityTheory.natInitialDensity_union_disjoint hdisj n
    rw [hunion] at h1
    linarith
  simpa using Filter.Tendsto.congr'
    (Eventually.of_forall fun n ↦ (hadd n).symm) (hC0.sub hdiff_zero)

/-- Asymptotic density $d(A) = \alpha$ for $A = B \cup C$. -/
theorem hasAsymptoticDensity_ASet {h : ℕ} (hh : 3 ≤ h) {θ : ℝ} (hθ : Irrational θ)
    {α : ℝ} (hα0 : 0 < α) (hαh : α < 1 / (h : ℝ)) :
    ProbabilityTheory.HasAsymptoticDensity (ASet h θ α) α := by
  have hB : ProbabilityTheory.HasAsymptoticDensity (BSet h θ) 0 :=
    hasAsymptoticDensity_zero_of_lacunary (le_trans (by omega) (bSeq_pos h θ 0))
      fun i ↦ lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2 * h - 1))
        (bSeq_lacunary (by omega) hθ i)
  have hC := hasAsymptoticDensity_CSet hh hθ hα0 hαh
  simpa [ASet] using hB.union_disjoint (disjoint_BSet_CSet h θ α) hC

end ConstructedSets

/-! ### 4. Unbounded disjoint representation multiplicity `\eqref{eq4}`–`\eqref{eq7}` -/

section DisjointRepresentations

private lemma exists_injective_pick {ι : Type*} [Finite ι] {S : ι → Set ℕ}
    (hS : ∀ p : ι, (S p).Infinite) :
    ∃ f : ι → ℕ, Function.Injective f ∧ ∀ p : ι, f p ∈ S p := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let g : ℕ → ℕ := Nat.rec 0 fun m prev ↦
    if hm : m < Fintype.card ι then
      Classical.choose ((hS (e ⟨m, hm⟩)).exists_notMem_finset (Finset.Iic prev))
    else
      prev + 1
  have hg_spec : ∀ (m : ℕ) (hm : m < Fintype.card ι),
      g (m + 1) ∈ S (e ⟨m, hm⟩) ∧ g m < g (m + 1) := by
    intro m hm
    dsimp only [g]
    split_ifs
    have hsp := Classical.choose_spec
      ((hS (e ⟨m, hm⟩)).exists_notMem_finset (Finset.Iic (g m)))
    rw [Finset.mem_Iic, not_le] at hsp
    exact hsp
  have hg_mono : ∀ {m₁ m₂ : ℕ}, m₁ < m₂ → m₂ ≤ Fintype.card ι → g m₁ < g m₂ := by
    intro m₁ m₂ hlt hle
    induction m₂ with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
      · exact lt_trans (ih hlt' (by omega)) (hg_spec m (by omega)).2
      · exact (hg_spec m₁ (by omega)).2
  refine ⟨fun p ↦ g ((e.symm p).1 + 1), ?_, fun p ↦ ?_⟩
  · intro p₁ p₂ h
    have h1 : (e.symm p₁).1 + 1 = (e.symm p₂).1 + 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hg_mono hlt (by omega)).ne h
      · exact (hg_mono hgt (by omega)).ne h.symm
    exact e.symm.injective (Fin.ext (by omega))
  · simpa using (hg_spec (e.symm p).1 (e.symm p).2).1

private lemma sum_fin_ite_lt (n e : ℕ) (hen : e ≤ n) :
    (∑ r : Fin n, if r.1 < e then (1 : ℕ) else 0) = e := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  suffices h : (Finset.univ.filter (fun r : Fin n ↦ r.1 < e)).card = (Finset.range e).card by
    simpa using h
  refine Finset.card_bij (fun (r : Fin n) _ ↦ r.1) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact Finset.mem_range.mpr hr
  · intro r₁ _ r₂ _ h
    exact Fin.ext h
  · intro m hm
    rw [Finset.mem_range] at hm
    exact ⟨⟨m, lt_of_lt_of_le hm hen⟩, by simp [hm], rfl⟩

private lemma fract_sub_le_of_bucket {x y : ℝ} {K : ℕ} (hK : 1 ≤ K) (h2K1 : 2 / (K : ℝ) < 1)
    (hx0 : 0 ≤ x) (hy1 : y < 1)
    (hbucket : (1 / (K : ℝ) ≤ x ∧
        ∃ k : Fin K, (k.1 : ℝ) / (K : ℝ) < y ∧ y < ((k.1 + 1 : ℕ) : ℝ) / (K : ℝ) ∧
          ((k.1 + 1 : ℕ) : ℝ) / (K : ℝ) ≤ x ∧ x < ((k.1 + 2 : ℕ) : ℝ) / (K : ℝ)) ∨
      (x < 1 / (K : ℝ) ∧ ((K - 1 : ℕ) : ℝ) / (K : ℝ) < y)) :
    Int.fract (x - y) < 2 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases hbucket with ⟨_, k, hyk0, hyk1, hxk1, hxk2⟩ | ⟨hxsmall, hybig⟩
  · have hpos : 0 ≤ x - y := by linarith
    have hlt2 : x - y < 2 / (K : ℝ) := by
      have h1 : ((k.1 + 2 : ℕ) : ℝ) / (K : ℝ) - (k.1 : ℝ) / (K : ℝ) = 2 / (K : ℝ) := by
        push_cast; ring
      linarith
    have hlt1 : x - y < 1 := by linarith
    rw [Int.fract_eq_self.mpr ⟨hpos, hlt1⟩]
    exact hlt2
  · have heq : x - y = ((-1 : ℤ) : ℝ) + (x - y + 1) := by push_cast; ring
    have hpos : 0 ≤ x - y + 1 := by linarith
    have hlt2 : x - y + 1 < 2 / (K : ℝ) := by
      have hK1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by simp [Nat.cast_sub hK]
      rw [hK1] at hybig
      have h1 : 1 / (K : ℝ) - ((K : ℝ) - 1) / (K : ℝ) + 1 = 2 / (K : ℝ) := by
        field_simp [hKpos.ne']
        ring
      linarith
    have hlt1 : x - y + 1 < 1 := by linarith
    rw [heq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hpos, hlt1⟩]
    exact hlt2

/-- Unbounded growth of pairwise disjoint representations `disjointRepCount h B C n → ∞` as
`n → ∞` (`\eqref{eq7}`). -/
theorem tendsto_disjointRepCount {h : ℕ} (hh : 3 ≤ h) {θ : ℝ} (hθ : Irrational θ)
    {α : ℝ} (hα0 : 0 < α) (hαh : α < 1 / (h : ℝ)) :
    Filter.Tendsto (disjointRepCount h (BSet h θ) (CSet h θ α)) Filter.atTop Filter.atTop := by
  classical
  rw [Filter.tendsto_atTop_atTop]
  intro M
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ0 : 0 < (h : ℝ) * α := mul_pos hhpos hα0
  have hρ1 : (h : ℝ) * α < 1 := (lt_div_iff₀' hhpos).mp hαh
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 / ((h : ℝ) * α))
  let K : ℕ := max K₀ 1
  have hK1 : 1 ≤ K := le_max_right K₀ 1
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2K : 2 / (K : ℝ) < (h : ℝ) * α := by
    have hle : (K₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_max_left K₀ 1)
    exact (div_lt_comm₀ hρ0 hKpos).mp (hK₀.trans_le hle)
  have h2K1 : 2 / (K : ℝ) < 1 := h2K.trans hρ1
  have hh1_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) * (K : ℝ) := mul_pos hh1_pos hKpos
  let Idx := (Fin h × Fin K × Fin (M + 1)) × Fin (h - 1)
  have hex_pick : ∀ p : Idx,
      {i : ℕ | (intervalEpsSeq i).2 = (if p.2.1 < p.1.1.1 then (1 : Fin 2) else 0) ∧
        Int.fract ((qSeq h θ i : ℝ) * θ) ∈
          Set.Ioo ((p.1.2.1.1 : ℝ) / (((h - 1 : ℕ) : ℝ) * (K : ℝ)))
            (((p.1.2.1.1 + 1 : ℕ) : ℝ) / (((h - 1 : ℕ) : ℝ) * (K : ℝ)))}.Infinite := by
    rintro ⟨⟨e, k, j⟩, r⟩
    refine infinite_qSeq_fract_mem_Ioo hh hθ _ (by positivity) ?_ ?_
    · refine div_lt_div_of_pos_right ?_ hden_pos
      exact_mod_cast Nat.lt_succ_self k.1
    · rw [div_le_one hden_pos]
      have hk1 : ((k.1 + 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt k.2)
      have hh1_ge : (1 : ℝ) ≤ ((h - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
      nlinarith
  obtain ⟨idx, hidx_inj, hidx_spec⟩ := exists_injective_pick hex_pick
  let U := Fin h × Fin K × Fin (M + 1)
  let T : U → Finset ℕ := fun u ↦ Finset.univ.image fun r : Fin (h - 1) ↦ bSeq h θ (idx (u, r))
  have hT_card : ∀ u : U, (T u).card = h - 1 := by
    intro u
    rw [Finset.card_image_of_injective]
    · simp
    · intro r₁ r₂ hr
      exact congrArg Prod.snd (hidx_inj ((bSeq_injective hh hθ) hr))
  have hT_sub : ∀ u : U, (T u : Set ℕ) ⊆ BSet h θ := by
    rintro u _ hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨r, _, rfl⟩ := hx
    exact ⟨idx (u, r), rfl⟩
  have hT_disj : ∀ {u₁ u₂ : U}, u₁ ≠ u₂ → Disjoint (T u₁) (T u₂) := by
    intro u₁ u₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_image] at hx₁ hx₂
    obtain ⟨r₁, _, rfl⟩ := hx₁
    obtain ⟨r₂, _, h2⟩ := hx₂
    exact hne (congrArg Prod.fst (hidx_inj ((bSeq_injective hh hθ) h2.symm)))
  let Q : U → ℕ := fun u ↦ ∑ r : Fin (h - 1), qSeq h θ (idx (u, r))
  let s : U → ℕ := fun u ↦ ∑ b ∈ T u, b
  have hs_eq : ∀ u : U, s u = h * Q u + u.1.1 := by
    intro u
    dsimp [s, T]
    rw [Finset.sum_image]
    · simp_rw [bSeq_eq h θ]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have heps : (∑ r : Fin (h - 1), ((intervalEpsSeq (idx (u, r))).2 : ℕ)) = u.1.1 := by
        have h1 : ∀ r : Fin (h - 1),
            ((intervalEpsSeq (idx (u, r))).2 : ℕ) = if r.1 < u.1.1 then 1 else 0 := by
          intro r
          rw [(hidx_spec (u, r)).1]
          split_ifs <;> rfl
        simp_rw [h1]
        exact sum_fin_ite_lt (h - 1) u.1.1 (by omega)
      rw [heps]
    · intro r₁ _ r₂ _ hr
      exact congrArg Prod.snd (hidx_inj ((bSeq_injective hh hθ) hr))
  have hQ_fract : ∀ u : U,
      Int.fract ((Q u : ℝ) * θ) ∈
        Set.Ioo ((u.2.1.1 : ℝ) / (K : ℝ)) (((u.2.1.1 + 1 : ℕ) : ℝ) / (K : ℝ)) := by
    intro u
    have hne_fin : (Finset.univ : Finset (Fin (h - 1))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let y : Fin (h - 1) → ℝ := fun r ↦ Int.fract ((qSeq h θ (idx (u, r)) : ℝ) * θ)
    let Y : ℝ := ∑ r : Fin (h - 1), y r
    have hY_lo : (u.2.1.1 : ℝ) / (K : ℝ) < Y := by
      have hlt : ∑ _r : Fin (h - 1), ((u.2.1.1 : ℝ) / (((h - 1 : ℕ) : ℝ) * (K : ℝ))) < Y :=
        Finset.sum_lt_sum_of_nonempty hne_fin fun r _ ↦ (hidx_spec (u, r)).2.1
      have hsum_c : (∑ _r : Fin (h - 1), ((u.2.1.1 : ℝ) / (((h - 1 : ℕ) : ℝ) * (K : ℝ)))) =
          (u.2.1.1 : ℝ) / (K : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hh1_pos.ne', hKpos.ne']
      linarith
    have hY_hi : Y < ((u.2.1.1 + 1 : ℕ) : ℝ) / (K : ℝ) := by
      have hlt : Y < ∑ _r : Fin (h - 1),
          (((u.2.1.1 + 1 : ℕ) : ℝ) / (((h - 1 : ℕ) : ℝ) * (K : ℝ))) :=
        Finset.sum_lt_sum_of_nonempty hne_fin fun r _ ↦ (hidx_spec (u, r)).2.2
      have hsum_c : (∑ _r : Fin (h - 1),
          (((u.2.1.1 + 1 : ℕ) : ℝ) / (((h - 1 : ℕ) : ℝ) * (K : ℝ)))) =
          ((u.2.1.1 + 1 : ℕ) : ℝ) / (K : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hh1_pos.ne', hKpos.ne']
      linarith
    have hY0 : 0 ≤ Y := le_trans (by positivity) hY_lo.le
    have hY1 : Y < 1 := lt_of_lt_of_le hY_hi
      ((div_le_one hKpos).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt u.2.1.2)))
    have hQ_eq : (Q u : ℝ) * θ =
        ((∑ r : Fin (h - 1), ⌊(qSeq h θ (idx (u, r)) : ℝ) * θ⌋ : ℤ) : ℝ) + Y := by
      dsimp [Q, Y, y]
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Int.fract, add_sub_cancel]
    rw [hQ_eq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hY0, hY1⟩]
    exact ⟨hY_lo, hY_hi⟩
  have hBk_sub : IsBkSequence (h - 1) (BSet h θ) :=
    isBkSequence_of_lacunary_of_le (by omega)
      (bSeq_strictMono hh hθ) (bSeq_lacunary (by omega) hθ)
  have hBk_full : IsBkSequence h (BSet h θ) :=
    isBkSequence_of_lacunary_of_le (by omega)
      (bSeq_strictMono hh hθ) (bSeq_lacunary (by omega) hθ)
  have hval_sum : ∀ u : U, (T u).val.sum = s u := by
    intro u
    simp [s]
  have hs_inj_j : ∀ (e : Fin h) (k : Fin K) {j₁ j₂ : Fin (M + 1)},
      s (e, k, j₁) = s (e, k, j₂) → j₁ = j₂ := by
    intro e k j₁ j₂ hseq
    by_contra hne
    have hune : (e, k, j₁) ≠ (e, k, j₂) :=
      fun h' ↦ hne (congrArg Prod.snd (congrArg Prod.snd h'))
    let m₁ : Sym ℕ (h - 1) := ⟨(T (e, k, j₁)).val, hT_card (e, k, j₁)⟩
    let m₂ : Sym ℕ (h - 1) := ⟨(T (e, k, j₂)).val, hT_card (e, k, j₂)⟩
    have hm12 : m₁ = m₂ := by
      have hcard : ({m₁, m₂} : Finset (Sym ℕ (h - 1))).card ≤ 1 := by
        refine hBk_sub (s (e, k, j₁)) {m₁, m₂} fun m hm ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact ⟨fun x hx ↦ hT_sub _ hx, hval_sum (e, k, j₁)⟩
        · exact ⟨fun x hx ↦ hT_sub _ hx, (hval_sum (e, k, j₂)).trans hseq.symm⟩
      by_contra hmne
      rw [Finset.card_pair hmne] at hcard
      omega
    have hTeq : T (e, k, j₁) = T (e, k, j₂) := Finset.val_inj.mp (congrArg Subtype.val hm12)
    have hnonempty : (T (e, k, j₁)).Nonempty := Finset.card_pos.mp (by rw [hT_card]; omega)
    obtain ⟨x, hx⟩ := hnonempty
    exact Finset.disjoint_left.mp (hT_disj hune) hx (hTeq ▸ hx)
  let S : ℕ := Finset.univ.sup s
  have hs_le_S : ∀ u : U, s u ≤ S := fun u ↦ Finset.le_sup (Finset.mem_univ u)
  refine ⟨2 * S + 1, fun n hn ↦ ?_⟩
  let L : ℕ := n / h
  let e : Fin h := ⟨n % h, Nat.mod_lt n (by omega)⟩
  have hn_eq : n = h * L + e.1 := (Nat.div_add_mod n h).symm
  let x : ℝ := Int.fract ((L : ℝ) * θ)
  have hx0 : 0 ≤ x := Int.fract_nonneg _
  have hx1 : x < 1 := Int.fract_lt_one _
  have hk_choice : ∃ k : Fin K, ∀ j : Fin (M + 1),
      Int.fract ((Q (e, k, j) : ℝ) * θ) < 1 ∧
        Int.fract (x - Int.fract ((Q (e, k, j) : ℝ) * θ)) < 2 / (K : ℝ) := by
    by_cases h1K : 1 / (K : ℝ) ≤ x
    · have hfl_ge : 1 ≤ ⌊x * (K : ℝ)⌋₊ :=
        Nat.le_floor (by simpa using (div_le_iff₀ hKpos).mp h1K)
      have hfl_lt : ⌊x * (K : ℝ)⌋₊ < K :=
        (Nat.floor_lt' (by omega)).mpr (by nlinarith)
      let k : Fin K := ⟨⌊x * (K : ℝ)⌋₊ - 1, by omega⟩
      have hk_succ : k.1 + 1 = ⌊x * (K : ℝ)⌋₊ := by dsimp [k]; omega
      refine ⟨k, fun j ↦ ?_⟩
      have hy := hQ_fract (e, k, j)
      refine ⟨Int.fract_lt_one _, fract_sub_le_of_bucket hK1 h2K1 hx0
        (Int.fract_lt_one _) (Or.inl ⟨h1K, k, hy.1, hy.2, ?_, ?_⟩)⟩
      · rw [hk_succ]
        exact (div_le_iff₀ hKpos).mpr (Nat.floor_le (by positivity))
      · have hk2 : k.1 + 2 = ⌊x * (K : ℝ)⌋₊ + 1 := by omega
        rw [hk2, lt_div_iff₀ hKpos]
        push_cast
        linarith [Nat.lt_floor_add_one (x * (K : ℝ))]
    · push Not at h1K
      let k : Fin K := ⟨K - 1, by omega⟩
      have hk_succ : k.1 + 1 = K := by dsimp [k]; omega
      refine ⟨k, fun j ↦ ?_⟩
      have hy := hQ_fract (e, k, j)
      refine ⟨Int.fract_lt_one _, fract_sub_le_of_bucket hK1 h2K1 hx0
        (Int.fract_lt_one _) (Or.inr ⟨h1K, hy.1⟩)⟩
  obtain ⟨k, hk_prop⟩ := hk_choice
  let c : Fin (M + 1) → ℕ := fun j ↦ n - s (e, k, j)
  have hc_gt_S : ∀ j : Fin (M + 1), S < c j := by
    intro j
    have := hs_le_S (e, k, j)
    dsimp [c]
    omega
  have hc_eq_mul : ∀ j : Fin (M + 1), Q (e, k, j) ≤ L ∧ c j = h * (L - Q (e, k, j)) := by
    intro j
    have h1 := hs_eq (e, k, j)
    dsimp only at h1
    have h2 := hc_gt_S j
    dsimp [c] at h2 ⊢
    have hmul_lt : h * Q (e, k, j) < h * L := by omega
    have hQL : Q (e, k, j) ≤ L := le_of_lt (Nat.lt_of_mul_lt_mul_left hmul_lt)
    refine ⟨hQL, ?_⟩
    zify [hQL, (by omega : s (e, k, j) ≤ n)] at h1 hn_eq ⊢
    linarith
  have hc_mem_C0 : ∀ j : Fin (M + 1), c j ∈ C0Set h θ α := by
    intro j
    obtain ⟨hQL, hceq⟩ := hc_eq_mul j
    refine ⟨L - Q (e, k, j), hceq, ?_⟩
    have hcast : (((L - Q (e, k, j) : ℕ) : ℝ) * θ) =
        ((⌊(L : ℝ) * θ⌋ - ⌊(Q (e, k, j) : ℝ) * θ⌋ : ℤ) : ℝ) +
          (x - Int.fract ((Q (e, k, j) : ℝ) * θ)) := by
      rw [Nat.cast_sub hQL]
      dsimp [x]
      push_cast
      rw [Int.fract, Int.fract]
      ring
    rw [hcast, Int.fract_intCast_add]
    exact (hk_prop j).2.trans h2K
  have hc_inj : Function.Injective c := by
    intro j₁ j₂ hceq
    have h1 := hs_le_S (e, k, j₁)
    have h2 := hs_le_S (e, k, j₂)
    dsimp [c] at hceq
    exact hs_inj_j e k (by omega)
  have hB0_subsing : {j : Fin (M + 1) | c j ∈ BPart0 h θ}.Subsingleton := by
    intro j₁ hj₁ j₂ hj₂
    by_contra hne
    let m₁ : Sym ℕ h := ⟨c j₁ ::ₘ (T (e, k, j₁)).val, by simp [hT_card]; omega⟩
    let m₂ : Sym ℕ h := ⟨c j₂ ::ₘ (T (e, k, j₂)).val, by simp [hT_card]; omega⟩
    have hsum₁ : (m₁ : Multiset ℕ).sum = n := by
      change (c j₁ ::ₘ (T (e, k, j₁)).val).sum = n
      rw [Multiset.sum_cons, hval_sum]
      have hle1 := hs_le_S (e, k, j₁)
      dsimp [c]
      omega
    have hsum₂ : (m₂ : Multiset ℕ).sum = n := by
      change (c j₂ ::ₘ (T (e, k, j₂)).val).sum = n
      rw [Multiset.sum_cons, hval_sum]
      have hle2 := hs_le_S (e, k, j₂)
      dsimp [c]
      omega
    have hm12 : m₁ = m₂ := by
      have hcard : ({m₁, m₂} : Finset (Sym ℕ h)).card ≤ 1 := by
        refine hBk_full n {m₁, m₂} fun m hm ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · refine ⟨fun z hz ↦ ?_, hsum₁⟩
          rw [Sym.mem_mk, Multiset.mem_cons] at hz
          rcases hz with rfl | hzT
          · exact hj₁.1
          · exact hT_sub _ hzT
        · refine ⟨fun z hz ↦ ?_, hsum₂⟩
          rw [Sym.mem_mk, Multiset.mem_cons] at hz
          rcases hz with rfl | hzT
          · exact hj₂.1
          · exact hT_sub _ hzT
      by_contra hmne
      rw [Finset.card_pair hmne] at hcard
      omega
    have hval : c j₁ ::ₘ (T (e, k, j₁)).val = c j₂ ::ₘ (T (e, k, j₂)).val :=
      congrArg Subtype.val hm12
    have hmem2 : c j₁ ∈ c j₂ ::ₘ (T (e, k, j₂)).val := by
      rw [← hval]
      exact Multiset.mem_cons_self _ _
    rcases Multiset.mem_cons.mp hmem2 with hceq | hxT
    · exact hne (hc_inj hceq)
    · have hle_s : c j₁ ≤ s (e, k, j₂) :=
        Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hxT
      have := hc_gt_S j₁
      have := hs_le_S (e, k, j₂)
      omega
  let J : Finset (Fin (M + 1)) := Finset.univ.filter fun j : Fin (M + 1) ↦ c j ∉ BPart0 h θ
  have hJ_card : M ≤ J.card := by
    let Jc := Finset.univ.filter fun j : Fin (M + 1) ↦ c j ∈ BPart0 h θ
    have hJc_card : Jc.card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦
      hB0_subsing (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
    have hsum_card : Jc.card + J.card = M + 1 := by
      simpa [Jc, J] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (M + 1))))
          (p := fun j : Fin (M + 1) ↦ c j ∈ BPart0 h θ)
    omega
  let ℱ : Finset (Finset ℕ × ℕ) := J.image fun j : Fin (M + 1) ↦ (T (e, k, j), c j)
  have hℱ_card : ℱ.card = J.card := by
    refine Finset.card_image_of_injective J fun j₁ j₂ hp ↦ ?_
    exact hc_inj (congrArg Prod.snd hp)
  have hℱ_rep : IsDisjointRepFamily h (BSet h θ) (CSet h θ α) n ℱ := by
    refine ⟨?_, ?_⟩
    · intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨j, hjJ, rfl⟩ := hp
      have hjnot : c j ∉ BPart0 h θ := (Finset.mem_filter.mp hjJ).2
      have hle := hs_le_S (e, k, j)
      refine ⟨hT_sub _, hT_card _, ⟨hc_mem_C0 j, hjnot⟩, ?_⟩
      change s (e, k, j) + (n - s (e, k, j)) = n
      omega
    · intro p₁ hp₁ p₂ hp₂ hpne
      rw [Finset.mem_coe, Finset.mem_image] at hp₁ hp₂
      obtain ⟨j₁, _, rfl⟩ := hp₁
      obtain ⟨j₂, _, rfl⟩ := hp₂
      have hjne : j₁ ≠ j₂ := fun h' ↦ hpne (by rw [h'])
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      rcases Finset.mem_insert.mp hz₁ with rfl | hz₁T <;>
        rcases Finset.mem_insert.mp hz₂ with hceq | hz₂T
      · exact hjne (hc_inj hceq)
      · have hle_s : c j₁ ≤ s (e, k, j₂) :=
          Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hz₂T
        linarith [hc_gt_S j₁, hs_le_S (e, k, j₂)]
      · rw [hceq] at hz₁T
        have hle_s : c j₂ ≤ s (e, k, j₁) :=
          Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hz₁T
        linarith [hc_gt_S j₂, hs_le_S (e, k, j₁)]
      · have hune : (e, k, j₁) ≠ (e, k, j₂) :=
          fun h' ↦ hjne (congrArg Prod.snd (congrArg Prod.snd h'))
        exact Finset.disjoint_left.mp (hT_disj hune) hz₁T hz₂T
  exact hJ_card.trans (hℱ_card ▸ hℱ_rep.card_le_disjointRepCount)

end DisjointRepresentations

end Papers.arxiv_2609_08706

end
