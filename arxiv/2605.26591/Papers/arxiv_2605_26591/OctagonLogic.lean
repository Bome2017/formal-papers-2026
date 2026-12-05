module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay D'Silva, Alessandra Palmigiano,
   Apostolos Tzimoulis, Caterina Urban, "A proof-theoretic approach to abstract interpretation",
   arXiv:2605.26591 (v1), https://arxiv.org/abs/2605.26591. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.HorizontalSum
public import PaperLib.Order.Lattice.InvolutionLattice
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Order.Irreducible
public import Papers.arxiv_2605_26591.LogicGeneration

/-!
# On the Logic of Octagons

This module formalizes Section 4 of *A proof-theoretic approach to abstract interpretation*
(`arXiv:2605.26591v1`). It formalizes the octagon half-plane abstraction `± x ± y ≥ c` on `ℤ × ℤ`
with coefficient signs in `ℤˣ`, proves that concretization preserves negation
(`ℤ² \ γ(± x ± y ≥ c) = γ(∓ x ∓ y ≥ -c + 1)`) while failing to preserve conjunction, disjunction,
or implication, uses the canonical 4-element `DeMorganDiamond` countermodel from
`PaperLib.Order.Lattice.InvolutionLattice` to show that pure negation logic admits fixed-point
models, formalizes meta-conjunction/meta-disjunction sequents (including
`x + y ≥ 1, -x - y ≥ 0 ⊢ ff` and refutation of `DeMorganDiamond`), establishes meet- and
join-irreducibility of every non-extremal element, proves the general spindle decomposition and
order-isomorphism with `HorizontalSum`, constructs the equator-fixing involution, and instantiates
Section 2's generated logic `L_A` on `OctagonPred`.

## Main declarations

* `Papers.«arxiv-2605.26591».OctagonPred`: octagon half-plane predicates `⊥`, `⊤`, and
  `sx * x + sy * y ≥ c` (`sx, sy ∈ ℤˣ`, `c ∈ ℤ`), forming a `BoundedInvolutionLattice`.
* `Papers.«arxiv-2605.26591».octagonConcretize_neg`: preservation of negation by `γ`.
* `Papers.«arxiv-2605.26591».no_octagonPred_inter`, `no_octagonPred_union`,
  `no_octagonPred_himp`: non-preservation of conjunction, disjunction, and implication.
* `Papers.«arxiv-2605.26591».deMorganDiamondAlgebra` and
  `deMorganDiamond_refutes_meta_noncontradiction`: the canonical `DeMorganDiamond` models pure
  involutive negation yet is ruled out by meta-conjunction sequents.
* `Papers.«arxiv-2605.26591».octagon_meta_conj_sequent_valid`: concrete validity of the
  meta-conjunction sequent `x + y ≥ 1, -x - y ≥ 0 ⊢ ff`.
* `Papers.«arxiv-2605.26591».octagon_infIrred`, `octagon_supIrred`, `spindle_comparable_trans`,
  and `octagonOrderIsoHorizontalSum`: irreducibility and canonical horizontal-sum spindle shape.

## Source correspondence

* `main.tex` lines 350–404 (Section 4: On the logic of octagons,
  including the diamond lattice diagram at lines 364–380 and spindle diagram at lines 390–397).
-/

public section

namespace Papers.arxiv_2605_26591

section OctagonPredicates

private theorem int_units_eq_one_or (s : ℤˣ) : s = 1 ∨ s = -1 := by
  have h : (s : ℤ) * s.inv = 1 := s.val_inv
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · left; exact Units.ext h1
  · right; exact Units.ext h1

private theorem int_unit_val_mul_self (s : ℤˣ) : (s : ℤ) * (s : ℤ) = 1 := by
  rcases int_units_eq_one_or s with rfl | rfl <;> decide

private theorem int_unit_val_eq_neg_of_ne {s₁ s₂ : ℤˣ} (h : s₁ ≠ s₂) :
    (s₂ : ℤ) = -(s₁ : ℤ) := by
  rcases int_units_eq_one_or s₁ with rfl | rfl <;>
    rcases int_units_eq_one_or s₂ with rfl | rfl
  · exact absurd rfl h
  · decide
  · decide
  · exact absurd rfl h

/-- Abstract elements of the octagon half-plane lattice `A`: bottom `⊥`, top `⊤`, and single
half-plane predicates `sx * x + sy * y ≥ c` with `sx, sy ∈ ℤˣ = {+1, -1}` and `c ∈ ℤ`
(Section 4). -/
inductive OctagonPred : Type
  | bot : OctagonPred
  | top : OctagonPred
  | ineq (sx sy : ℤˣ) (c : ℤ) : OctagonPred
  deriving DecidableEq

/-- Concretization map `γ : OctagonPred → Set (ℤ × ℤ)` interpreting `± x ± y ≥ c` as the set of
integer lattice points satisfying the linear inequality (Section 4). -/
def octagonConcretize : OctagonPred → Set (ℤ × ℤ)
  | .bot => ∅
  | .top => Set.univ
  | .ineq sx sy c => {p : ℤ × ℤ | c ≤ (sx : ℤ) * p.1 + (sy : ℤ) * p.2}

@[simp]
theorem octagonConcretize_bot : octagonConcretize .bot = ∅ := by
  simp [octagonConcretize]

@[simp]
theorem octagonConcretize_top : octagonConcretize .top = Set.univ := by
  simp [octagonConcretize]

@[simp]
theorem mem_octagonConcretize_ineq {sx sy : ℤˣ} {c : ℤ} {p : ℤ × ℤ} :
    p ∈ octagonConcretize (.ineq sx sy c) ↔ c ≤ (sx : ℤ) * p.1 + (sy : ℤ) * p.2 := by
  simp [octagonConcretize]

theorem octagonConcretize_ineq_nonempty (sx sy : ℤˣ) (c : ℤ) :
    (octagonConcretize (.ineq sx sy c)).Nonempty := by
  refine ⟨((sx : ℤ) * c, 0), ?_⟩
  simp [← mul_assoc, int_unit_val_mul_self]

theorem octagonConcretize_ineq_ne_univ (sx sy : ℤˣ) (c : ℤ) :
    octagonConcretize (.ineq sx sy c) ≠ Set.univ := by
  intro huniv
  have hmem : ((sx : ℤ) * (c - 1), 0) ∈ octagonConcretize (.ineq sx sy c) := by
    rw [huniv]
    trivial
  simp only [mem_octagonConcretize_ineq, mul_zero, add_zero, ← mul_assoc,
    int_unit_val_mul_self, one_mul] at hmem
  omega

/-- Inclusion between concretizations of two octagon half-planes holds if and only if they have
the same sign pattern and the threshold of the smaller set is at least that of the larger set. -/
theorem octagonConcretize_ineq_subset_iff {sx₁ sy₁ : ℤˣ} {c₁ : ℤ} {sx₂ sy₂ : ℤˣ} {c₂ : ℤ} :
    octagonConcretize (.ineq sx₁ sy₁ c₁) ⊆ octagonConcretize (.ineq sx₂ sy₂ c₂) ↔
      sx₁ = sx₂ ∧ sy₁ = sy₂ ∧ c₂ ≤ c₁ := by
  constructor
  · intro hsub
    have hsx : sx₁ = sx₂ := by
      by_contra hne
      have hc1 : c₁ ≤ |c₁| := le_abs_self c₁
      have hc2 : 0 ≤ |c₂| := abs_nonneg c₂
      have hc2' : -|c₂| ≤ c₂ := neg_abs_le c₂
      have hc1' : 0 ≤ |c₁| := abs_nonneg c₁
      let M : ℤ := max (|c₁| + |c₂| + 1) 1
      have h1 : ((sx₁ : ℤ) * M, 0) ∈ octagonConcretize (.ineq sx₁ sy₁ c₁) := by
        simp only [mem_octagonConcretize_ineq, mul_zero, add_zero, ← mul_assoc,
          int_unit_val_mul_self, one_mul, M]
        omega
      have h2 := hsub h1
      simp only [mem_octagonConcretize_ineq, mul_zero, add_zero,
        int_unit_val_eq_neg_of_ne hne, neg_mul, ← mul_assoc, int_unit_val_mul_self,
        one_mul, M] at h2
      omega
    have hsy : sy₁ = sy₂ := by
      by_contra hne
      have hc1 : c₁ ≤ |c₁| := le_abs_self c₁
      have hc2 : 0 ≤ |c₂| := abs_nonneg c₂
      have hc2' : -|c₂| ≤ c₂ := neg_abs_le c₂
      have hc1' : 0 ≤ |c₁| := abs_nonneg c₁
      let M : ℤ := max (|c₁| + |c₂| + 1) 1
      have h1 : (0, (sy₁ : ℤ) * M) ∈ octagonConcretize (.ineq sx₁ sy₁ c₁) := by
        simp only [mem_octagonConcretize_ineq, mul_zero, zero_add, ← mul_assoc,
          int_unit_val_mul_self, one_mul, M]
        omega
      have h2 := hsub h1
      simp only [mem_octagonConcretize_ineq, mul_zero, zero_add,
        int_unit_val_eq_neg_of_ne hne, neg_mul, ← mul_assoc, int_unit_val_mul_self,
        one_mul, M] at h2
      omega
    subst hsx hsy
    refine ⟨rfl, rfl, ?_⟩
    have h1 : ((sx₁ : ℤ) * c₁, 0) ∈ octagonConcretize (.ineq sx₁ sy₁ c₁) := by
      simp [← mul_assoc, int_unit_val_mul_self]
    have h2 := hsub h1
    simp only [mem_octagonConcretize_ineq, mul_zero, add_zero, ← mul_assoc,
      int_unit_val_mul_self, one_mul] at h2
    exact h2
  · rintro ⟨rfl, rfl, hc⟩ p hp
    simp only [mem_octagonConcretize_ineq] at hp ⊢
    omega

/-- `octagonConcretize` is injective on `OctagonPred`. -/
theorem octagonConcretize_injective : Function.Injective octagonConcretize := by
  intro p q hpq
  cases p <;> cases q
  · rfl
  · exfalso; exact Set.empty_ne_univ hpq
  · exfalso
    rcases octagonConcretize_ineq_nonempty _ _ _ with ⟨x, hx⟩
    rw [← hpq] at hx; exact hx
  · exfalso; exact Set.univ_nonempty.ne_empty hpq
  · rfl
  · exfalso; exact octagonConcretize_ineq_ne_univ _ _ _ hpq.symm
  · exfalso
    rcases octagonConcretize_ineq_nonempty _ _ _ with ⟨x, hx⟩
    rw [hpq] at hx; exact hx
  · exfalso; exact octagonConcretize_ineq_ne_univ _ _ _ hpq
  · have h1 := octagonConcretize_ineq_subset_iff.mp hpq.subset
    have h2 := octagonConcretize_ineq_subset_iff.mp hpq.superset
    rcases h1 with ⟨rfl, rfl, hc1⟩
    rcases h2 with ⟨_, _, hc2⟩
    have hceq : _ = _ := le_antisymm hc2 hc1
    subst hceq
    rfl

end OctagonPredicates

section OctagonLattice

/-- Meet operation on the octagon half-plane lattice `OctagonPred`. -/
def octagonInf : OctagonPred → OctagonPred → OctagonPred
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, q => q
  | p, .top => p
  | .ineq sx₁ sy₁ c₁, .ineq sx₂ sy₂ c₂ =>
      if sx₁ = sx₂ ∧ sy₁ = sy₂ then .ineq sx₁ sy₁ (max c₁ c₂) else .bot

/-- Join operation on the octagon half-plane lattice `OctagonPred`. -/
def octagonSup : OctagonPred → OctagonPred → OctagonPred
  | .top, _ => .top
  | _, .top => .top
  | .bot, q => q
  | p, .bot => p
  | .ineq sx₁ sy₁ c₁, .ineq sx₂ sy₂ c₂ =>
      if sx₁ = sx₂ ∧ sy₁ = sy₂ then .ineq sx₁ sy₁ (min c₁ c₂) else .top

instance instPartialOrderOctagonPred : PartialOrder OctagonPred :=
  PartialOrder.lift octagonConcretize octagonConcretize_injective

theorem octagonPred_le_iff {p q : OctagonPred} :
    p ≤ q ↔ octagonConcretize p ⊆ octagonConcretize q :=
  Iff.rfl

instance instBoundedOrderOctagonPred : BoundedOrder OctagonPred where
  top := .top
  bot := .bot
  le_top p := by rw [octagonPred_le_iff]; exact Set.subset_univ _
  bot_le p := by rw [octagonPred_le_iff]; exact Set.empty_subset _

@[simp]
theorem octagonPred_bot_eq : (⊥ : OctagonPred) = .bot := rfl

@[simp]
theorem octagonPred_top_eq : (⊤ : OctagonPred) = .top := rfl

private theorem octagonPred_le_ineq_cases {r : OctagonPred} {sx sy : ℤˣ} {c : ℤ}
    (h : r ≤ .ineq sx sy c) :
    r = .bot ∨ ∃ d : ℤ, r = .ineq sx sy d ∧ c ≤ d := by
  cases r with
  | bot => exact Or.inl rfl
  | top =>
    exfalso; exact octagonConcretize_ineq_ne_univ sx sy c (Set.univ_subset_iff.mp h)
  | ineq rx ry d =>
    rcases octagonConcretize_ineq_subset_iff.mp h with ⟨rfl, rfl, hcd⟩
    exact Or.inr ⟨d, rfl, hcd⟩

private theorem octagonPred_ineq_le_cases {r : OctagonPred} {sx sy : ℤˣ} {c : ℤ}
    (h : .ineq sx sy c ≤ r) :
    r = .top ∨ ∃ d : ℤ, r = .ineq sx sy d ∧ d ≤ c := by
  cases r with
  | top => exact Or.inl rfl
  | bot =>
    exfalso
    rcases octagonConcretize_ineq_nonempty sx sy c with ⟨x, hx⟩
    exact h hx
  | ineq rx ry d =>
    rcases octagonConcretize_ineq_subset_iff.mp h with ⟨rfl, rfl, hdc⟩
    exact Or.inr ⟨d, rfl, hdc⟩

instance instLatticeOctagonPred : Lattice OctagonPred where
  inf := octagonInf
  sup := octagonSup
  inf_le_left p q := by
    cases p <;> cases q <;> simp only [octagonInf, octagonPred_le_iff, octagonConcretize_bot,
      octagonConcretize_top, Set.empty_subset, Set.subset_univ, Set.Subset.rfl]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      exact octagonConcretize_ineq_subset_iff.mpr ⟨rfl, rfl, le_max_left _ _⟩
    · exact Set.empty_subset _
  inf_le_right p q := by
    cases p <;> cases q <;> simp only [octagonInf, octagonPred_le_iff, octagonConcretize_bot,
      octagonConcretize_top, Set.empty_subset, Set.subset_univ, Set.Subset.rfl]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      exact octagonConcretize_ineq_subset_iff.mpr ⟨rfl, rfl, le_max_right _ _⟩
    · exact Set.empty_subset _
  le_inf r p q hrp hrq := by
    cases p with
    | bot => cases q <;> simpa [octagonInf] using hrp
    | top => cases q <;> simpa [octagonInf] using hrq
    | ineq sx₁ sy₁ c₁ =>
      cases q with
      | bot => simpa [octagonInf] using hrq
      | top => simpa [octagonInf] using hrp
      | ineq sx₂ sy₂ c₂ =>
        rcases octagonPred_le_ineq_cases hrp with rfl | ⟨d, rfl, h1⟩
        · exact bot_le
        rcases octagonPred_le_ineq_cases hrq with hbot | ⟨d', heq, h2⟩
        · cases hbot
        cases heq
        simp only [octagonInf, and_self, ↓reduceIte, octagonPred_le_iff,
          octagonConcretize_ineq_subset_iff, true_and, max_le_iff]
        exact ⟨h1, h2⟩
  le_sup_left p q := by
    cases p <;> cases q <;> simp only [octagonSup, octagonPred_le_iff, octagonConcretize_bot,
      octagonConcretize_top, Set.empty_subset, Set.subset_univ, Set.Subset.rfl]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      exact octagonConcretize_ineq_subset_iff.mpr ⟨rfl, rfl, min_le_left _ _⟩
    · exact Set.subset_univ _
  le_sup_right p q := by
    cases p <;> cases q <;> simp only [octagonSup, octagonPred_le_iff, octagonConcretize_bot,
      octagonConcretize_top, Set.empty_subset, Set.subset_univ, Set.Subset.rfl]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      exact octagonConcretize_ineq_subset_iff.mpr ⟨rfl, rfl, min_le_right _ _⟩
    · exact Set.subset_univ _
  sup_le p q r hpr hqr := by
    cases p with
    | top => cases q <;> simpa [octagonSup] using hpr
    | bot => cases q <;> simpa [octagonSup] using hqr
    | ineq sx₁ sy₁ c₁ =>
      cases q with
      | top => simpa [octagonSup] using hqr
      | bot => simpa [octagonSup] using hpr
      | ineq sx₂ sy₂ c₂ =>
        rcases octagonPred_ineq_le_cases hpr with rfl | ⟨d, rfl, h1⟩
        · exact le_top
        rcases octagonPred_ineq_le_cases hqr with htop | ⟨d', heq, h2⟩
        · cases htop
        cases heq
        simp only [octagonSup, and_self, ↓reduceIte, octagonPred_le_iff,
          octagonConcretize_ineq_subset_iff, true_and, le_min_iff]
        exact ⟨h1, h2⟩

/-- **Order embedding `γ : OctagonPred ↪o Set (ℤ × ℤ)`**: `p ≤ q` in `OctagonPred` if and only
if `γ p ⊆ γ q`. -/
def octagonOrderEmbedding : OctagonPred ↪o Set (ℤ × ℤ) where
  toFun := octagonConcretize
  inj' := octagonConcretize_injective
  map_rel_iff' := Iff.rfl

@[simp]
theorem octagonOrderEmbedding_apply (p : OctagonPred) :
    octagonOrderEmbedding p = octagonConcretize p := by
  simp [octagonOrderEmbedding]

end OctagonLattice

section NegationAndNonPreservation

/-- Classical negation on octagon predicates: `¬(± x ± y ≥ c) = (∓ x ∓ y ≥ -c + 1)`, with
`¬ ⊥ = ⊤` and `¬ ⊤ = ⊥` (Section 4). -/
def octagonNeg : OctagonPred → OctagonPred
  | .bot => .top
  | .top => .bot
  | .ineq sx sy c => .ineq (-sx) (-sy) (-c + 1)

@[simp]
theorem octagonNeg_bot : octagonNeg .bot = .top := by
  simp [octagonNeg]

@[simp]
theorem octagonNeg_top : octagonNeg .top = .bot := by
  simp [octagonNeg]

@[simp]
theorem octagonNeg_ineq (sx sy : ℤˣ) (c : ℤ) :
    octagonNeg (.ineq sx sy c) = .ineq (-sx) (-sy) (-c + 1) := by
  simp [octagonNeg]

theorem octagonNeg_involutive : Function.Involutive octagonNeg := by
  intro p
  cases p with
  | bot => simp
  | top => simp
  | ineq sx sy c =>
    simp only [octagonNeg_ineq, neg_neg, OctagonPred.ineq.injEq, true_and]
    omega

/-- No element of `OctagonPred` is fixed by `octagonNeg` (unlike `DeMorganDiamond`). -/
theorem octagonNeg_ne_self (p : OctagonPred) : octagonNeg p ≠ p := by
  cases p with
  | bot => decide
  | top => decide
  | ineq sx sy c =>
    intro h
    have hsx : -sx = sx := (OctagonPred.ineq.inj h).1
    rcases int_units_eq_one_or sx with rfl | rfl <;> exact absurd hsx (by decide)

/-- **Section 4 (Preservation of Negation)**: `γ` preserves negation as set complementation,
`ℤ² \ γ(± x ± y ≥ c) = γ(∓ x ∓ y ≥ -c + 1)`. -/
theorem octagonConcretize_neg (p : OctagonPred) :
    octagonConcretize (octagonNeg p) = (octagonConcretize p)ᶜ := by
  cases p with
  | bot => simp
  | top => simp
  | ineq sx sy c =>
    ext ⟨x, y⟩
    simp only [octagonNeg_ineq, mem_octagonConcretize_ineq, Units.val_neg, neg_mul,
      Set.mem_compl_iff]
    omega

theorem octagonNeg_antitone : Antitone octagonNeg := by
  intro p q hpq
  rw [octagonPred_le_iff, octagonConcretize_neg, octagonConcretize_neg]
  exact Set.compl_subset_compl.mpr hpq

/-- `OctagonPred` equipped with `octagonNeg` is a canonical `BoundedInvolutionLattice`. -/
instance instBoundedInvolutionLatticeOctagonPred : BoundedInvolutionLattice OctagonPred where
  inv := octagonNeg
  inv_antitone := fun _ _ h => octagonNeg_antitone h
  inv_inv := octagonNeg_involutive

/-- **Section 4 (Non-Preservation of Conjunction)**: there is no octagon predicate whose
concretization equals `γ(x + y ≥ 0) ∩ γ(x - y ≥ 0)`. -/
theorem no_octagonPred_inter :
    ¬ ∃ q : OctagonPred,
      octagonConcretize q =
        octagonConcretize (.ineq 1 1 0) ∩ octagonConcretize (.ineq 1 (-1) 0) := by
  rintro ⟨q, hq⟩
  cases q with
  | bot =>
    have h0 : (0, 0) ∈ octagonConcretize .bot := by
      rw [hq]
      simp
    exact h0
  | top =>
    have hneg : (-1, 0) ∈ octagonConcretize .top := trivial
    rw [hq] at hneg
    simp at hneg
  | ineq sx sy c =>
    let k : ℤ := max 0 c + 1
    rcases int_units_eq_one_or sx with rfl | rfl <;>
      rcases int_units_eq_one_or sy with rfl | rfl
    · have hmem : (0, k) ∈ octagonConcretize (.ineq 1 1 c) := by simp [k]; omega
      rw [hq] at hmem; simp [k] at hmem
    · have hmem : (0, -k) ∈ octagonConcretize (.ineq 1 (-1) c) := by simp [k]; omega
      rw [hq] at hmem; simp [k] at hmem
    · have hmem : (0, k) ∈ octagonConcretize (.ineq (-1) 1 c) := by simp [k]; omega
      rw [hq] at hmem; simp [k] at hmem
    · have hmem : (0, -k) ∈ octagonConcretize (.ineq (-1) (-1) c) := by simp [k]; omega
      rw [hq] at hmem; simp [k] at hmem

/-- **Section 4 (Non-Preservation of Disjunction)**: since `γ` preserves negation, `γ` cannot
preserve disjunction either. -/
theorem no_octagonPred_union :
    ¬ ∃ q : OctagonPred,
      octagonConcretize q =
        octagonConcretize (octagonNeg (.ineq 1 1 0)) ∪
          octagonConcretize (octagonNeg (.ineq 1 (-1) 0)) := by
  rintro ⟨q, hq⟩
  refine no_octagonPred_inter ⟨octagonNeg q, ?_⟩
  rw [octagonConcretize_neg, hq, octagonConcretize_neg, octagonConcretize_neg,
    Set.compl_union, compl_compl, compl_compl]

/-- **Section 4 (Non-Preservation of Implication)**: `γ` cannot preserve classical implication
`A ⇨ B = Aᶜ ∪ B`. -/
theorem no_octagonPred_himp :
    ¬ ∃ q : OctagonPred,
      octagonConcretize q =
        (octagonConcretize (.ineq 1 1 0))ᶜ ∪
          octagonConcretize (octagonNeg (.ineq 1 (-1) 0)) := by
  rintro ⟨q, hq⟩
  refine no_octagonPred_union ⟨q, ?_⟩
  rw [hq, ← octagonConcretize_neg]

/-- No binary operation on `OctagonPred` is preserved by `γ` as intersection `∩`. -/
theorem not_exists_op_preserving_inter :
    ¬ ∃ op : OctagonPred → OctagonPred → OctagonPred,
      ∀ p q, octagonConcretize (op p q) = octagonConcretize p ∩ octagonConcretize q := by
  rintro ⟨op, hop⟩
  exact no_octagonPred_inter ⟨op (.ineq 1 1 0) (.ineq 1 (-1) 0), hop _ _⟩

/-- No binary operation on `OctagonPred` is preserved by `γ` as union `∪`. -/
theorem not_exists_op_preserving_union :
    ¬ ∃ op : OctagonPred → OctagonPred → OctagonPred,
      ∀ p q, octagonConcretize (op p q) = octagonConcretize p ∪ octagonConcretize q := by
  rintro ⟨op, hop⟩
  exact no_octagonPred_union
    ⟨op (octagonNeg (.ineq 1 1 0)) (octagonNeg (.ineq 1 (-1) 0)), hop _ _⟩

/-- No binary operation on `OctagonPred` is preserved by `γ` as classical implication `Aᶜ ∪ B`. -/
theorem not_exists_op_preserving_himp :
    ¬ ∃ op : OctagonPred → OctagonPred → OctagonPred,
      ∀ p q, octagonConcretize (op p q) = (octagonConcretize p)ᶜ ∪ octagonConcretize q := by
  rintro ⟨op, hop⟩
  exact no_octagonPred_himp ⟨op (.ineq 1 1 0) (octagonNeg (.ineq 1 (-1) 0)), hop _ _⟩

/-- Because `octagonConcretize` fails to preserve binary meets, `octagonOrderEmbedding` is an order
embedding that is not a right adjoint (connecting Section 4 to Section 2's strengthening of
Schmidt's Proposition 5). -/
theorem octagonOrderEmbedding_not_right_adjoint :
    ¬ ∃ α : Set (ℤ × ℤ) → OctagonPred, GaloisConnection α octagonConcretize := by
  rintro ⟨α, hgc⟩
  exact not_exists_op_preserving_inter ⟨(· ⊓ ·), fun p q => hgc.u_inf⟩

end NegationAndNonPreservation

section DiamondCountermodelAndMetaSequents

/-- Unary negation signature for the octagon logic `L_A` (Section 4). -/
@[expose] def octagonNegSig : ConnectiveSignature.{0, 0} where
  Unary := Unit
  Binary := Empty
  pol₁ _ := .neg
  pol₂ e := Empty.elim e

/-- Abstract `octagonNegSig`-algebra on `OctagonPred` interpreting unary negation as
`octagonNeg`. -/
def octagonAbstractAlgebra : SigAlgebra octagonNegSig OctagonPred where
  op₁ _ p := octagonNeg p
  op₂ e := Empty.elim e
  respects_pol₁ := fun _ {_ _} hp => octagonNeg_antitone hp
  respects_pol₂_left e := Empty.elim e
  respects_pol₂_right e := Empty.elim e

/-- Concrete `octagonNegSig`-algebra on `Set (ℤ × ℤ)` interpreting unary negation as set
complementation `ᶜ`. -/
def octagonConcreteAlgebra : SigAlgebra octagonNegSig (Set (ℤ × ℤ)) where
  op₁ _ S := Sᶜ
  op₂ e := Empty.elim e
  respects_pol₁ := fun _ {_ _} hS => Set.compl_subset_compl.mpr hS
  respects_pol₂_left e := Empty.elim e
  respects_pol₂_right e := Empty.elim e

/-- `octagonConcretize` preserves the unary negation connective of `octagonNegSig`. -/
theorem octagon_preserves_negSig :
    PreservesSignature octagonAbstractAlgebra octagonConcreteAlgebra octagonConcretize where
  map_op₁ _ p := octagonConcretize_neg p
  map_op₂ e := Empty.elim e

/-- The canonical 4-element `DeMorganDiamond` (`PaperLib.Order.Lattice.InvolutionLattice`,
diagram at `main.tex` lines 364–380) as an `octagonNegSig`-algebra with `InvolutionLattice.inv`. -/
def deMorganDiamondAlgebra : SigAlgebra octagonNegSig DeMorganDiamond where
  op₁ _ x := InvolutionLattice.inv x
  op₂ e := Empty.elim e
  respects_pol₁ := fun _ {_ _} hx => InvolutionLattice.inv_antitone hx
  respects_pol₂_left e := Empty.elim e
  respects_pol₂_right e := Empty.elim e

/-- **Section 4 (Diamond Countermodel, `main.tex` lines 359–383)**: `DeMorganDiamond` satisfies
order-reversing involutive negation with `¬ ⊤ = ⊥`, `¬ ⊥ = ⊤`, and fixed points `¬ A = A`,
`¬ B = B`, yet fails Boolean complementation (`A ⊓ ¬ A = A ≠ ⊥`). -/
theorem deMorganDiamond_models_involution :
    Function.Involutive (@InvolutionLattice.inv DeMorganDiamond _) ∧
      Antitone (@InvolutionLattice.inv DeMorganDiamond _) ∧
      InvolutionLattice.inv (⊤ : DeMorganDiamond) = ⊥ ∧
      InvolutionLattice.inv (⊥ : DeMorganDiamond) = ⊤ ∧
      InvolutionLattice.inv (⟨true, false⟩ : DeMorganDiamond) = ⟨true, false⟩ ∧
      InvolutionLattice.inv (⟨false, true⟩ : DeMorganDiamond) = ⟨false, true⟩ ∧
      (⟨true, false⟩ : DeMorganDiamond) ⊓ InvolutionLattice.inv ⟨true, false⟩ ≠ ⊥ := by
  refine ⟨InvolutionLattice.inv_involutive, InvolutionLattice.antitone_inv,
    InvolutionLattice.inv_top, InvolutionLattice.inv_bot, rfl, rfl, ?_⟩
  decide

/-- Because `DeMorganDiamond` has fixed points under involution while `octagonNeg` has none,
`DeMorganDiamond` cannot be negation-isomorphic to `OctagonPred`. -/
theorem no_equiv_octagonPred_deMorganDiamond :
    ¬ ∃ e : DeMorganDiamond ≃ OctagonPred,
      ∀ x : DeMorganDiamond, e (InvolutionLattice.inv x) = octagonNeg (e x) := by
  rintro ⟨e, he⟩
  have hfix : octagonNeg (e ⟨true, false⟩) = e ⟨true, false⟩ := by
    rw [← he ⟨true, false⟩]
    rfl
  exact octagonNeg_ne_self (e ⟨true, false⟩) hfix

/-- Concrete interpretation of a meta-conjunction list `Γ` of formulas as `⋂_{φ ∈ Γ} ⟦φ⟧_c`. -/
def evalMetaConjConcrete {A : Type*} {Struct : Type*} {sig : ConnectiveSignature}
    (algC : SigAlgebra sig (Set Struct)) (γ : A → Set Struct) :
    List (Formula A sig) → Set Struct
  | [] => Set.univ
  | φ :: Γ => evalConcrete algC γ φ ∩ evalMetaConjConcrete algC γ Γ

/-- Concrete interpretation of a meta-disjunction list `Δ` of formulas as `⋃_{ψ ∈ Δ} ⟦ψ⟧_c`. -/
def evalMetaDisjConcrete {A : Type*} {Struct : Type*} {sig : ConnectiveSignature}
    (algC : SigAlgebra sig (Set Struct)) (γ : A → Set Struct) :
    List (Formula A sig) → Set Struct
  | [] => ∅
  | ψ :: Δ => evalConcrete algC γ ψ ∪ evalMetaDisjConcrete algC γ Δ

/-- Concrete validity of a meta-sequent `Γ ⊢ Δ` with conjunction and disjunction as
meta-connectives (Section 4, `main.tex` line 385). -/
def MetaValidConcrete {A : Type*} {Struct : Type*} {sig : ConnectiveSignature}
    (algC : SigAlgebra sig (Set Struct)) (γ : A → Set Struct)
    (Γ Δ : List (Formula A sig)) : Prop :=
  evalMetaConjConcrete algC γ Γ ⊆ evalMetaDisjConcrete algC γ Δ

/-- Abstract interpretation of a meta-conjunction list `Γ` in a bounded lattice `L`. -/
def evalMetaConjAbstract {L : Type*} [Lattice L] [BoundedOrder L] {sig : ConnectiveSignature}
    (algL : SigAlgebra sig L) : List (Formula L sig) → L
  | [] => ⊤
  | φ :: Γ => evalAbstract algL φ ⊓ evalMetaConjAbstract algL Γ

/-- Abstract interpretation of a meta-disjunction list `Δ` in a bounded lattice `L`. -/
def evalMetaDisjAbstract {L : Type*} [Lattice L] [BoundedOrder L] {sig : ConnectiveSignature}
    (algL : SigAlgebra sig L) : List (Formula L sig) → L
  | [] => ⊥
  | ψ :: Δ => evalAbstract algL ψ ⊔ evalMetaDisjAbstract algL Δ

/-- Abstract validity of a meta-sequent `Γ ⊢ Δ` in a bounded lattice `L`. -/
def MetaValidAbstract {L : Type*} [Lattice L] [BoundedOrder L] {sig : ConnectiveSignature}
    (algL : SigAlgebra sig L) (Γ Δ : List (Formula L sig)) : Prop :=
  evalMetaConjAbstract algL Γ ≤ evalMetaDisjAbstract algL Δ

/-- In the concrete octagon semantics, every non-contradiction meta-sequent `φ, ¬φ ⊢ ff` is
valid. -/
theorem octagon_meta_noncontradiction (φ : Formula OctagonPred octagonNegSig) :
    MetaValidConcrete octagonConcreteAlgebra octagonConcretize [φ, .app₁ () φ] [] := by
  intro p hp
  simp only [evalMetaConjConcrete, Set.inter_univ, Set.mem_inter_iff] at hp
  have h2 := hp.2
  rw [evalConcrete_app₁ octagonConcreteAlgebra octagonConcretize (() : octagonNegSig.Unary) φ] at h2
  exact h2 hp.1

/-- **Section 4 (Meta-Conjunction Sequent, `main.tex` line 385)**: the concrete meta-sequent
`x + y ≥ 1, -x - y ≥ 0 ⊢ ff` is valid in the octagon logic. -/
theorem octagon_meta_conj_sequent_valid :
    MetaValidConcrete octagonConcreteAlgebra octagonConcretize
      [.pred (.ineq 1 1 1), .pred (.ineq (-1) (-1) 0)] [.pred .bot] := by
  rintro ⟨x, y⟩ hp
  simp only [evalMetaConjConcrete, evalConcrete_pred, mem_octagonConcretize_ineq,
    Set.inter_univ, Set.mem_inter_iff, Units.val_one, one_mul, Units.val_neg, neg_mul] at hp
  omega

/-- Set-theoretic disjointness form of `x + y ≥ 1, -x - y ≥ 0 ⊢ ff`. -/
theorem octagon_meta_conj_unsat :
    octagonConcretize (.ineq 1 1 1) ∩ octagonConcretize (.ineq (-1) (-1) 0) = ∅ := by
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, mem_octagonConcretize_ineq, Units.val_one, one_mul,
    Units.val_neg, neg_mul, Set.mem_empty_iff_false, iff_false, not_and]
  omega

/-- In `OctagonPred`, every element meets its negation at `⊥` (unlike `DeMorganDiamond`). -/
theorem octagon_inf_neg_eq_bot (p : OctagonPred) : p ⊓ octagonNeg p = ⊥ := by
  cases p with
  | bot => rfl
  | top => rfl
  | ineq sx sy c =>
    have hsx : sx ≠ -sx := by
      rcases int_units_eq_one_or sx with rfl | rfl <;> decide
    change octagonInf (.ineq sx sy c) (.ineq (-sx) (-sy) (-c + 1)) = .bot
    simp [octagonInf, hsx]

/-- In `OctagonPred`, every element joins its negation at `⊤`. -/
theorem octagon_sup_neg_eq_top (p : OctagonPred) : p ⊔ octagonNeg p = ⊤ := by
  cases p with
  | bot => rfl
  | top => rfl
  | ineq sx sy c =>
    have hsx : sx ≠ -sx := by
      rcases int_units_eq_one_or sx with rfl | rfl <;> decide
    change octagonSup (.ineq sx sy c) (.ineq (-sx) (-sy) (-c + 1)) = .top
    simp [octagonSup, hsx]

/-- In the abstract octagon lattice `OctagonPred`, every non-contradiction meta-sequent
`φ, ¬φ ⊢ ff` is valid (contrasting with `deMorganDiamond_refutes_meta_noncontradiction`). -/
theorem octagon_meta_abstract_noncontradiction (φ : Formula OctagonPred octagonNegSig) :
    MetaValidAbstract octagonAbstractAlgebra [φ, .app₁ () φ] [] := by
  simp only [MetaValidAbstract, evalMetaConjAbstract, evalMetaDisjAbstract, inf_top_eq]
  have h : evalAbstract octagonAbstractAlgebra (.app₁ () φ) =
      octagonNeg (evalAbstract octagonAbstractAlgebra φ) :=
    evalAbstract_app₁ octagonAbstractAlgebra (() : octagonNegSig.Unary) φ
  rw [h, octagon_inf_neg_eq_bot]

/-- Abstract validity of the meta-conjunction sequent `x + y ≥ 1, -x - y ≥ 0 ⊢ ff`
(`main.tex` line 385). -/
theorem octagon_meta_abstract_conj_sequent_valid :
    MetaValidAbstract octagonAbstractAlgebra
      [.pred (.ineq 1 1 1), .pred (.ineq (-1) (-1) 0)] [.pred .bot] := by
  simp only [MetaValidAbstract, evalMetaConjAbstract, evalMetaDisjAbstract,
    inf_top_eq, sup_bot_eq, evalAbstract_pred]
  exact (octagon_inf_neg_eq_bot (.ineq 1 1 1)).le

/-- **Section 4 (Ruling Out the Diamond Countermodel)**: `DeMorganDiamond` refutes the
meta-conjunction non-contradiction sequent `A, ¬A ⊢ ff`. -/
theorem deMorganDiamond_refutes_meta_noncontradiction :
    ¬ MetaValidAbstract deMorganDiamondAlgebra
      [.pred (⟨true, false⟩ : DeMorganDiamond), .app₁ () (.pred ⟨true, false⟩)] [] := by
  intro h
  simp only [MetaValidAbstract, evalMetaConjAbstract, evalMetaDisjAbstract,
    inf_top_eq] at h
  have h1 := evalAbstract_pred deMorganDiamondAlgebra (⟨true, false⟩ : DeMorganDiamond)
  have h2 := evalAbstract_app₁ deMorganDiamondAlgebra (() : octagonNegSig.Unary)
    (.pred (⟨true, false⟩ : DeMorganDiamond))
  rw [h1] at h2
  rw [h1, h2] at h
  have hle : (⟨true, false⟩ : DeMorganDiamond) ⊓
      InvolutionLattice.inv ⟨true, false⟩ ≤ ⊥ := h
  have hne : ¬ ((⟨true, false⟩ : DeMorganDiamond) ≤ ⊥) := by decide
  have hfix : InvolutionLattice.inv (⟨true, false⟩ : DeMorganDiamond) = ⟨true, false⟩ := rfl
  rw [hfix, inf_idem] at hle
  exact hne hle

end DiamondCountermodelAndMetaSequents

section IrreducibilitySpindleAndInstantiation

/-- **Section 4 (Meet-Irreducibility)**: every element of the octagon lattice `OctagonPred` that
is neither `⊥` nor `⊤` is strictly meet-irreducible (`InfIrred`). -/
theorem octagon_infIrred {p : OctagonPred} (hbot : p ≠ ⊥) (htop : p ≠ ⊤) : InfIrred p := by
  cases p with
  | bot => exact False.elim (hbot rfl)
  | top => exact False.elim (htop rfl)
  | ineq sx sy c =>
    refine ⟨?_, ?_⟩
    · intro hmax
      have hle : (⊤ : OctagonPred) ≤ .ineq sx sy c := hmax le_top
      exact htop (le_antisymm le_top hle)
    · intro a b hab
      cases a with
      | bot => exact False.elim (hbot hab.symm)
      | top => rw [← octagonPred_top_eq, top_inf_eq] at hab; exact Or.inr hab
      | ineq sx₁ sy₁ c₁ =>
        cases b with
        | bot => exact False.elim (hbot hab.symm)
        | top => rw [← octagonPred_top_eq, inf_top_eq] at hab; exact Or.inl hab
        | ineq sx₂ sy₂ c₂ =>
          change octagonInf (.ineq sx₁ sy₁ c₁) (.ineq sx₂ sy₂ c₂) = .ineq sx sy c at hab
          simp only [octagonInf] at hab
          split_ifs at hab with hsigns
          rcases hsigns with ⟨rfl, rfl⟩
          injection hab with hsx hsy hc
          subst hsx hsy
          rcases max_cases c₁ c₂ with ⟨hmax, _⟩ | ⟨hmax, _⟩
          · left; rw [← hc, hmax]
          · right; rw [← hc, hmax]

/-- **Section 4 (Join-Irreducibility)**: every element of the octagon lattice `OctagonPred` that
is neither `⊥` nor `⊤` is strictly join-irreducible (`SupIrred`). -/
theorem octagon_supIrred {p : OctagonPred} (hbot : p ≠ ⊥) (htop : p ≠ ⊤) : SupIrred p := by
  cases p with
  | bot => exact False.elim (hbot rfl)
  | top => exact False.elim (htop rfl)
  | ineq sx sy c =>
    refine ⟨?_, ?_⟩
    · intro hmin
      have hle : OctagonPred.ineq sx sy c ≤ ⊥ := hmin bot_le
      exact hbot (le_antisymm hle bot_le)
    · intro a b hab
      cases a with
      | top => exact False.elim (htop hab.symm)
      | bot => rw [← octagonPred_bot_eq, bot_sup_eq] at hab; exact Or.inr hab
      | ineq sx₁ sy₁ c₁ =>
        cases b with
        | top => exact False.elim (htop hab.symm)
        | bot => rw [← octagonPred_bot_eq, sup_bot_eq] at hab; exact Or.inl hab
        | ineq sx₂ sy₂ c₂ =>
          change octagonSup (.ineq sx₁ sy₁ c₁) (.ineq sx₂ sy₂ c₂) = .ineq sx sy c at hab
          simp only [octagonSup] at hab
          split_ifs at hab with hsigns
          rcases hsigns with ⟨rfl, rfl⟩
          injection hab with hsx hsy hc
          subst hsx hsy
          rcases min_cases c₁ c₂ with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · left; rw [← hc, hmin]
          · right; rw [← hc, hmin]

/-- **Section 4 (General Spindle Structure, `main.tex` lines 387–399)**: in any bounded lattice `L`
where every non-extremal element is `InfIrred`, incomparable non-top elements meet at `⊥`. -/
theorem spindle_incomparable_inf_eq_bot {L : Type*} [Lattice L] [BoundedOrder L]
    (hinf : ∀ x : L, x ≠ ⊥ → x ≠ ⊤ → InfIrred x)
    {a b : L} (ha_top : a ≠ ⊤) (hab : ¬ a ≤ b) (hba : ¬ b ≤ a) :
    a ⊓ b = ⊥ := by
  by_contra hbot
  have htop : a ⊓ b ≠ ⊤ := fun ht => ha_top (top_le_iff.mp (ht ▸ inf_le_left))
  rcases (hinf (a ⊓ b) hbot htop).2 rfl with h | h
  · exact hab (h ▸ inf_le_right)
  · exact hba (h ▸ inf_le_left)

/-- **Section 4 (General Spindle Structure)**: in any bounded lattice `L` where every non-extremal
element is `SupIrred`, incomparable non-bottom elements join at `⊤`. -/
theorem spindle_incomparable_sup_eq_top {L : Type*} [Lattice L] [BoundedOrder L]
    (hsup : ∀ x : L, x ≠ ⊥ → x ≠ ⊤ → SupIrred x)
    {a b : L} (ha_bot : a ≠ ⊥) (hab : ¬ a ≤ b) (hba : ¬ b ≤ a) :
    a ⊔ b = ⊤ := by
  by_contra htop
  have hbot : a ⊔ b ≠ ⊥ := fun hb => ha_bot (le_bot_iff.mp (hb ▸ le_sup_left))
  rcases (hsup (a ⊔ b) hbot htop).2 rfl with h | h
  · exact hba (h ▸ le_sup_right)
  · exact hab (h ▸ le_sup_left)

/-- **Section 4 (General Spindle Structure)**: in any bounded lattice `L` where every non-extremal
element is both `InfIrred` and `SupIrred`, comparability on `L \ {⊥, ⊤}` is transitive, so
`L \ {⊥, ⊤}` partitions into disjoint chains meeting only at `⊥` and `⊤`. -/
theorem spindle_comparable_trans {L : Type*} [Lattice L] [BoundedOrder L]
    (hinf : ∀ x : L, x ≠ ⊥ → x ≠ ⊤ → InfIrred x)
    (hsup : ∀ x : L, x ≠ ⊥ → x ≠ ⊤ → SupIrred x)
    {a b c : L} (ha : a ≠ ⊥ ∧ a ≠ ⊤) (hb : b ≠ ⊥ ∧ b ≠ ⊤)
    (hab : a ≤ b ∨ b ≤ a) (hbc : b ≤ c ∨ c ≤ b) :
    a ≤ c ∨ c ≤ a := by
  rcases hab with hab | hba <;> rcases hbc with hbc | hcb
  · exact Or.inl (hab.trans hbc)
  · by_contra hnc
    push Not at hnc
    have htop := spindle_incomparable_sup_eq_top hsup ha.1 hnc.1 hnc.2
    exact hb.2 (top_le_iff.mp (htop ▸ sup_le hab hcb))
  · by_contra hnc
    push Not at hnc
    have hbot := spindle_incomparable_inf_eq_bot hinf ha.2 hnc.1 hnc.2
    exact hb.1 (le_bot_iff.mp (hbot ▸ le_inf hba hbc))
  · exact Or.inr (hcb.trans hba)

private def toHorizontalSum :
    OctagonPred → HorizontalSum (fun _ : ℤˣ × ℤˣ ↦ WithBot (WithTop ℤᵒᵈ))
  | .bot => .bot
  | .top => .top
  | .ineq sx sy c =>
      .mid (sx, sy) (↑(↑(OrderDual.toDual c) : WithTop ℤᵒᵈ) : WithBot (WithTop ℤᵒᵈ))
        WithBot.coe_ne_bot (by simp)

private def ofHorizontalSum :
    HorizontalSum (fun _ : ℤˣ × ℤˣ ↦ WithBot (WithTop ℤᵒᵈ)) → OctagonPred
  | .bot => .bot
  | .top => .top
  | .mid s x hbot htop =>
      match x, hbot, htop with
      | ⊥, hbot, _ => False.elim (hbot rfl)
      | (y : WithTop ℤᵒᵈ), _, htop =>
          match y, htop with
          | ⊤, htop => False.elim (htop rfl)
          | (c : ℤᵒᵈ), _ => .ineq s.1 s.2 (OrderDual.ofDual c)

/-- **Section 4 (Spindle Isomorphism with Canonical `HorizontalSum`)**: `OctagonPred` is
order-isomorphic to the canonical horizontal sum of four `ℤᵒᵈ`-chains indexed by `ℤˣ × ℤˣ`. -/
def octagonOrderIsoHorizontalSum :
    OctagonPred ≃o HorizontalSum (fun _ : ℤˣ × ℤˣ ↦ WithBot (WithTop ℤᵒᵈ)) where
  toFun := toHorizontalSum
  invFun := ofHorizontalSum
  left_inv p := by cases p <;> rfl
  right_inv x := by
    rcases x with _ | ⟨⟨sx, sy⟩, y, hbot, htop⟩ | _
    · rfl
    · cases y with
      | bot => exact False.elim (hbot rfl)
      | coe z =>
        cases z with
        | top => exact False.elim (htop rfl)
        | coe c => rfl
    · rfl
  map_rel_iff' {p q} := by
    cases p <;> cases q
    · exact ⟨fun _ => le_rfl, fun _ => bot_le⟩
    · exact ⟨fun _ => bot_le, fun _ => bot_le⟩
    · exact ⟨fun _ => bot_le, fun _ => bot_le⟩
    · constructor
      · intro h; exact False.elim h
      · intro h
        have hsub : (Set.univ : Set (ℤ × ℤ)) ⊆ ∅ := h
        exact False.elim (hsub (show (0, 0) ∈ Set.univ from trivial))
    · exact ⟨fun _ => le_rfl, fun _ => le_top⟩
    · constructor
      · intro h; exact False.elim h
      · intro h
        exact absurd (Set.univ_subset_iff.mp h) (octagonConcretize_ineq_ne_univ _ _ _)
    · constructor
      · intro h; exact False.elim h
      · intro h
        rcases octagonConcretize_ineq_nonempty _ _ _ with ⟨pt, hpt⟩
        exact False.elim (h hpt)
    · exact ⟨fun _ => le_top, fun _ => le_top⟩
    · rename_i sx₁ sy₁ c₁ sx₂ sy₂ c₂
      change toHorizontalSum (.ineq sx₁ sy₁ c₁) ≤ toHorizontalSum (.ineq sx₂ sy₂ c₂) ↔
        OctagonPred.ineq sx₁ sy₁ c₁ ≤ OctagonPred.ineq sx₂ sy₂ c₂
      simp only [toHorizontalSum, HorizontalSum.mid_le_mid_iff, octagonPred_le_iff,
        octagonConcretize_ineq_subset_iff]
      constructor
      · rintro ⟨heq, hle⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, by simpa using hle⟩
      · rintro ⟨rfl, rfl, hc⟩
        exact ⟨rfl, by simpa using hc⟩

/-- **Section 4 (Equator-Fixing Spindle Involution, `main.tex` line 401)**: reflecting each
chain of the spindle `(sx, sy, c) ↦ (sx, sy, -c)` and exchanging `⊥ ↔ ⊤` yields an order-reversing
involutive negation that fixes every equator element `(sx, sy, 0)`. -/
def octagonEquatorNeg : OctagonPred → OctagonPred
  | .bot => .top
  | .top => .bot
  | .ineq sx sy c => .ineq sx sy (-c)

@[simp]
theorem octagonEquatorNeg_bot : octagonEquatorNeg .bot = .top := by
  simp [octagonEquatorNeg]

@[simp]
theorem octagonEquatorNeg_top : octagonEquatorNeg .top = .bot := by
  simp [octagonEquatorNeg]

@[simp]
theorem octagonEquatorNeg_ineq (sx sy : ℤˣ) (c : ℤ) :
    octagonEquatorNeg (.ineq sx sy c) = .ineq sx sy (-c) := by
  simp [octagonEquatorNeg]

theorem octagonEquatorNeg_involutive : Function.Involutive octagonEquatorNeg := by
  intro p
  cases p <;> simp

theorem octagonEquatorNeg_antitone : Antitone octagonEquatorNeg := by
  intro p q hpq
  cases p with
  | bot => rw [octagonEquatorNeg_bot]; exact le_top
  | top =>
    have htop : q = .top := top_le_iff.mp hpq
    subst htop; exact le_rfl
  | ineq sx₁ sy₁ c₁ =>
    cases q with
    | top => rw [octagonEquatorNeg_top]; exact bot_le
    | bot =>
      exfalso
      rcases octagonConcretize_ineq_nonempty sx₁ sy₁ c₁ with ⟨x, hx⟩
      exact hpq hx
    | ineq sx₂ sy₂ c₂ =>
      rcases octagonConcretize_ineq_subset_iff.mp hpq with ⟨rfl, rfl, hc⟩
      simp only [octagonEquatorNeg_ineq, octagonPred_le_iff,
        octagonConcretize_ineq_subset_iff, true_and]
      omega

theorem octagonEquatorNeg_equator (sx sy : ℤˣ) :
    octagonEquatorNeg (.ineq sx sy 0) = .ineq sx sy 0 := by
  simp

/-- The equator-fixing reflection defines an alternative `BoundedInvolutionLattice` structure on
`OctagonPred` (`main.tex` line 401). -/
abbrev octagonEquatorBoundedInvolutionLattice : BoundedInvolutionLattice OctagonPred where
  inv := octagonEquatorNeg
  inv_antitone := fun _ _ h => octagonEquatorNeg_antitone h
  inv_inv := octagonEquatorNeg_involutive

/-- Soundness and completeness of the generated negation logic `L_A` for the octagon abstraction
with respect to `Set (ℤ × ℤ)` (Section 2 & Section 4). -/
theorem octagon_logic_sound_and_complete (φ ψ : Formula OctagonPred octagonNegSig) :
    Derives octagonAbstractAlgebra φ ψ ↔
      evalConcrete octagonConcreteAlgebra octagonConcretize φ ⊆
        evalConcrete octagonConcreteAlgebra octagonConcretize ψ :=
  ⟨soundness_concrete octagonAbstractAlgebra octagonConcreteAlgebra
      octagonOrderEmbedding.monotone octagon_preserves_negSig,
    completeness_concrete octagonAbstractAlgebra octagonConcreteAlgebra
      octagonOrderEmbedding octagon_preserves_negSig⟩

/-- **Section 4 (Lindenbaum–Tarski Isomorphism for Octagons)**: the Lindenbaum–Tarski algebra
of the generated octagon logic is order-isomorphic to `OctagonPred` and commutes with negation. -/
def octagon_lindenbaumOrderIso : OctagonPred ≃o Lindenbaum octagonAbstractAlgebra :=
  lindenbaumOrderIso octagonAbstractAlgebra

theorem octagon_lindenbaumOrderIso_neg (p : OctagonPred) :
    octagon_lindenbaumOrderIso (octagonNeg p) =
      lindenbaumOp₁ octagonAbstractAlgebra () (octagon_lindenbaumOrderIso p) :=
  lindenbaumOrderIso_map_op₁ octagonAbstractAlgebra () p

/-- Joint non-vacuity check on the concrete infinite-domain octagon abstraction: `OctagonPred`,
`octagonOrderEmbedding`, `octagonAbstractAlgebra`, and `octagonConcreteAlgebra` jointly satisfy
all hypotheses of soundness, Lindenbaum–Tarski isomorphism, and completeness in
`LogicGeneration`. -/
theorem octagon_joint_hypotheses_inhabited :
    Monotone octagonConcretize ∧
      PreservesSignature octagonAbstractAlgebra octagonConcreteAlgebra octagonConcretize ∧
      Function.Injective octagonOrderEmbedding :=
  ⟨octagonOrderEmbedding.monotone, octagon_preserves_negSig, octagonOrderEmbedding.injective⟩

end IrreducibilitySpindleAndInstantiation

end Papers.arxiv_2605_26591
