module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Ding, Wolfgang Steiner, Yun Sun,
   "Open dynamical systems in topologically expansive decreasing Lorenz maps", arXiv:2610.03327,
   https://arxiv.org/abs/2610.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_03327/README.md.
-/

public import PaperLib.Dynamics.Circle.ExpandingMap
public import PaperLib.Dynamics.SymbolicDynamics.Entropy

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Symbolic Foundations for Decreasing Lorenz Maps

This module develops, in Lean with standard axioms, the symbolic dynamics foundations for
topologically expansive and general decreasing Lorenz maps over the two-symbol alphabet $\{1, 2\}$:
the alternating lexicographic order on infinite sequences and finite words, cylinders and
compactness of order intervals, decreasing Lorenz shift spaces and admissibility conditions, the
negative-base address map $\pi_{-2} : \{1, 2\}^{\mathbb{N}} \to [0, 1]$, injectivity and strict
monotonicity of $\pi_{-2}$ on admissible shift spaces, and the equivariant projection to the
degree-$(-2)$ circle endomorphism $m_{-2}(\theta) = -2\theta$.

In the source paper, sequences are $1$-indexed ($\omega = \omega_1 \omega_2 \dots$, with odd
positions preserving symbol order and even positions reversing symbol order), whereas Lean
sequences `ℕ → Sym` are $0$-indexed: index `i : ℕ` corresponds to $1$-based position $k = i + 1$,
so `Even i` corresponds to odd $1$-based positions ($u_i < v_i$) and `Odd i` corresponds to even
$1$-based positions ($v_i < u_i$).

## Main declarations

* `Papers.arxiv_2610_03327.Sym`: the two-symbol alphabet $\{1, 2\}$ with its linear order
  (`.one < .two`), `Fintype`, numeric embeddings (`toNat`, `toInt`, `toReal`), discrete topology,
  and discrete uniformity.
* `Papers.arxiv_2610_03327.prefixWord`, `consSym`, `prependWord`, `periodizeSeq`,
  `periodicWord`, `eZero`, `eOne`, `ellZero`, `rZero`: prefix/word operations, periodic
  extensions, and canonical extremal/critical sequences $(12)^\infty$, $(21)^\infty$,
  $1(12)^\infty$, and $2(21)^\infty$.
* `Papers.arxiv_2610_03327.altLt`, `altLe`, `altWordLt`, `altWordLe`: alternating lexicographic
  orders on `ℕ → Sym` and `Fin n → Sym`, parity shift laws, cylinder convexity, openness/closedness
  of rays, and attainment of extrema on nonempty closed subsets.
* `Papers.arxiv_2610_03327.omegaSpace`, `omegaClosedOpen`, `omegaOpenClosed`, `omegaSubshift`,
  `IsSelfAdmissibleLeft`, `IsSelfAdmissibleRight`, `IsWeakAdmissible`, `IsDecreasingAdmissible`:
  shift spaces and admissibility predicates.
* `Papers.arxiv_2610_03327.piNegTwo`, `mNegTwo`, `circleAddr`: negative-base interval address,
  continuity, monotonicity, preimage fibers, injectivity and strict order preservation on
  admissible subshifts, and semiconjugacy with $m_{-2}$ on `UnitAddCircle`.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`):
  - Section 1: `altLt`, `altLe`, `omegaSpace`, `omegaClosedOpen`,
    `omegaOpenClosed`.
  - Section 2: `piNegTwo`, `circleAddr`, `prefixWord`, `prependWord`, `periodizeSeq`, `eZero`,
    `eOne`, `ellZero`, `rZero`.
  - Section 3.1: `mNegTwo`, `mNegTwo_circleAddr`.
  - Section 3.2: `IsDecreasingAdmissible`, address bounds, equality iff
    $(\ell_0, r_0)$, `injOn_piNegTwo_omegaSpace`, `altLt_iff_piNegTwo_lt_of_mem_omegaSpace`.
  - Section 4.1: `IsWeakAdmissible`, `IsSelfAdmissibleLeft`, `IsSelfAdmissibleRight`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Set SymbolicDynamics.FullShift

/-! ### 1. Two-symbol alphabet `Sym` -/

/-- The two-symbol alphabet $\{1, 2\}$ used for coding orbits of decreasing Lorenz maps. -/
inductive Sym : Type | one | two deriving DecidableEq, Repr
/-- Default inhabitant `.one` of `Sym`. -/
instance instInhabitedSym : Inhabited Sym := ⟨.one⟩
/-- Finite enumeration `{.one, .two}` of `Sym`. -/
instance instFintypeSym : Fintype Sym where
  elems := {.one, .two}
  complete s := by cases s <;> simp
@[simp] theorem card_sym : Fintype.card Sym = 2 := by decide
theorem natCard_sym : Nat.card Sym = 2 := by rw [Nat.card_eq_fintype_card, card_sym]

/-- Natural-number value of a symbol in $\{1, 2\}$. -/
def Sym.toNat : Sym → ℕ | .one => 1 | .two => 2
theorem Sym.toNat_def (s : Sym) : s.toNat = match s with | .one => 1 | .two => 2 := rfl
@[simp, grind =] theorem Sym.toNat_one : Sym.one.toNat = 1 := rfl
@[simp, grind =] theorem Sym.toNat_two : Sym.two.toNat = 2 := rfl

/-- Integer value of a symbol in $\{1, 2\}$. -/
def Sym.toInt : Sym → ℤ | .one => 1 | .two => 2
theorem Sym.toInt_def (s : Sym) : s.toInt = match s with | .one => 1 | .two => 2 := rfl
@[simp, grind =] theorem Sym.toInt_one : Sym.one.toInt = 1 := rfl
@[simp, grind =] theorem Sym.toInt_two : Sym.two.toInt = 2 := rfl

/-- Real value of a symbol in $\{1, 2\}$. -/
noncomputable def Sym.toReal : Sym → ℝ | .one => 1 | .two => 2
theorem Sym.toReal_def (s : Sym) : s.toReal = match s with | .one => 1 | .two => 2 := rfl
@[simp, grind =] theorem Sym.toReal_one : Sym.one.toReal = 1 := rfl
@[simp, grind =] theorem Sym.toReal_two : Sym.two.toReal = 2 := rfl

@[simp] theorem Sym.coe_toNat_eq_toInt (s : Sym) : (s.toNat : ℤ) = s.toInt := by cases s <;> rfl
@[simp] theorem Sym.coe_toNat_eq_toReal (s : Sym) : (s.toNat : ℝ) = s.toReal := by cases s <;> simp
@[simp] theorem Sym.coe_toInt_eq_toReal (s : Sym) : (s.toInt : ℝ) = s.toReal := by cases s <;> simp

/-- `Sym.toNat` is injective. -/
theorem Sym.toNat_injective : Function.Injective Sym.toNat := fun a b h ↦ by
  cases a <;> cases b <;> simp_all
/-- `Sym.toInt` is injective. -/
theorem Sym.toInt_injective : Function.Injective Sym.toInt := fun a b h ↦ by
  cases a <;> cases b <;> simp_all
/-- `Sym.toReal` is injective. -/
theorem Sym.toReal_injective : Function.Injective Sym.toReal := fun a b h ↦ by
  cases a <;> cases b <;> norm_num at h <;> rfl

/-- Every symbol has natural value at least $1$. -/
theorem Sym.one_le_toNat (s : Sym) : 1 ≤ s.toNat := by cases s <;> decide
/-- Every symbol has natural value at most $2$. -/
theorem Sym.toNat_le_two (s : Sym) : s.toNat ≤ 2 := by cases s <;> decide
/-- Every symbol has real value at least $1$. -/
theorem Sym.one_le_toReal (s : Sym) : (1 : ℝ) ≤ s.toReal := by cases s <;> norm_num
/-- Every symbol has real value at most $2$. -/
theorem Sym.toReal_le_two (s : Sym) : s.toReal ≤ 2 := by cases s <;> norm_num
/-- Any two symbols differ in integer value (cast to `ℝ`) by at most $1$. -/
theorem Sym.abs_toInt_sub_le_one (a b : Sym) : |(b.toInt - a.toInt : ℝ)| ≤ 1 := by
  cases a <;> cases b <;> norm_num
/-- Any two symbols differ in real value by at most $1$. -/
theorem Sym.abs_toReal_sub_le_one (a b : Sym) : |b.toReal - a.toReal| ≤ 1 := by
  cases a <;> cases b <;> norm_num

/-- Every symbol in `Sym` is either `.one` or `.two`. -/
theorem Sym.eq_one_or_eq_two (s : Sym) : s = .one ∨ s = .two := by cases s <;> simp
theorem Sym.ne_one_iff_eq_two {s : Sym} : s ≠ .one ↔ s = .two := by cases s <;> simp
theorem Sym.ne_two_iff_eq_one {s : Sym} : s ≠ .two ↔ s = .one := by cases s <;> simp

/-- Linear order on `Sym` with `.one < .two`. -/
instance instLinearOrderSym : LinearOrder Sym where
  le a b := a.toNat ≤ b.toNat
  lt a b := a.toNat < b.toNat
  le_refl a := le_refl a.toNat
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ hab hba := Sym.toNat_injective (le_antisymm hab hba)
  le_total a b := le_total a.toNat b.toNat
  toDecidableLE a b := Nat.decLe a.toNat b.toNat
  toDecidableEq := inferInstance
  toDecidableLT a b := Nat.decLt a.toNat b.toNat

@[simp] theorem one_lt_two : Sym.one < Sym.two := by decide
@[simp] theorem not_two_lt_one : ¬ Sym.two < Sym.one := by decide
@[simp] theorem one_le_sym (s : Sym) : Sym.one ≤ s := by cases s <;> decide
@[simp] theorem sym_le_two (s : Sym) : s ≤ Sym.two := by cases s <;> decide
theorem Sym.lt_iff_eq_one_and_eq_two {a b : Sym} : a < b ↔ a = .one ∧ b = .two := by
  cases a <;> cases b <;> decide

/-- Discrete topology on `Sym`. -/
instance instTopologicalSpaceSym : TopologicalSpace Sym := ⊥
/-- `Sym` carries the discrete topology. -/
instance instDiscreteTopologySym : DiscreteTopology Sym := ⟨rfl⟩
/-- Discrete uniformity on `Sym` inducing `instTopologicalSpaceSym`. -/
instance instUniformSpaceSym : UniformSpace Sym := ⊥
/-- `Sym` carries the discrete uniformity. -/
instance instDiscreteUniformitySym : DiscreteUniformity Sym := ⟨rfl⟩

/-! ### 2. Sequence operations and canonical sequences (`ℕ → Sym`) -/

theorem shift_apply_zero (n : ℕ) (u : ℕ → Sym) : shift n u 0 = u n := by simp

/-- Length-`n` prefix word of an infinite sequence `u : ℕ → Sym`. -/
def prefixWord (u : ℕ → Sym) (n : ℕ) : Fin n → Sym := fun i ↦ u i.1
theorem prefixWord_def (u : ℕ → Sym) (n : ℕ) : prefixWord u n = fun i ↦ u i.1 := rfl
@[simp, grind =]
theorem prefixWord_apply (u : ℕ → Sym) (n : ℕ) (i : Fin n) : prefixWord u n i = u i.1 := rfl
theorem prefixWord_eq_iff {u v : ℕ → Sym} {n : ℕ} :
    prefixWord u n = prefixWord v n ↔ ∀ k < n, u k = v k :=
  ⟨fun h k hk ↦ congr_fun h ⟨k, hk⟩, fun h ↦ funext fun i ↦ h i.1 i.2⟩
/-- Extracting the length-`n` prefix word is continuous in the product topology. -/
theorem continuous_prefixWord (n : ℕ) : Continuous (fun u : ℕ → Sym ↦ prefixWord u n) :=
  continuous_pi fun i ↦ continuous_apply i.1

/-- Prepending a single symbol `s : Sym` to an infinite sequence `u : ℕ → Sym`. -/
def consSym (s : Sym) (u : ℕ → Sym) : ℕ → Sym | 0 => s | k + 1 => u k
theorem consSym_def (s : Sym) (u : ℕ → Sym) (k : ℕ) :
    consSym s u k = match k with | 0 => s | k + 1 => u k := rfl
@[simp, grind =] theorem consSym_zero (s : Sym) (u : ℕ → Sym) : consSym s u 0 = s := rfl
@[simp, grind =]
theorem consSym_succ (s : Sym) (u : ℕ → Sym) (k : ℕ) : consSym s u (k + 1) = u k := rfl
theorem shift_one_consSym (s : Sym) (u : ℕ → Sym) : shift 1 (consSym s u) = u := by
  ext k; rw [shift_apply, add_comm]; rfl
@[simp] theorem shift_succ_consSym (n : ℕ) (s : Sym) (u : ℕ → Sym) :
    shift (n + 1) (consSym s u) = shift n u := by
  ext k; rw [shift_apply, shift_apply, show n + 1 + k = (n + k) + 1 by omega, consSym_succ]
@[simp] theorem consSym_head_shift_one (u : ℕ → Sym) : consSym (u 0) (shift 1 u) = u := by
  ext (_ | k)
  · rfl
  · simp [add_comm]
@[simp] theorem consSym_inj {s₁ s₂ : Sym} {u₁ u₂ : ℕ → Sym} :
    consSym s₁ u₁ = consSym s₂ u₂ ↔ s₁ = s₂ ∧ u₁ = u₂ :=
  ⟨fun h ↦ ⟨by simpa using congr_fun h 0, funext fun k ↦ by simpa using congr_fun h (k + 1)⟩,
    fun ⟨hs, hu⟩ ↦ hs ▸ hu ▸ rfl⟩
/-- Prepending a fixed symbol `s` is continuous on `ℕ → Sym`. -/
theorem continuous_consSym (s : Sym) : Continuous (consSym s) :=
  continuous_pi fun | 0 => continuous_const | k + 1 => continuous_apply k

/-- Prepending a finite word `w : Fin n → Sym` to an infinite sequence `u : ℕ → Sym`. -/
def prependWord {n : ℕ} (w : Fin n → Sym) (u : ℕ → Sym) : ℕ → Sym :=
  fun k ↦ if hk : k < n then w ⟨k, hk⟩ else u (k - n)
theorem prependWord_def {n : ℕ} (w : Fin n → Sym) (u : ℕ → Sym) (k : ℕ) :
    prependWord w u k = if hk : k < n then w ⟨k, hk⟩ else u (k - n) := rfl
@[simp] theorem prependWord_lt {n : ℕ} (w : Fin n → Sym) (u : ℕ → Sym) {k : ℕ} (hk : k < n) :
    prependWord w u k = w ⟨k, hk⟩ := dite_eq_left hk
/-- Evaluating `prependWord w u` at an index `k ≥ n` yields `u (k - n)`. -/
theorem prependWord_ge {n : ℕ} (w : Fin n → Sym) (u : ℕ → Sym) {k : ℕ} (hk : n ≤ k) :
    prependWord w u k = u (k - n) := dite_eq_right (not_lt_of_ge hk)
@[simp] theorem prependWord_add {n : ℕ} (w : Fin n → Sym) (u : ℕ → Sym) (k : ℕ) :
    prependWord w u (n + k) = u k := by
  rw [prependWord_ge w u (Nat.le_add_right n k), Nat.add_sub_cancel_left]
@[simp] theorem shift_prependWord {n : ℕ} (w : Fin n → Sym) (u : ℕ → Sym) :
    shift n (prependWord w u) = u := by ext k; simp
@[simp] theorem prefixWord_prependWord {n : ℕ} (w : Fin n → Sym) (u : ℕ → Sym) :
    prefixWord (prependWord w u) n = w := by ext i; simp [i.2]
@[simp] theorem prependWord_prefixWord_shift (u : ℕ → Sym) (n : ℕ) :
    prependWord (prefixWord u n) (shift n u) = u := by
  ext k; by_cases hk : k < n
  · simp [hk]
  · rw [prependWord_ge _ _ (not_lt.mp hk), shift_apply, Nat.add_sub_of_le (not_lt.mp hk)]
@[simp] theorem prependWord_zero (w : Fin 0 → Sym) (u : ℕ → Sym) : prependWord w u = u := by
  ext k; rw [prependWord_ge w u (Nat.zero_le k), Nat.sub_zero]
/-- Prepending a word of length `n + 1` decomposes as `consSym` of its head and tail word. -/
theorem prependWord_succ_consSym {n : ℕ} (w : Fin (n + 1) → Sym) (u : ℕ → Sym) :
    prependWord w u = consSym (w 0) (prependWord (fun i : Fin n ↦ w i.succ) u) := by
  ext (_ | k)
  · simp
  · by_cases hk : k < n
    · simp [Nat.succ_lt_succ hk, hk, Fin.succ]
    · have hge : n ≤ k := not_lt.mp hk
      rw [consSym_succ, prependWord_ge w u (Nat.succ_le_succ hge),
        prependWord_ge _ u hge, Nat.succ_sub_succ]
/-- Prepending a fixed finite word `w` is continuous on `ℕ → Sym`. -/
theorem continuous_prependWord {n : ℕ} (w : Fin n → Sym) : Continuous (prependWord w) := by
  refine continuous_pi fun k ↦ ?_
  by_cases hk : k < n
  · simpa [prependWord_def, hk] using continuous_const
  · simpa [prependWord_def, hk] using continuous_apply (k - n)

/-- Periodic sequence obtained by repeating the first `n` symbols of `u` modulo `n`. -/
def periodizeSeq (u : ℕ → Sym) (n : ℕ) : ℕ → Sym := fun k ↦ u (k % n)
theorem periodizeSeq_def (u : ℕ → Sym) (n : ℕ) : periodizeSeq u n = fun k ↦ u (k % n) := rfl
@[simp, grind =]
theorem periodizeSeq_apply (u : ℕ → Sym) (n k : ℕ) : periodizeSeq u n k = u (k % n) := rfl
@[simp] theorem shift_periodizeSeq_self (u : ℕ → Sym) (n : ℕ) :
    shift n (periodizeSeq u n) = periodizeSeq u n := by ext k; simp [Nat.add_mod_left]
@[simp] theorem prefixWord_periodizeSeq (u : ℕ → Sym) (n : ℕ) :
    prefixWord (periodizeSeq u n) n = prefixWord u n := by ext i; simp [Nat.mod_eq_of_lt i.2]
/-- `periodizeSeq u n` unfolds one period as `prependWord (prefixWord u n) (periodizeSeq u n)`. -/
theorem periodizeSeq_eq_prependWord (u : ℕ → Sym) (n : ℕ) :
    periodizeSeq u n = prependWord (prefixWord u n) (periodizeSeq u n) := by
  conv_lhs => rw [← prependWord_prefixWord_shift (periodizeSeq u n) n]
  rw [prefixWord_periodizeSeq, shift_periodizeSeq_self]

/-- Infinite periodic sequence $w^\infty$ generated by a nonempty finite word `w : Fin n → Sym`. -/
def periodicWord {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Sym) : ℕ → Sym :=
  fun k ↦ w ⟨k % n, Nat.mod_lt k hn⟩
theorem periodicWord_def {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Sym) (k : ℕ) :
    periodicWord hn w k = w ⟨k % n, Nat.mod_lt k hn⟩ := rfl
@[simp, grind =] theorem periodicWord_apply {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Sym) (k : ℕ) :
    periodicWord hn w k = w ⟨k % n, Nat.mod_lt k hn⟩ := rfl
@[simp] theorem periodicWord_prefixWord {n : ℕ} (hn : 1 ≤ n) (u : ℕ → Sym) :
    periodicWord hn (prefixWord u n) = periodizeSeq u n := by ext k; simp
@[simp] theorem shift_periodicWord_self {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Sym) :
    shift n (periodicWord hn w) = periodicWord hn w := by ext k; simp [Nat.add_mod_left]
@[simp] theorem prefixWord_periodicWord {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Sym) :
    prefixWord (periodicWord hn w) n = w := by ext i; simp [Nat.mod_eq_of_lt i.2]
/-- `periodicWord hn w` satisfies the fixed-point equation `w ⌢ w^\infty = w^\infty`. -/
theorem periodicWord_eq_prependWord {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Sym) :
    periodicWord hn w = prependWord w (periodicWord hn w) := by
  conv_lhs => rw [← prependWord_prefixWord_shift (periodicWord hn w) n]
  rw [prefixWord_periodicWord, shift_periodicWord_self]

/-- Lower extremal sequence $(12)^\infty$, minimal in the alternating order, with address $0$. -/
def eZero : ℕ → Sym := fun k ↦ if Even k then .one else .two
theorem eZero_def (k : ℕ) : eZero k = if Even k then .one else .two := rfl
/-- Upper extremal sequence $(21)^\infty$, maximal in the alternating order, with address $1$. -/
def eOne : ℕ → Sym := fun k ↦ if Even k then .two else .one
theorem eOne_def (k : ℕ) : eOne k = if Even k then .two else .one := rfl
/-- Left critical kneading sequence $\ell_0 = 1(12)^\infty$ of the negative doubling map. -/
def ellZero : ℕ → Sym := consSym .one eZero
theorem ellZero_def : ellZero = consSym .one eZero := rfl
/-- Right critical kneading sequence $r_0 = 2(21)^\infty$ of the negative doubling map. -/
def rZero : ℕ → Sym := consSym .two eOne
theorem rZero_def : rZero = consSym .two eOne := rfl

/-- At even indices, `eZero` equals `.one`. -/
theorem eZero_of_even {k : ℕ} (hk : Even k) : eZero k = .one := ite_eq_left hk
/-- At odd indices, `eZero` equals `.two`. -/
theorem eZero_of_odd {k : ℕ} (hk : Odd k) : eZero k = .two :=
  ite_eq_right (Nat.not_even_iff_odd.mpr hk)
/-- At even indices, `eOne` equals `.two`. -/
theorem eOne_of_even {k : ℕ} (hk : Even k) : eOne k = .two := ite_eq_left hk
/-- At odd indices, `eOne` equals `.one`. -/
theorem eOne_of_odd {k : ℕ} (hk : Odd k) : eOne k = .one :=
  ite_eq_right (Nat.not_even_iff_odd.mpr hk)

@[simp] theorem eZero_zero : eZero 0 = .one := rfl
@[simp] theorem eOne_zero : eOne 0 = .two := rfl
@[simp] theorem ellZero_zero : ellZero 0 = .one := rfl
@[simp] theorem rZero_zero : rZero 0 = .two := rfl

@[simp] theorem shift_one_eZero : shift 1 eZero = eOne := by
  ext k; rw [shift_apply, add_comm]
  rcases Nat.even_or_odd k with hk | hk
  · rw [eZero_of_odd hk.add_one, eOne_of_even hk]
  · rw [eZero_of_even hk.add_one, eOne_of_odd hk]
@[simp] theorem shift_one_eOne : shift 1 eOne = eZero := by
  ext k; rw [shift_apply, add_comm]
  rcases Nat.even_or_odd k with hk | hk
  · rw [eOne_of_odd hk.add_one, eZero_of_even hk]
  · rw [eOne_of_even hk.add_one, eZero_of_odd hk]

/-- `eZero` decomposes as `consSym .one eOne`. -/
theorem eZero_eq_consSym : eZero = consSym .one eOne := by
  rw [← shift_one_eZero, ← eZero_zero, consSym_head_shift_one]
/-- `eOne` decomposes as `consSym .two eZero`. -/
theorem eOne_eq_consSym : eOne = consSym .two eZero := by
  rw [← shift_one_eOne, ← eOne_zero, consSym_head_shift_one]
@[simp] theorem shift_one_ellZero : shift 1 ellZero = eZero := shift_one_consSym .one eZero
@[simp] theorem shift_one_rZero : shift 1 rZero = eOne := shift_one_consSym .two eOne

/-- Every shift of `eZero` is either `eZero` or `eOne`. -/
theorem shift_eZero_eq_or (n : ℕ) : shift n eZero = eZero ∨ shift n eZero = eOne := by
  induction n with
  | zero => exact Or.inl (shift_zero eZero)
  | succ n ih =>
    rw [shift_add]; rcases ih with h | h <;> rw [h]
    · exact Or.inr shift_one_eZero
    · exact Or.inl shift_one_eOne
/-- Every shift of `eOne` is either `eZero` or `eOne`. -/
theorem shift_eOne_eq_or (n : ℕ) : shift n eOne = eZero ∨ shift n eOne = eOne := by
  have h := shift_eZero_eq_or (n + 1); rwa [add_comm, shift_add, shift_one_eZero] at h
/-- `eZero` and `eOne` are distinct sequences. -/
theorem eZero_ne_eOne : eZero ≠ eOne := fun h ↦ by have := congr_fun h 0; simp at this
/-- `ellZero` and `rZero` are distinct sequences. -/
theorem ellZero_ne_rZero : ellZero ≠ rZero := fun h ↦ by have := congr_fun h 0; simp at this

/-! ### 3. Alternating lexicographic order -/

private def altStepLt (k : ℕ) (a b : Sym) : Prop := (Even k ∧ a < b) ∨ (Odd k ∧ b < a)
private theorem altStepLt_irrefl (k : ℕ) (a : Sym) : ¬ altStepLt k a a := by
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact lt_irrefl a h
private theorem altStepLt_asymm (k : ℕ) {a b : Sym} (hab : altStepLt k a b) :
    ¬ altStepLt k b a := by
  rintro (⟨he, hba⟩ | ⟨ho, hab'⟩)
  · exact hab.elim (fun h ↦ lt_asymm h.2 hba) (fun h ↦ Nat.not_even_iff_odd.mpr h.1 he)
  · exact hab.elim (fun h ↦ Nat.not_even_iff_odd.mpr ho h.1) (fun h ↦ lt_asymm h.2 hab')
private theorem altStepLt_trans (k : ℕ) {a b c : Sym}
    (hab : altStepLt k a b) (hbc : altStepLt k b c) : altStepLt k a c := by
  rcases hab with ⟨he, hab⟩ | ⟨ho, hba⟩
  · exact hbc.elim (fun h ↦ Or.inl ⟨he, lt_trans hab h.2⟩)
      (fun h ↦ (Nat.not_even_iff_odd.mpr h.1 he).elim)
  · exact hbc.elim (fun h ↦ (Nat.not_even_iff_odd.mpr ho h.1).elim)
      (fun h ↦ Or.inr ⟨ho, lt_trans h.2 hba⟩)
private theorem altStepLt_trichotomous (k : ℕ) (a b : Sym) :
    a = b ∨ altStepLt k a b ∨ altStepLt k b a := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (Nat.even_or_odd k).elim (fun he ↦ Or.inr (Or.inl (Or.inl ⟨he, hab⟩)))
      (fun ho ↦ Or.inr (Or.inr (Or.inr ⟨ho, hab⟩)))
  · exact Or.inl rfl
  · exact (Nat.even_or_odd k).elim (fun he ↦ Or.inr (Or.inr (Or.inl ⟨he, hba⟩)))
      (fun ho ↦ Or.inr (Or.inl (Or.inr ⟨ho, hba⟩)))

/-- Strict alternating lexicographic order $u \prec v$ on `ℕ → Sym`: at the first index `k` where
`u` and `v` differ, `u k < v k` if `Even k` and `v k < u k` if `Odd k`. -/
def altLt (u v : ℕ → Sym) : Prop :=
  ∃ k : ℕ, (∀ j < k, u j = v j) ∧ ((Even k ∧ u k < v k) ∨ (Odd k ∧ v k < u k))
theorem altLt_def (u v : ℕ → Sym) :
    altLt u v ↔ ∃ k : ℕ, (∀ j < k, u j = v j) ∧ ((Even k ∧ u k < v k) ∨ (Odd k ∧ v k < u k)) :=
  Iff.rfl
/-- Nonstrict alternating lexicographic order $u \preceq v$ on `ℕ → Sym`. -/
def altLe (u v : ℕ → Sym) : Prop := u = v ∨ altLt u v
theorem altLe_def (u v : ℕ → Sym) : altLe u v ↔ u = v ∨ altLt u v := Iff.rfl

/-- Strict alternating lexicographic order on finite words `Fin n → Sym`. -/
def altWordLt {n : ℕ} (w₁ w₂ : Fin n → Sym) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j < i → w₁ j = w₂ j) ∧
    ((Even i.1 ∧ w₁ i < w₂ i) ∨ (Odd i.1 ∧ w₂ i < w₁ i))
theorem altWordLt_def {n : ℕ} (w₁ w₂ : Fin n → Sym) :
    altWordLt w₁ w₂ ↔ ∃ i : Fin n, (∀ j : Fin n, j < i → w₁ j = w₂ j) ∧
      ((Even i.1 ∧ w₁ i < w₂ i) ∨ (Odd i.1 ∧ w₂ i < w₁ i)) := Iff.rfl
/-- Nonstrict alternating lexicographic order on finite words `Fin n → Sym`. -/
def altWordLe {n : ℕ} (w₁ w₂ : Fin n → Sym) : Prop := w₁ = w₂ ∨ altWordLt w₁ w₂
theorem altWordLe_def {n : ℕ} (w₁ w₂ : Fin n → Sym) :
    altWordLe w₁ w₂ ↔ w₁ = w₂ ∨ altWordLt w₁ w₂ := Iff.rfl

/-- Computable decidability of `altWordLt` on finite words. -/
instance instDecidableRelAltWordLt {n : ℕ} : DecidableRel (@altWordLt n) :=
  fun w₁ w₂ ↦
    inferInstanceAs (Decidable (∃ i : Fin n, (∀ j : Fin n, j < i → w₁ j = w₂ j) ∧
      ((Even i.1 ∧ w₁ i < w₂ i) ∨ (Odd i.1 ∧ w₂ i < w₁ i))))
/-- Computable decidability of `altWordLe` on finite words. -/
instance instDecidableRelAltWordLe {n : ℕ} : DecidableRel (@altWordLe n) :=
  fun w₁ w₂ ↦ inferInstanceAs (Decidable (w₁ = w₂ ∨ altWordLt w₁ w₂))

/-- `altLt` is irreflexive. -/
theorem altLt_irrefl (u : ℕ → Sym) : ¬ altLt u u := fun ⟨k, _, hk⟩ ↦ altStepLt_irrefl k (u k) hk
/-- `altLt` is asymmetric. -/
theorem altLt_asymm {u v : ℕ → Sym} (huv : altLt u v) : ¬ altLt v u := by
  obtain ⟨k₁, heq₁, hk₁⟩ := huv; rintro ⟨k₂, heq₂, hk₂⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact altStepLt_irrefl k₁ (u k₁) (heq₂ k₁ hlt ▸ hk₁)
  · exact altStepLt_asymm k₁ hk₁ hk₂
  · exact altStepLt_irrefl k₂ (v k₂) (heq₁ k₂ hgt ▸ hk₂)
/-- `altLt` is transitive. -/
theorem altLt_trans {u v w : ℕ → Sym} (huv : altLt u v) (hvw : altLt v w) : altLt u w := by
  obtain ⟨k₁, heq₁, hk₁⟩ := huv; obtain ⟨k₂, heq₂, hk₂⟩ := hvw
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact ⟨k₁, fun j hj ↦ (heq₁ j hj).trans (heq₂ j (hj.trans hlt)), by rwa [← heq₂ k₁ hlt]⟩
  · exact ⟨k₁, fun j hj ↦ (heq₁ j hj).trans (heq₂ j hj), altStepLt_trans k₁ hk₁ hk₂⟩
  · exact ⟨k₂, fun j hj ↦ (heq₁ j (hj.trans hgt)).trans (heq₂ j hj), by rwa [heq₁ k₂ hgt]⟩
/-- `altLt` is trichotomous on `ℕ → Sym`. -/
theorem altLt_trichotomous (u v : ℕ → Sym) : u = v ∨ altLt u v ∨ altLt v u := by
  classical
  by_cases h : u = v
  · exact Or.inl h
  · have hex : ∃ k : ℕ, u k ≠ v k := Function.ne_iff.mp h
    let k := Nat.find hex
    have hk_min : ∀ j < k, u j = v j := fun j hj ↦ not_ne_iff.mp (Nat.find_min hex hj)
    rcases altStepLt_trichotomous k (u k) (v k) with heq | huv | hvu
    · exact (Nat.find_spec hex heq).elim
    · exact Or.inr (Or.inl ⟨k, hk_min, huv⟩)
    · exact Or.inr (Or.inr ⟨k, fun j hj ↦ (hk_min j hj).symm, hvu⟩)

@[simp] theorem altLe_refl (u : ℕ → Sym) : altLe u u := Or.inl rfl
/-- Every strict inequality `altLt u v` implies `altLe u v`. -/
theorem altLe_of_altLt {u v : ℕ → Sym} (h : altLt u v) : altLe u v := Or.inr h
/-- `altLe` is antisymmetric. -/
theorem altLe_antisymm {u v : ℕ → Sym} (huv : altLe u v) (hvu : altLe v u) : u = v := by
  rcases huv with rfl | huv
  · rfl
  · exact hvu.elim Eq.symm fun hvu ↦ (altLt_asymm huv hvu).elim
/-- Strict-nonstrict transitivity: `altLt u v` and `altLe v w` imply `altLt u w`. -/
theorem altLt_of_altLt_of_altLe {u v w : ℕ → Sym} (huv : altLt u v) (hvw : altLe v w) :
    altLt u w := hvw.elim (fun h ↦ h ▸ huv) (altLt_trans huv)
/-- Nonstrict-strict transitivity: `altLe u v` and `altLt v w` imply `altLt u w`. -/
theorem altLt_of_altLe_of_altLt {u v w : ℕ → Sym} (huv : altLe u v) (hvw : altLt v w) :
    altLt u w := huv.elim (fun h ↦ h.symm ▸ hvw) fun huv ↦ altLt_trans huv hvw
/-- `altLe` is transitive. -/
theorem altLe_trans {u v w : ℕ → Sym} (huv : altLe u v) (hvw : altLe v w) : altLe u w :=
  huv.elim (fun h ↦ h.symm ▸ hvw) fun huv ↦ altLe_of_altLt (altLt_of_altLt_of_altLe huv hvw)
/-- `altLe` is total on `ℕ → Sym`. -/
theorem altLe_total (u v : ℕ → Sym) : altLe u v ∨ altLe v u := by
  rcases altLt_trichotomous u v with rfl | huv | hvu
  · exact Or.inl (altLe_refl u)
  · exact Or.inl (Or.inr huv)
  · exact Or.inr (Or.inr hvu)
theorem not_altLt_iff_altLe {u v : ℕ → Sym} : ¬ altLt u v ↔ altLe v u := by
  refine ⟨fun h ↦ ?_, fun h huv ↦ altLt_irrefl u (altLt_of_altLt_of_altLe huv h)⟩
  rcases altLt_trichotomous u v with rfl | huv | hvu
  · exact altLe_refl u
  · exact (h huv).elim
  · exact Or.inr hvu
theorem not_altLe_iff_altLt {u v : ℕ → Sym} : ¬ altLe u v ↔ altLt v u := by
  rw [← not_altLt_iff_altLe, Classical.not_not]
theorem altLt_iff_altLe_and_ne {u v : ℕ → Sym} : altLt u v ↔ altLe u v ∧ u ≠ v :=
  ⟨fun h ↦ ⟨Or.inr h, fun heq ↦ altLt_irrefl u (heq ▸ h)⟩,
    fun ⟨h, hne⟩ ↦ h.elim (fun e ↦ (hne e).elim) id⟩

theorem altWordLt_iff_altLt_prependWord {n : ℕ} (w₁ w₂ : Fin n → Sym) (z : ℕ → Sym) :
    altWordLt w₁ w₂ ↔ altLt (prependWord w₁ z) (prependWord w₂ z) := by
  refine ⟨fun ⟨i, heq, hi⟩ ↦ ⟨i.1, fun j hj ↦ ?_, ?_⟩, fun ⟨k, heq, hk⟩ ↦ ?_⟩
  · have hjn : j < n := hj.trans i.2
    simpa [prependWord_lt w₁ z hjn, prependWord_lt w₂ z hjn] using heq ⟨j, hjn⟩ hj
  · simpa [prependWord_lt w₁ z i.2, prependWord_lt w₂ z i.2] using hi
  · by_cases hkn : k < n
    · exact ⟨⟨k, hkn⟩,
        fun j hj ↦ by simpa [prependWord_lt w₁ z j.2, prependWord_lt w₂ z j.2] using heq j.1 hj,
        by simpa [prependWord_lt w₁ z hkn, prependWord_lt w₂ z hkn] using hk⟩
    · rw [prependWord_ge w₁ z (not_lt.mp hkn), prependWord_ge w₂ z (not_lt.mp hkn)] at hk
      exact (altStepLt_irrefl k _ hk).elim
theorem altWordLe_iff_altLe_prependWord {n : ℕ} (w₁ w₂ : Fin n → Sym) (z : ℕ → Sym) :
    altWordLe w₁ w₂ ↔ altLe (prependWord w₁ z) (prependWord w₂ z) := by
  rw [altWordLe_def, altLe_def, altWordLt_iff_altLt_prependWord w₁ w₂ z]
  exact or_congr ⟨fun h ↦ h ▸ rfl, fun h ↦ by simpa using congr_arg (fun u ↦ prefixWord u n) h⟩
    Iff.rfl

/-- `altWordLt` is irreflexive. -/
theorem altWordLt_irrefl {n : ℕ} (w : Fin n → Sym) : ¬ altWordLt w w := by
  rw [altWordLt_iff_altLt_prependWord w w eZero]; exact altLt_irrefl _
/-- `altWordLt` is asymmetric. -/
theorem altWordLt_asymm {n : ℕ} {w₁ w₂ : Fin n → Sym} (h : altWordLt w₁ w₂) :
    ¬ altWordLt w₂ w₁ := by
  rw [altWordLt_iff_altLt_prependWord _ _ eZero] at h ⊢; exact altLt_asymm h
/-- `altWordLt` is transitive. -/
theorem altWordLt_trans {n : ℕ} {w₁ w₂ w₃ : Fin n → Sym}
    (h₁₂ : altWordLt w₁ w₂) (h₂₃ : altWordLt w₂ w₃) : altWordLt w₁ w₃ := by
  rw [altWordLt_iff_altLt_prependWord _ _ eZero] at h₁₂ h₂₃ ⊢; exact altLt_trans h₁₂ h₂₃
/-- `altWordLt` is trichotomous on `Fin n → Sym`. -/
theorem altWordLt_trichotomous {n : ℕ} (w₁ w₂ : Fin n → Sym) :
    w₁ = w₂ ∨ altWordLt w₁ w₂ ∨ altWordLt w₂ w₁ := by
  rw [altWordLt_iff_altLt_prependWord w₁ w₂ eZero, altWordLt_iff_altLt_prependWord w₂ w₁ eZero]
  rcases altLt_trichotomous (prependWord w₁ eZero) (prependWord w₂ eZero) with h | h | h
  · exact Or.inl (by simpa using congr_arg (fun u ↦ prefixWord u n) h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

@[simp] theorem altWordLe_refl {n : ℕ} (w : Fin n → Sym) : altWordLe w w := Or.inl rfl
/-- `altWordLt` implies `altWordLe`. -/
theorem altWordLe_of_altWordLt {n : ℕ} {w₁ w₂ : Fin n → Sym} (h : altWordLt w₁ w₂) :
    altWordLe w₁ w₂ := Or.inr h
/-- `altWordLe` is antisymmetric. -/
theorem altWordLe_antisymm {n : ℕ} {w₁ w₂ : Fin n → Sym}
    (h₁₂ : altWordLe w₁ w₂) (h₂₁ : altWordLe w₂ w₁) : w₁ = w₂ := by
  rw [altWordLe_iff_altLe_prependWord _ _ eZero] at h₁₂ h₂₁
  simpa using congr_arg (fun u ↦ prefixWord u n) (altLe_antisymm h₁₂ h₂₁)
/-- `altWordLe` is transitive. -/
theorem altWordLe_trans {n : ℕ} {w₁ w₂ w₃ : Fin n → Sym}
    (h₁₂ : altWordLe w₁ w₂) (h₂₃ : altWordLe w₂ w₃) : altWordLe w₁ w₃ := by
  rw [altWordLe_iff_altLe_prependWord _ _ eZero] at h₁₂ h₂₃ ⊢; exact altLe_trans h₁₂ h₂₃
/-- `altWordLt` followed by `altWordLe` yields `altWordLt`. -/
theorem altWordLt_of_altWordLt_of_altWordLe {n : ℕ} {w₁ w₂ w₃ : Fin n → Sym}
    (h₁₂ : altWordLt w₁ w₂) (h₂₃ : altWordLe w₂ w₃) : altWordLt w₁ w₃ := by
  rw [altWordLt_iff_altLt_prependWord _ _ eZero] at h₁₂ ⊢
  rw [altWordLe_iff_altLe_prependWord _ _ eZero] at h₂₃
  exact altLt_of_altLt_of_altLe h₁₂ h₂₃
/-- `altWordLe` followed by `altWordLt` yields `altWordLt`. -/
theorem altWordLt_of_altWordLe_of_altWordLt {n : ℕ} {w₁ w₂ w₃ : Fin n → Sym}
    (h₁₂ : altWordLe w₁ w₂) (h₂₃ : altWordLt w₂ w₃) : altWordLt w₁ w₃ := by
  rw [altWordLe_iff_altLe_prependWord _ _ eZero] at h₁₂
  rw [altWordLt_iff_altLt_prependWord _ _ eZero] at h₂₃ ⊢
  exact altLt_of_altLe_of_altLt h₁₂ h₂₃
/-- `altWordLe` is total on `Fin n → Sym`. -/
theorem altWordLe_total {n : ℕ} (w₁ w₂ : Fin n → Sym) : altWordLe w₁ w₂ ∨ altWordLe w₂ w₁ := by
  rw [altWordLe_iff_altLe_prependWord w₁ w₂ eZero, altWordLe_iff_altLe_prependWord w₂ w₁ eZero]
  exact altLe_total _ _
theorem not_altWordLt_iff_altWordLe {n : ℕ} {w₁ w₂ : Fin n → Sym} :
    ¬ altWordLt w₁ w₂ ↔ altWordLe w₂ w₁ := by
  rw [altWordLt_iff_altLt_prependWord _ _ eZero, altWordLe_iff_altLe_prependWord _ _ eZero,
    not_altLt_iff_altLe]
theorem not_altWordLe_iff_altWordLt {n : ℕ} {w₁ w₂ : Fin n → Sym} :
    ¬ altWordLe w₁ w₂ ↔ altWordLt w₂ w₁ := by
  rw [altWordLe_iff_altLe_prependWord _ _ eZero, altWordLt_iff_altLt_prependWord _ _ eZero,
    not_altLe_iff_altLt]
theorem altWordLt_iff_altWordLe_and_ne {n : ℕ} {w₁ w₂ : Fin n → Sym} :
    altWordLt w₁ w₂ ↔ altWordLe w₁ w₂ ∧ w₁ ≠ w₂ :=
  ⟨fun h ↦ ⟨Or.inr h, fun heq ↦ altWordLt_irrefl w₁ (heq ▸ h)⟩,
    fun ⟨h, hne⟩ ↦ h.elim (fun e ↦ (hne e).elim) id⟩

/-- Strict prefix-word inequality `altWordLt (prefixWord u n) (prefixWord v n)` implies
`altLt u v`. -/
theorem altLt_of_altWordLt_prefixWord {u v : ℕ → Sym} {n : ℕ}
    (h : altWordLt (prefixWord u n) (prefixWord v n)) : altLt u v := by
  obtain ⟨i, heq, hi⟩ := h
  exact ⟨i.1, fun j hj ↦ heq ⟨j, hj.trans i.2⟩ hj, hi⟩
/-- `altLe u v` implies `altWordLe (prefixWord u n) (prefixWord v n)` for every `n`. -/
theorem altWordLe_prefixWord_of_altLe {u v : ℕ → Sym} (h : altLe u v) (n : ℕ) :
    altWordLe (prefixWord u n) (prefixWord v n) := by
  rcases h with rfl | ⟨k, heq, hk⟩
  · exact altWordLe_refl _
  · by_cases hkn : k < n
    · exact Or.inr ⟨⟨k, hkn⟩, fun j hj ↦ heq j.1 hj, hk⟩
    · exact Or.inl (prefixWord_eq_iff.mpr fun j hj ↦ heq j (hj.trans_le (not_lt.mp hkn)))
/-- If `altLt u v` and `u k ≠ v k` for some `k < n`, then `prefixWord u n` strictly precedes
`prefixWord v n`. -/
theorem altWordLt_prefixWord_of_lt {u v : ℕ → Sym} {k n : ℕ}
    (h : altLt u v) (hk : k < n) (hne : u k ≠ v k) :
    altWordLt (prefixWord u n) (prefixWord v n) :=
  altWordLt_iff_altWordLe_and_ne.mpr
    ⟨altWordLe_prefixWord_of_altLe (altLe_of_altLt h) n,
      fun heq ↦ hne (prefixWord_eq_iff.mp heq k hk)⟩

private theorem even_of_odd_succ {k : ℕ} (h : Odd (k + 1)) : Even k :=
  (Nat.even_or_odd k).elim id fun ho ↦ (Nat.not_even_iff_odd.mpr h ho.add_one).elim
private theorem odd_of_even_succ {k : ℕ} (h : Even (k + 1)) : Odd k :=
  (Nat.even_or_odd k).elim (fun he ↦ (Nat.not_even_iff_odd.mpr he.add_one h).elim) id

@[simp] theorem altLt_consSym_iff (s : Sym) (u v : ℕ → Sym) :
    altLt (consSym s u) (consSym s v) ↔ altLt v u := by
  refine ⟨?_, fun ⟨k, heq, hk⟩ ↦ ⟨k + 1, fun j hj ↦ ?_, ?_⟩⟩
  · rintro ⟨_ | k, heq, hk⟩
    · exact (altStepLt_irrefl 0 s hk).elim
    · exact ⟨k, fun j hj ↦ (heq (j + 1) (Nat.succ_lt_succ hj)).symm,
        hk.elim (fun h ↦ Or.inr ⟨odd_of_even_succ h.1, h.2⟩)
          (fun h ↦ Or.inl ⟨even_of_odd_succ h.1, h.2⟩)⟩
  · cases j with
    | zero => rfl
    | succ j => exact (heq j (Nat.lt_of_succ_lt_succ hj)).symm
  · exact hk.elim (fun h ↦ Or.inr ⟨h.1.add_one, h.2⟩) (fun h ↦ Or.inl ⟨h.1.add_one, h.2⟩)
@[simp] theorem altLe_consSym_iff (s : Sym) (u v : ℕ → Sym) :
    altLe (consSym s u) (consSym s v) ↔ altLe v u := by
  rw [altLe_def, altLe_def, consSym_inj, altLt_consSym_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, h⟩ ↦ Or.inl h.symm) Or.inr,
    fun h ↦ h.elim (fun h ↦ Or.inl ⟨rfl, h.symm⟩) Or.inr⟩

theorem altLt_prependWord_iff_of_even {n : ℕ} (hn : Even n) (w : Fin n → Sym) (u v : ℕ → Sym) :
    altLt (prependWord w u) (prependWord w v) ↔ altLt u v := by
  refine ⟨?_, fun ⟨k, heq, hk⟩ ↦ ⟨n + k, fun j hj ↦ ?_, ?_⟩⟩
  · rintro ⟨k, heq, hk⟩
    by_cases hkn : k < n
    · rw [prependWord_lt w u hkn, prependWord_lt w v hkn] at hk
      exact (altStepLt_irrefl k _ hk).elim
    · have hge : n ≤ k := not_lt.mp hkn
      refine ⟨k - n, fun j hj ↦ by simpa [prependWord_add] using heq (n + j) (by omega), ?_⟩
      rw [prependWord_ge w u hge, prependWord_ge w v hge] at hk
      have hk_eq : k = n + (k - n) := (Nat.add_sub_of_le hge).symm
      rcases hk with ⟨he, hlt⟩ | ⟨ho, hlt⟩
      · rw [hk_eq, Nat.even_add] at he; exact Or.inl ⟨he.mp hn, hlt⟩
      · refine Or.inr ⟨?_, hlt⟩
        rcases Nat.even_or_odd (k - n) with he' | ho'
        · exact (Nat.not_even_iff_odd.mpr ho (hk_eq ▸ hn.add he')).elim
        · exact ho'
  · by_cases hjn : j < n
    · simp [hjn]
    · rw [prependWord_ge w u (not_lt.mp hjn), prependWord_ge w v (not_lt.mp hjn)]
      exact heq (j - n) (by omega)
  · simp only [prependWord_add]
    exact hk.elim (fun h ↦ Or.inl ⟨hn.add h.1, h.2⟩) (fun h ↦ Or.inr ⟨Even.add_odd hn h.1, h.2⟩)
theorem altLe_prependWord_iff_of_even {n : ℕ} (hn : Even n) (w : Fin n → Sym) (u v : ℕ → Sym) :
    altLe (prependWord w u) (prependWord w v) ↔ altLe u v := by
  rw [altLe_def, altLe_def, altLt_prependWord_iff_of_even hn]
  exact or_congr ⟨fun h ↦ by simpa using congr_arg (shift n) h, fun h ↦ h ▸ rfl⟩ Iff.rfl
theorem altLt_prependWord_iff_of_odd {n : ℕ} (hn : Odd n) (w : Fin n → Sym) (u v : ℕ → Sym) :
    altLt (prependWord w u) (prependWord w v) ↔ altLt v u := by
  obtain ⟨m, rfl⟩ := hn
  rw [prependWord_succ_consSym w u, prependWord_succ_consSym w v, altLt_consSym_iff,
    altLt_prependWord_iff_of_even (even_two_mul m)]
theorem altLe_prependWord_iff_of_odd {n : ℕ} (hn : Odd n) (w : Fin n → Sym) (u v : ℕ → Sym) :
    altLe (prependWord w u) (prependWord w v) ↔ altLe v u := by
  rw [altLe_def, altLe_def, altLt_prependWord_iff_of_odd hn]
  exact or_congr ⟨fun h ↦ by simpa using (congr_arg (shift n) h).symm, fun h ↦ h ▸ rfl⟩ Iff.rfl

/-- Every sequence beginning with `.one` strictly precedes every sequence beginning with `.two`. -/
theorem altLt_of_head_one_two {u v : ℕ → Sym} (hu : u 0 = .one) (hv : v 0 = .two) : altLt u v :=
  ⟨0, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, Or.inl ⟨Even.zero, by simp [hu, hv]⟩⟩
/-- `eZero` is the global minimum of `ℕ → Sym` in the alternating order. -/
theorem altLe_eZero (u : ℕ → Sym) : altLe eZero u := by
  rw [← not_altLt_iff_altLe]
  rintro ⟨k, _, ⟨he, hlt⟩ | ⟨ho, hlt⟩⟩
  · rw [eZero_of_even he] at hlt; exact not_lt_of_ge (one_le_sym (u k)) hlt
  · rw [eZero_of_odd ho] at hlt; exact not_lt_of_ge (sym_le_two (u k)) hlt
/-- `eOne` is the global maximum of `ℕ → Sym` in the alternating order. -/
theorem altLe_eOne (u : ℕ → Sym) : altLe u eOne := by
  rw [← not_altLt_iff_altLe]
  rintro ⟨k, _, ⟨he, hlt⟩ | ⟨ho, hlt⟩⟩
  · rw [eOne_of_even he] at hlt; exact not_lt_of_ge (sym_le_two (u k)) hlt
  · rw [eOne_of_odd ho] at hlt; exact not_lt_of_ge (one_le_sym (u k)) hlt
@[simp] theorem not_altLt_eZero (u : ℕ → Sym) : ¬ altLt u eZero :=
  not_altLt_iff_altLe.mpr (altLe_eZero u)
@[simp] theorem not_altLt_eOne (u : ℕ → Sym) : ¬ altLt eOne u :=
  not_altLt_iff_altLe.mpr (altLe_eOne u)
/-- `ellZero` is the largest sequence in `ℕ → Sym` beginning with `.one`. -/
theorem altLe_ellZero_of_head_one {u : ℕ → Sym} (hu : u 0 = .one) : altLe u ellZero := by
  rw [← consSym_head_shift_one u, hu, ellZero_def, altLe_consSym_iff]
  exact altLe_eZero (shift 1 u)
/-- `rZero` is the smallest sequence in `ℕ → Sym` beginning with `.two`. -/
theorem altLe_rZero_of_head_two {u : ℕ → Sym} (hu : u 0 = .two) : altLe rZero u := by
  rw [← consSym_head_shift_one u, hu, rZero_def, altLe_consSym_iff]
  exact altLe_eOne (shift 1 u)
/-- `ellZero` strictly precedes `rZero` in the alternating order. -/
theorem altLt_ellZero_rZero : altLt ellZero rZero := altLt_of_head_one_two ellZero_zero rZero_zero
/-- No sequence lies strictly between `ellZero` and `rZero` in the alternating order. -/
theorem not_exists_altLt_between_ellZero_rZero : ¬ ∃ u, altLt ellZero u ∧ altLt u rZero := by
  rintro ⟨u, h₁, h₂⟩
  rcases Sym.eq_one_or_eq_two (u 0) with hu0 | hu0
  · exact not_altLt_iff_altLe.mpr (altLe_ellZero_of_head_one hu0) h₁
  · exact not_altLt_iff_altLe.mpr (altLe_rZero_of_head_two hu0) h₂

/-- `altLt u v` is locally constant with respect to a sufficiently long prefix length `M`. -/
theorem exists_prefix_of_altLt {u v : ℕ → Sym} (h : altLt u v) :
    ∃ M : ℕ, ∀ u' v' : ℕ → Sym,
      prefixWord u' M = prefixWord u M → prefixWord v' M = prefixWord v M → altLt u' v' := by
  obtain ⟨k, heq, hk⟩ := h
  refine ⟨k + 1, fun u' v' hu' hv' ↦ ⟨k, fun j hj ↦ ?_, ?_⟩⟩
  · rw [prefixWord_eq_iff.mp hu' j (hj.trans (Nat.lt_succ_self k)),
      prefixWord_eq_iff.mp hv' j (hj.trans (Nat.lt_succ_self k)), heq j hj]
  · rw [prefixWord_eq_iff.mp hu' k (Nat.lt_succ_self k),
      prefixWord_eq_iff.mp hv' k (Nat.lt_succ_self k)]
    exact hk
/-- Cylinder convexity: if `u ≼ x ≼ v` and `u, v` share a prefix of length `N`, so does `x`. -/
theorem prefixWord_eq_of_altLe_of_prefixWord_eq {u x v : ℕ → Sym} {N : ℕ}
    (hux : altLe u x) (hxv : altLe x v) (huv : prefixWord u N = prefixWord v N) :
    prefixWord x N = prefixWord u N :=
  altWordLe_antisymm
    (huv ▸ altWordLe_prefixWord_of_altLe hxv N) (altWordLe_prefixWord_of_altLe hux N)

/-- Every open initial ray `{u | altLt u a}` is open in the product topology on `ℕ → Sym`. -/
theorem isOpen_altLt_left (a : ℕ → Sym) : IsOpen {u | altLt u a} := by
  rw [isOpen_iff_forall_mem_open]; intro u hu
  obtain ⟨M, hM⟩ := exists_prefix_of_altLt hu
  exact ⟨(fun u' ↦ prefixWord u' M) ⁻¹' {prefixWord u M}, fun u' hu' ↦ hM u' a hu' rfl,
    (isOpen_discrete ({prefixWord u M})).preimage (continuous_prefixWord M), rfl⟩
/-- Every open final ray `{u | altLt b u}` is open in the product topology on `ℕ → Sym`. -/
theorem isOpen_altLt_right (b : ℕ → Sym) : IsOpen {u | altLt b u} := by
  rw [isOpen_iff_forall_mem_open]; intro u hu
  obtain ⟨M, hM⟩ := exists_prefix_of_altLt hu
  exact ⟨(fun u' ↦ prefixWord u' M) ⁻¹' {prefixWord u M}, fun u' hu' ↦ hM b u' rfl hu',
    (isOpen_discrete ({prefixWord u M})).preimage (continuous_prefixWord M), rfl⟩
/-- Every closed initial ray `{u | altLe u a}` is closed in `ℕ → Sym`. -/
theorem isClosed_altLe_left (a : ℕ → Sym) : IsClosed {u | altLe u a} := by
  convert (isOpen_altLt_right a).isClosed_compl using 1
  ext u; simp [Set.mem_ofPred_eq, not_altLt_iff_altLe]
/-- Every closed final ray `{u | altLe b u}` is closed in `ℕ → Sym`. -/
theorem isClosed_altLe_right (b : ℕ → Sym) : IsClosed {u | altLe b u} := by
  convert (isOpen_altLt_left b).isClosed_compl using 1
  ext u; simp [Set.mem_ofPred_eq, not_altLt_iff_altLe]
/-- Every closed alternating-order interval `{u | altLe a u ∧ altLe u b}` is closed in `ℕ → Sym`. -/
theorem isClosed_altIcc (a b : ℕ → Sym) : IsClosed {u | altLe a u ∧ altLe u b} :=
  (isClosed_altLe_right a).inter (isClosed_altLe_left b)

private theorem exists_finset_rel_min {α ι : Type*} (r : α → α → Prop)
    (hrefl : ∀ a, r a a) (htrans : ∀ {a b c}, r a b → r b c → r a c)
    (htotal : ∀ a b, r a b ∨ r b a) (f : ι → α) {s : Finset ι} (hs : s.Nonempty) :
    ∃ j ∈ s, ∀ i ∈ s, r (f j) (f i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x =>
    exact ⟨x, Finset.mem_singleton_self x, fun i hi ↦ Finset.mem_singleton.mp hi ▸ hrefl (f x)⟩
  | cons x t _ _ ih =>
    obtain ⟨j, hjt, hjmin⟩ := ih
    rcases htotal (f x) (f j) with hxj | hjx
    · refine ⟨x, Finset.mem_cons_self x t, fun i hi ↦ ?_⟩
      exact (Finset.mem_cons.mp hi).elim (fun e ↦ e ▸ hrefl (f x))
        fun hit ↦ htrans hxj (hjmin i hit)
    · refine ⟨j, Finset.mem_cons_of_mem hjt, fun i hi ↦ ?_⟩
      exact (Finset.mem_cons.mp hi).elim (fun e ↦ e ▸ hjx) (hjmin i)

/-- Every nonempty closed subset `S ⊆ ℕ → Sym` attains an `altLe`-minimum. -/
theorem exists_altMin_of_isClosed_nonempty {S : Set (ℕ → Sym)}
    (hS_closed : IsClosed S) (hS_ne : S.Nonempty) : ∃ m ∈ S, ∀ x ∈ S, altLe m x := by
  have hne : (S ∩ ⋂ y : S, {x : ℕ → Sym | altLe x y.1}).Nonempty := by
    refine hS_closed.isCompact.inter_iInter_nonempty
      (fun y : S ↦ {x : ℕ → Sym | altLe x y.1}) (fun y ↦ isClosed_altLe_left y.1) fun u ↦ ?_
    by_cases hu : u.Nonempty
    · obtain ⟨j, _, hj⟩ := exists_finset_rel_min altLe altLe_refl altLe_trans altLe_total
        Subtype.val hu
      exact ⟨j.1, j.2, mem_iInter₂.mpr hj⟩
    · obtain ⟨x₀, hx₀⟩ := hS_ne
      exact ⟨x₀, hx₀, mem_iInter₂.mpr fun i hi ↦ (hu ⟨i, hi⟩).elim⟩
  obtain ⟨m, hmS, hmin⟩ := hne
  exact ⟨m, hmS, fun x hx ↦ mem_iInter.mp hmin ⟨x, hx⟩⟩
/-- Every nonempty closed subset `S ⊆ ℕ → Sym` attains an `altLe`-maximum. -/
theorem exists_altMax_of_isClosed_nonempty {S : Set (ℕ → Sym)}
    (hS_closed : IsClosed S) (hS_ne : S.Nonempty) : ∃ M ∈ S, ∀ x ∈ S, altLe x M := by
  have hne : (S ∩ ⋂ y : S, {x : ℕ → Sym | altLe y.1 x}).Nonempty := by
    refine hS_closed.isCompact.inter_iInter_nonempty
      (fun y : S ↦ {x : ℕ → Sym | altLe y.1 x}) (fun y ↦ isClosed_altLe_right y.1) fun u ↦ ?_
    by_cases hu : u.Nonempty
    · obtain ⟨j, _, hj⟩ := exists_finset_rel_min (fun a b ↦ altLe b a) altLe_refl
        (fun hab hbc ↦ altLe_trans hbc hab) (fun a b ↦ (altLe_total a b).symm) Subtype.val hu
      exact ⟨j.1, j.2, mem_iInter₂.mpr hj⟩
    · obtain ⟨x₀, hx₀⟩ := hS_ne
      exact ⟨x₀, hx₀, mem_iInter₂.mpr fun i hi ↦ (hu ⟨i, hi⟩).elim⟩
  obtain ⟨M, hMS, hmax⟩ := hne
  exact ⟨M, hMS, fun x hx ↦ mem_iInter.mp hmax ⟨x, hx⟩⟩

/-! ### 4. Symbolic shift spaces and admissibility -/

/-- Membership in the open alternating-order interval $(a, b)$. -/
def inAltIoo (a b u : ℕ → Sym) : Prop := altLt a u ∧ altLt u b
theorem inAltIoo_def (a b u : ℕ → Sym) : inAltIoo a b u = (altLt a u ∧ altLt u b) := rfl
@[simp, grind =] theorem inAltIoo_iff {a b u : ℕ → Sym} :
    inAltIoo a b u ↔ altLt a u ∧ altLt u b := Iff.rfl

/-- Membership in the half-open alternating-order interval $[a, b)$. -/
def inAltIco (a b u : ℕ → Sym) : Prop := altLe a u ∧ altLt u b
theorem inAltIco_def (a b u : ℕ → Sym) : inAltIco a b u = (altLe a u ∧ altLt u b) := rfl
@[simp, grind =] theorem inAltIco_iff {a b u : ℕ → Sym} :
    inAltIco a b u ↔ altLe a u ∧ altLt u b := Iff.rfl

/-- Membership in the half-open alternating-order interval $(a, b]$. -/
def inAltIoc (a b u : ℕ → Sym) : Prop := altLt a u ∧ altLe u b
theorem inAltIoc_def (a b u : ℕ → Sym) : inAltIoc a b u = (altLt a u ∧ altLe u b) := rfl
@[simp, grind =] theorem inAltIoc_iff {a b u : ℕ → Sym} :
    inAltIoc a b u ↔ altLt a u ∧ altLe u b := Iff.rfl

/-- Membership in the closed alternating-order interval $[a, b]$. -/
def inAltIcc (a b u : ℕ → Sym) : Prop := altLe a u ∧ altLe u b
theorem inAltIcc_def (a b u : ℕ → Sym) : inAltIcc a b u = (altLe a u ∧ altLe u b) := rfl
@[simp, grind =] theorem inAltIcc_iff {a b u : ℕ → Sym} :
    inAltIcc a b u ↔ altLe a u ∧ altLe u b := Iff.rfl

/-- Shift space $\Omega(a, b)$ of sequences whose forward shifts avoid $(a, b)$. -/
def omegaSpace (a b : ℕ → Sym) : Set (ℕ → Sym) := {w | ∀ n : ℕ, ¬ inAltIoo a b (shift n w)}
theorem omegaSpace_def (a b : ℕ → Sym) :
    omegaSpace a b = {w | ∀ n : ℕ, ¬ inAltIoo a b (shift n w)} := rfl
theorem mem_omegaSpace_iff {a b w : ℕ → Sym} :
    w ∈ omegaSpace a b ↔ ∀ n : ℕ, ¬ (altLt a (shift n w) ∧ altLt (shift n w) b) := Iff.rfl
/-- Disjunctive characterization of $\Omega(a, b)$: $\sigma^n(w) \preceq a$ or
$b \preceq \sigma^n(w)$ for all $n$. -/
theorem mem_omegaSpace_iff_altLe_or_altLe {a b w : ℕ → Sym} :
    w ∈ omegaSpace a b ↔ ∀ n : ℕ, altLe (shift n w) a ∨ altLe b (shift n w) := by
  simp only [mem_omegaSpace_iff, not_and_or, not_altLt_iff_altLe]

/-- Half-open variant $\Omega[a, b)$ of sequences whose shifts avoid $[a, b)$. -/
def omegaClosedOpen (a b : ℕ → Sym) : Set (ℕ → Sym) := {w | ∀ n : ℕ, ¬ inAltIco a b (shift n w)}
theorem omegaClosedOpen_def (a b : ℕ → Sym) :
    omegaClosedOpen a b = {w | ∀ n : ℕ, ¬ inAltIco a b (shift n w)} := rfl
/-- Disjunctive characterization of $\Omega[a, b)$: $\sigma^n(w) \prec a$ or
$b \preceq \sigma^n(w)$ for all $n$. -/
theorem mem_omegaClosedOpen_iff {a b w : ℕ → Sym} :
    w ∈ omegaClosedOpen a b ↔ ∀ n : ℕ, altLt (shift n w) a ∨ altLe b (shift n w) := by
  simp only [omegaClosedOpen, Set.mem_ofPred_eq, inAltIco_iff, not_and_or,
    not_altLe_iff_altLt, not_altLt_iff_altLe]

/-- Half-open variant $\Omega(a, b]$ of sequences whose shifts avoid $(a, b]$. -/
def omegaOpenClosed (a b : ℕ → Sym) : Set (ℕ → Sym) := {w | ∀ n : ℕ, ¬ inAltIoc a b (shift n w)}
theorem omegaOpenClosed_def (a b : ℕ → Sym) :
    omegaOpenClosed a b = {w | ∀ n : ℕ, ¬ inAltIoc a b (shift n w)} := rfl
/-- Disjunctive characterization of $\Omega(a, b]$: $\sigma^n(w) \preceq a$ or
$b \prec \sigma^n(w)$ for all $n$. -/
theorem mem_omegaOpenClosed_iff {a b w : ℕ → Sym} :
    w ∈ omegaOpenClosed a b ↔ ∀ n : ℕ, altLe (shift n w) a ∨ altLt b (shift n w) := by
  simp only [omegaOpenClosed, Set.mem_ofPred_eq, inAltIoc_iff, not_and_or,
    not_altLt_iff_altLe, not_altLe_iff_altLt]

/-- `omegaSpace a b` is closed in the product topology on `ℕ → Sym`. -/
theorem isClosed_omegaSpace (a b : ℕ → Sym) : IsClosed (omegaSpace a b) := by
  have heq : omegaSpace a b = ⋂ n : ℕ, (shift n) ⁻¹' ({u | altLe u a} ∪ {u | altLe b u}) := by
    ext w; simp [mem_omegaSpace_iff_altLe_or_altLe, Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_iInter fun n ↦
    ((isClosed_altLe_left a).union (isClosed_altLe_right b)).preimage (continuous_shift n)
/-- `omegaSpace a b` is invariant under every shift `shift m`. -/
theorem mapsTo_shift_omegaSpace (a b : ℕ → Sym) (m : ℕ) :
    MapsTo (shift m) (omegaSpace a b) (omegaSpace a b) := fun w hw n ↦ by
  rw [← shift_add]; exact hw (m + n)

/-- Bundled `Subshift Sym ℕ` with underlying set `omegaSpace a b`. -/
def omegaSubshift (a b : ℕ → Sym) : Subshift Sym ℕ where
  carrier := omegaSpace a b
  isClosed := by exact isClosed_omegaSpace a b
  mapsTo := by exact mapsTo_shift_omegaSpace a b
theorem omegaSubshift_def (a b : ℕ → Sym) :
    omegaSubshift a b = ⟨omegaSpace a b, isClosed_omegaSpace a b, mapsTo_shift_omegaSpace a b⟩ :=
  rfl
@[simp, norm_cast] theorem coe_omegaSubshift (a b : ℕ → Sym) :
    ((omegaSubshift a b : Subshift Sym ℕ) : Set (ℕ → Sym)) = omegaSpace a b := rfl
@[simp, grind =] theorem mem_omegaSubshift_iff {a b w : ℕ → Sym} :
    w ∈ omegaSubshift a b ↔ w ∈ omegaSpace a b := Iff.rfl

/-- The lower extremal sequence `eZero` belongs to every `omegaSpace a b`. -/
theorem eZero_mem_omegaSpace (a b : ℕ → Sym) : eZero ∈ omegaSpace a b := by
  rw [mem_omegaSpace_iff_altLe_or_altLe]; intro n
  exact (shift_eZero_eq_or n).elim (fun h ↦ h.symm ▸ Or.inl (altLe_eZero a))
    (fun h ↦ h.symm ▸ Or.inr (altLe_eOne b))
/-- The upper extremal sequence `eOne` belongs to every `omegaSpace a b`. -/
theorem eOne_mem_omegaSpace (a b : ℕ → Sym) : eOne ∈ omegaSpace a b := by
  rw [mem_omegaSpace_iff_altLe_or_altLe]; intro n
  exact (shift_eOne_eq_or n).elim (fun h ↦ h.symm ▸ Or.inl (altLe_eZero a))
    (fun h ↦ h.symm ▸ Or.inr (altLe_eOne b))
/-- Every `omegaSpace a b` is nonempty. -/
theorem omegaSpace_nonempty (a b : ℕ → Sym) : (omegaSpace a b).Nonempty :=
  ⟨eZero, eZero_mem_omegaSpace a b⟩
@[simp] theorem omegaSpace_ellZero_rZero_eq_univ : omegaSpace ellZero rZero = Set.univ :=
  eq_univ_of_forall fun w n h ↦ not_exists_altLt_between_ellZero_rZero ⟨shift n w, h⟩
/-- Shrinking the excluded hole $(a, b) \subseteq (a', b')$ enlarges $\Omega(a', b') \subseteq
\Omega(a, b)$. -/
theorem omegaSpace_anti_left_mono_right {a a' b b' : ℕ → Sym}
    (ha : altLe a' a) (hb : altLe b b') : omegaSpace a' b' ⊆ omegaSpace a b :=
  fun _ hw n ⟨h₁, h₂⟩ ↦ hw n ⟨altLt_of_altLe_of_altLt ha h₁, altLt_of_altLt_of_altLe h₂ hb⟩

/-- For `a 0 = .one` and `b 0 = .two`, `consSym .one u ∈ omegaSpace a b` iff
`u ∈ omegaSpace a b` and `shift 1 a ≼ u`. -/
theorem consSym_one_mem_omegaSpace_iff {a b : ℕ → Sym}
    (ha : a 0 = .one) (hb : b 0 = .two) (u : ℕ → Sym) :
    consSym .one u ∈ omegaSpace a b ↔ u ∈ omegaSpace a b ∧ altLe (shift 1 a) u := by
  refine ⟨fun h ↦ ⟨fun m ↦ by simpa [shift_succ_consSym] using h (m + 1), ?_⟩, fun ⟨hu, hle⟩ n ↦ ?_⟩
  · rcases not_and_or.mp (by simpa [shift_zero] using h 0) with hna | hnb
    · have hle : altLe (consSym .one u) a := not_altLt_iff_altLe.mp hna
      conv_rhs at hle => rw [← consSym_head_shift_one a, ha]
      exact (altLe_consSym_iff .one u (shift 1 a)).mp hle
    · exact (hnb (altLt_of_head_one_two (consSym_zero .one u) hb)).elim
  · cases n with
    | zero =>
      rintro ⟨halt, _⟩
      have hle' : altLe (consSym .one u) a := by
        conv_rhs => rw [← consSym_head_shift_one a, ha]
        exact (altLe_consSym_iff .one u (shift 1 a)).mpr hle
      exact not_altLt_iff_altLe.mpr hle' (by simpa using halt)
    | succ m => simpa [shift_succ_consSym] using hu m
/-- For `a 0 = .one` and `b 0 = .two`, `consSym .two u ∈ omegaSpace a b` iff
`u ∈ omegaSpace a b` and `u ≼ shift 1 b`. -/
theorem consSym_two_mem_omegaSpace_iff {a b : ℕ → Sym}
    (ha : a 0 = .one) (hb : b 0 = .two) (u : ℕ → Sym) :
    consSym .two u ∈ omegaSpace a b ↔ u ∈ omegaSpace a b ∧ altLe u (shift 1 b) := by
  refine ⟨fun h ↦ ⟨fun m ↦ by simpa [shift_succ_consSym] using h (m + 1), ?_⟩, fun ⟨hu, hle⟩ n ↦ ?_⟩
  · rcases not_and_or.mp (by simpa [shift_zero] using h 0) with hna | hnb
    · exact (hna (altLt_of_head_one_two ha (consSym_zero .two u))).elim
    · have hle : altLe b (consSym .two u) := not_altLt_iff_altLe.mp hnb
      conv_lhs at hle => rw [← consSym_head_shift_one b, hb]
      exact (altLe_consSym_iff .two (shift 1 b) u).mp hle
  · cases n with
    | zero =>
      rintro ⟨_, hblt⟩
      have hle' : altLe b (consSym .two u) := by
        conv_lhs => rw [← consSym_head_shift_one b, hb]
        exact (altLe_consSym_iff .two (shift 1 b) u).mpr hle
      exact not_altLt_iff_altLe.mpr hle' (by simpa using hblt)
    | succ m => simpa [shift_succ_consSym] using hu m

/-- Left self-admissibility of $a \in 1\{1, 2\}^{\mathbb{N}}$: $a \in \Omega(a, 2(21)^\infty)$. -/
def IsSelfAdmissibleLeft (a : ℕ → Sym) : Prop := a 0 = .one ∧ a ∈ omegaSpace a rZero
theorem isSelfAdmissibleLeft_def (a : ℕ → Sym) :
    IsSelfAdmissibleLeft a ↔ a 0 = .one ∧ a ∈ omegaSpace a rZero := Iff.rfl
/-- Right self-admissibility of $b \in 2\{1, 2\}^{\mathbb{N}}$: $b \in \Omega(1(12)^\infty, b)$. -/
def IsSelfAdmissibleRight (b : ℕ → Sym) : Prop := b 0 = .two ∧ b ∈ omegaSpace ellZero b
theorem isSelfAdmissibleRight_def (b : ℕ → Sym) :
    IsSelfAdmissibleRight b ↔ b 0 = .two ∧ b ∈ omegaSpace ellZero b := Iff.rfl
/-- Weak admissibility of $(a, b)$: both $a$ and $b$ belong to $\Omega(a, b)$. -/
def IsWeakAdmissible (a b : ℕ → Sym) : Prop := a ∈ omegaSpace a b ∧ b ∈ omegaSpace a b
theorem isWeakAdmissible_def (a b : ℕ → Sym) :
    IsWeakAdmissible a b ↔ a ∈ omegaSpace a b ∧ b ∈ omegaSpace a b := Iff.rfl

/-- Decreasing-admissibility of a kneading pair $(k_-, k_+)$ for topologically expansive
decreasing Lorenz maps: $k_-(0) = 1$, $k_+(0) = 2$, $\sigma(k_-) \prec \sigma(k_+)$, and parity
endpoint/gap avoidance for all $j \ge 0$. -/
def IsDecreasingAdmissible (kNeg kPos : ℕ → Sym) : Prop :=
  kNeg 0 = .one ∧ kPos 0 = .two ∧ altLt (shift 1 kNeg) (shift 1 kPos) ∧
    ∀ j : ℕ, ¬ inAltIoc kNeg kPos (shift (2 * j) kNeg) ∧
      ¬ inAltIco kNeg kPos (shift (2 * j) kPos) ∧
      ¬ inAltIco kNeg kPos (shift (2 * j + 1) kNeg) ∧
      ¬ inAltIoc kNeg kPos (shift (2 * j + 1) kPos)
theorem isDecreasingAdmissible_def (kNeg kPos : ℕ → Sym) :
    IsDecreasingAdmissible kNeg kPos =
      (kNeg 0 = .one ∧ kPos 0 = .two ∧ altLt (shift 1 kNeg) (shift 1 kPos) ∧
        ∀ j : ℕ, ¬ inAltIoc kNeg kPos (shift (2 * j) kNeg) ∧
          ¬ inAltIco kNeg kPos (shift (2 * j) kPos) ∧
          ¬ inAltIco kNeg kPos (shift (2 * j + 1) kNeg) ∧
          ¬ inAltIoc kNeg kPos (shift (2 * j + 1) kPos)) := rfl
theorem isDecreasingAdmissible_iff {kNeg kPos : ℕ → Sym} :
    IsDecreasingAdmissible kNeg kPos ↔
      kNeg 0 = .one ∧ kPos 0 = .two ∧ altLt (shift 1 kNeg) (shift 1 kPos) ∧
        ∀ j : ℕ, ¬ inAltIoc kNeg kPos (shift (2 * j) kNeg) ∧
          ¬ inAltIco kNeg kPos (shift (2 * j) kPos) ∧
          ¬ inAltIco kNeg kPos (shift (2 * j + 1) kNeg) ∧
          ¬ inAltIoc kNeg kPos (shift (2 * j + 1) kPos) := Iff.rfl

/-- Every decreasing-admissible pair is weak-admissible. -/
theorem IsDecreasingAdmissible.isWeakAdmissible {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) : IsWeakAdmissible kNeg kPos := by
  obtain ⟨_, _, _, hj⟩ := h
  refine ⟨fun n ⟨h₁, h₂⟩ ↦ ?_, fun n ⟨h₁, h₂⟩ ↦ ?_⟩
  · rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact (hj j).1 ⟨by simpa [two_mul] using h₁, altLe_of_altLt (by simpa [two_mul] using h₂)⟩
    · exact (hj j).2.2.1 ⟨altLe_of_altLt h₁, h₂⟩
  · rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact (hj j).2.1 ⟨altLe_of_altLt (by simpa [two_mul] using h₁), by simpa [two_mul] using h₂⟩
    · exact (hj j).2.2.2 ⟨h₁, altLe_of_altLt h₂⟩
/-- For any decreasing-admissible pair `(kNeg, kPos)`, `kNeg` is left self-admissible. -/
theorem IsDecreasingAdmissible.isSelfAdmissibleLeft {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) : IsSelfAdmissibleLeft kNeg :=
  ⟨h.1, omegaSpace_anti_left_mono_right (altLe_refl kNeg)
    (altLe_rZero_of_head_two h.2.1) h.isWeakAdmissible.1⟩
/-- For any decreasing-admissible pair `(kNeg, kPos)`, `kPos` is right self-admissible. -/
theorem IsDecreasingAdmissible.isSelfAdmissibleRight {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) : IsSelfAdmissibleRight kPos :=
  ⟨h.2.1, omegaSpace_anti_left_mono_right
    (altLe_ellZero_of_head_one h.1) (altLe_refl kPos) h.isWeakAdmissible.2⟩

/-- The critical pair `(ellZero, rZero)` of the negative doubling map is decreasing-admissible. -/
theorem isDecreasingAdmissible_ellZero_rZero : IsDecreasingAdmissible ellZero rZero := by
  have heZero_lt : altLt eZero ellZero := by
    rw [eZero_eq_consSym, ellZero_def, altLt_consSym_iff]
    exact altLt_of_head_one_two eZero_zero eOne_zero
  have hrZero_lt : altLt rZero eOne := by
    rw [eOne_eq_consSym, rZero_def, altLt_consSym_iff]
    exact altLt_of_head_one_two eZero_zero eOne_zero
  refine ⟨ellZero_zero, rZero_zero,
    by simp [altLt_of_head_one_two eZero_zero eOne_zero], fun j ↦ ?_⟩
  cases j with
  | zero =>
    simp only [mul_zero, zero_add, shift_zero, shift_one_ellZero, shift_one_rZero,
      inAltIoc_iff, inAltIco_iff]
    exact ⟨fun ⟨h, _⟩ ↦ altLt_irrefl _ h, fun ⟨_, h⟩ ↦ altLt_irrefl _ h,
      fun ⟨h, _⟩ ↦ not_altLe_iff_altLt.mpr heZero_lt h,
      fun ⟨_, h⟩ ↦ not_altLe_iff_altLt.mpr hrZero_lt h⟩
  | succ m =>
    have hout : ∀ z, (z = eZero ∨ z = eOne) →
        ¬ inAltIoc ellZero rZero z ∧ ¬ inAltIco ellZero rZero z := by
      rintro z (rfl | rfl)
      · exact ⟨fun ⟨h, _⟩ ↦ altLt_asymm heZero_lt h,
          fun ⟨h, _⟩ ↦ not_altLe_iff_altLt.mpr heZero_lt h⟩
      · exact ⟨fun ⟨_, h⟩ ↦ not_altLe_iff_altLt.mpr hrZero_lt h,
          fun ⟨_, h⟩ ↦ altLt_asymm hrZero_lt h⟩
    have hev₁ : shift (2 * (m + 1)) ellZero = shift (2 * m + 1) eZero := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, ellZero_def, shift_succ_consSym]
    have hev₂ : shift (2 * (m + 1)) rZero = shift (2 * m + 1) eOne := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, rZero_def, shift_succ_consSym]
    exact ⟨(hout _ (hev₁ ▸ shift_eZero_eq_or _)).1, (hout _ (hev₂ ▸ shift_eOne_eq_or _)).2,
      (hout _ ((shift_succ_consSym _ .one eZero).symm ▸ shift_eZero_eq_or _)).2,
      (hout _ ((shift_succ_consSym _ .two eOne).symm ▸ shift_eOne_eq_or _)).1⟩

/-! ### 5. Address map `piNegTwo`, circle endomorphism `mNegTwo`, and injectivity -/

/-- Negative-base interval address map
$\pi_{-2}(u) = -\sum_{i=0}^\infty u_i / (-2)^{i+1} \in [0, 1]$. -/
noncomputable def piNegTwo (u : ℕ → Sym) : ℝ := - ∑' i : ℕ, (u i).toReal / (-2 : ℝ) ^ (i + 1)
theorem piNegTwo_def (u : ℕ → Sym) :
    piNegTwo u = - ∑' i : ℕ, (u i).toReal / (-2 : ℝ) ^ (i + 1) := rfl

private theorem norm_piNegTwo_term_le (u : ℕ → Sym) (i : ℕ) :
    ‖(u i).toReal / (-2 : ℝ) ^ (i + 1)‖ ≤ (1 / 2 : ℝ) ^ i := by
  rw [Real.norm_eq_abs, abs_div, abs_pow, show |(-2 : ℝ)| = 2 by norm_num,
    abs_of_pos (lt_of_lt_of_le zero_lt_one (Sym.one_le_toReal (u i))), pow_succ']
  calc
    (u i).toReal / (2 * (2 : ℝ) ^ i) ≤ 2 / (2 * (2 : ℝ) ^ i) := by
      gcongr; exact Sym.toReal_le_two (u i)
    _ = (1 / 2 : ℝ) ^ i := by rw [one_div, inv_pow]; field_simp

private theorem summable_norm_piNegTwo_term (u : ℕ → Sym) :
    Summable (fun i : ℕ ↦ ‖(u i).toReal / (-2 : ℝ) ^ (i + 1)‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_piNegTwo_term_le u) summable_geometric_two

/-- The defining series `(u i).toReal / (-2) ^ (i + 1)` of `piNegTwo u` is summable. -/
theorem summable_piNegTwo_term (u : ℕ → Sym) :
    Summable (fun i : ℕ ↦ (u i).toReal / (-2 : ℝ) ^ (i + 1)) :=
  Summable.of_norm (summable_norm_piNegTwo_term u)

/-- Affine branch identity $\pi_{-2}(s u) = (s - \pi_{-2}(u)) / 2$ for $s \in \{1, 2\}$. -/
theorem piNegTwo_consSym (s : Sym) (u : ℕ → Sym) :
    piNegTwo (consSym s u) = (s.toReal - piNegTwo u) / 2 := by
  rw [piNegTwo_def, (summable_piNegTwo_term (consSym s u)).tsum_eq_zero_add]
  have htail : (fun i : ℕ ↦ (consSym s u (i + 1)).toReal / (-2 : ℝ) ^ (i + 1 + 1)) =
      fun i : ℕ ↦ (-1 / 2 : ℝ) * ((u i).toReal / (-2 : ℝ) ^ (i + 1)) := by
    ext i; rw [consSym_succ, pow_succ (-2 : ℝ) (i + 1)]; ring
  rw [consSym_zero, zero_add, pow_one, htail, tsum_mul_left, piNegTwo_def]; ring
@[simp] theorem piNegTwo_consSym_one (u : ℕ → Sym) :
    piNegTwo (consSym .one u) = (1 - piNegTwo u) / 2 := by simpa using piNegTwo_consSym .one u
@[simp] theorem piNegTwo_consSym_two (u : ℕ → Sym) :
    piNegTwo (consSym .two u) = (2 - piNegTwo u) / 2 := by simpa using piNegTwo_consSym .two u
/-- Shift-recurrence formula $\pi_{-2}(u) = (u_0 - \pi_{-2}(\sigma(u))) / 2$. -/
theorem piNegTwo_eq_head_shift (u : ℕ → Sym) :
    piNegTwo u = ((u 0).toReal - piNegTwo (shift 1 u)) / 2 := by
  conv_lhs => rw [← consSym_head_shift_one u]
  exact piNegTwo_consSym (u 0) (shift 1 u)

private theorem abs_piNegTwo_le_two (u : ℕ → Sym) : |piNegTwo u| ≤ 2 := by
  rw [piNegTwo_def, abs_neg, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (summable_norm_piNegTwo_term u)).trans
    ((Summable.tsum_le_tsum (norm_piNegTwo_term_le u)
      (summable_norm_piNegTwo_term u) summable_geometric_two).trans_eq tsum_geometric_two)

private theorem piNegTwo_approx_bounds :
    ∀ k : ℕ, ∀ u : ℕ → Sym,
      -(2 : ℝ) * (1 / 2 : ℝ) ^ k ≤ piNegTwo u ∧ piNegTwo u ≤ 1 + (2 : ℝ) * (1 / 2 : ℝ) ^ k
  | 0, u => by have h := abs_le.mp (abs_piNegTwo_le_two u); exact ⟨by linarith, by linarith⟩
  | k + 1, u => by
    have ih := piNegTwo_approx_bounds k (shift 1 u)
    rw [piNegTwo_eq_head_shift u, pow_succ]
    have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
    rcases Sym.eq_one_or_eq_two (u 0) with h0 | h0 <;> rw [h0]
    · simp only [Sym.toReal_one]; exact ⟨by linarith, by linarith⟩
    · simp only [Sym.toReal_two]; exact ⟨by linarith, by linarith⟩

/-- Every sequence `u : ℕ → Sym` has address `piNegTwo u ∈ [0, 1]`. -/
theorem piNegTwo_mem_Icc (u : ℕ → Sym) : piNegTwo u ∈ Icc 0 1 := by
  refine ⟨le_of_forall_pos_le_add fun ε hε ↦ ?_, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    linarith [(piNegTwo_approx_bounds k u).1]
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    linarith [(piNegTwo_approx_bounds k u).2]
/-- Nonnegativity of `piNegTwo u`. -/
theorem piNegTwo_nonneg (u : ℕ → Sym) : 0 ≤ piNegTwo u := (piNegTwo_mem_Icc u).1
/-- Upper bound `piNegTwo u ≤ 1`. -/
theorem piNegTwo_le_one (u : ℕ → Sym) : piNegTwo u ≤ 1 := (piNegTwo_mem_Icc u).2

@[simp] theorem piNegTwo_eZero : piNegTwo eZero = 0 := by
  have h0 : piNegTwo eZero = (1 - piNegTwo eOne) / 2 := by
    conv_lhs => rw [eZero_eq_consSym]; exact piNegTwo_consSym_one eOne
  have h1 : piNegTwo eOne = (2 - piNegTwo eZero) / 2 := by
    conv_lhs => rw [eOne_eq_consSym]; exact piNegTwo_consSym_two eZero
  linarith
@[simp] theorem piNegTwo_eOne : piNegTwo eOne = 1 := by
  have h1 : piNegTwo eOne = (2 - piNegTwo eZero) / 2 := by
    conv_lhs => rw [eOne_eq_consSym]; exact piNegTwo_consSym_two eZero
  rw [piNegTwo_eZero] at h1; linarith
@[simp] theorem piNegTwo_ellZero : piNegTwo ellZero = 1 / 2 := by
  rw [ellZero_def, piNegTwo_consSym_one, piNegTwo_eZero]; norm_num
@[simp] theorem piNegTwo_rZero : piNegTwo rZero = 1 / 2 := by
  rw [rZero_def, piNegTwo_consSym_two, piNegTwo_eOne]; norm_num
/-- Every sequence beginning with `.one` has address at most $1 / 2$. -/
theorem piNegTwo_le_half_of_head_one {u : ℕ → Sym} (hu : u 0 = .one) : piNegTwo u ≤ 1 / 2 := by
  rw [piNegTwo_eq_head_shift u, hu, Sym.toReal_one]; linarith [piNegTwo_nonneg (shift 1 u)]
/-- Every sequence beginning with `.two` has address at least $1 / 2$. -/
theorem half_le_piNegTwo_of_head_two {u : ℕ → Sym} (hu : u 0 = .two) : 1 / 2 ≤ piNegTwo u := by
  rw [piNegTwo_eq_head_shift u, hu, Sym.toReal_two]; linarith [piNegTwo_le_one (shift 1 u)]

private theorem eq_eZero_eOne_coord_of_piNegTwo :
    ∀ k : ℕ, ∀ u : ℕ → Sym,
      (piNegTwo u = 0 → u k = eZero k) ∧ (piNegTwo u = 1 → u k = eOne k)
  | 0, u =>
    ⟨fun h0 ↦ (Sym.eq_one_or_eq_two (u 0)).elim id
        fun hu ↦ by linarith [half_le_piNegTwo_of_head_two hu],
      fun h1 ↦ (Sym.eq_one_or_eq_two (u 0)).elim
        (fun hu ↦ by linarith [piNegTwo_le_half_of_head_one hu]) id⟩
  | k + 1, u => by
    have ih := eq_eZero_eOne_coord_of_piNegTwo k (shift 1 u)
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · have hu0 : u 0 = .one := (eq_eZero_eOne_coord_of_piNegTwo 0 u).1 h0
      have h := piNegTwo_eq_head_shift u; rw [h0, hu0, Sym.toReal_one] at h
      have hk := ih.2 (by linarith); rw [shift_apply, add_comm] at hk
      exact hk.trans (by simpa [shift_apply, add_comm] using (congr_fun shift_one_eZero k).symm)
    · have hu0 : u 0 = .two := (eq_eZero_eOne_coord_of_piNegTwo 0 u).2 h1
      have h := piNegTwo_eq_head_shift u; rw [h1, hu0, Sym.toReal_two] at h
      have hk := ih.1 (by linarith); rw [shift_apply, add_comm] at hk
      exact hk.trans (by simpa [shift_apply, add_comm] using (congr_fun shift_one_eOne k).symm)

/-- `piNegTwo u = 0` holds if and only if `u = eZero`. -/
theorem piNegTwo_eq_zero_iff {u : ℕ → Sym} : piNegTwo u = 0 ↔ u = eZero :=
  ⟨fun h ↦ funext fun k ↦ (eq_eZero_eOne_coord_of_piNegTwo k u).1 h, fun h ↦ h ▸ piNegTwo_eZero⟩
/-- `piNegTwo u = 1` holds if and only if `u = eOne`. -/
theorem piNegTwo_eq_one_iff {u : ℕ → Sym} : piNegTwo u = 1 ↔ u = eOne :=
  ⟨fun h ↦ funext fun k ↦ (eq_eZero_eOne_coord_of_piNegTwo k u).2 h, fun h ↦ h ▸ piNegTwo_eOne⟩
/-- `piNegTwo u = 1 / 2` holds if and only if `u = ellZero` or `u = rZero`. -/
theorem piNegTwo_eq_half_iff {u : ℕ → Sym} :
    piNegTwo u = 1 / 2 ↔ u = ellZero ∨ u = rZero := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ piNegTwo_ellZero) (fun e ↦ e ▸ piNegTwo_rZero)⟩
  have hrec := piNegTwo_eq_head_shift u
  rcases Sym.eq_one_or_eq_two (u 0) with hu0 | hu0
  · rw [h, hu0, Sym.toReal_one] at hrec
    have hs : shift 1 u = eZero := piNegTwo_eq_zero_iff.mp (by linarith)
    left; rw [← consSym_head_shift_one u, hu0, hs, ellZero_def]
  · rw [h, hu0, Sym.toReal_two] at hrec
    have hs : shift 1 u = eOne := piNegTwo_eq_one_iff.mp (by linarith)
    right; rw [← consSym_head_shift_one u, hu0, hs, rZero_def]

private theorem piNegTwo_mono_of_diff_at :
    ∀ k : ℕ, ∀ u v : ℕ → Sym,
      (∀ j < k, u j = v j) → altStepLt k (u k) (v k) → piNegTwo u ≤ piNegTwo v
  | 0, u, v, _, hk =>
    hk.elim (fun ⟨_, hlt⟩ ↦
      let ⟨hu0, hv0⟩ := Sym.lt_iff_eq_one_and_eq_two.mp hlt
      (piNegTwo_le_half_of_head_one hu0).trans (half_le_piNegTwo_of_head_two hv0))
      (fun ⟨ho, _⟩ ↦ (Nat.not_odd_zero ho).elim)
  | k + 1, u, v, heq, hk => by
    have h0 : u 0 = v 0 := heq 0 (Nat.zero_lt_succ k)
    have hstep : altStepLt k (shift 1 v k) (shift 1 u k) := by
      simp only [shift_apply, add_comm 1 k]
      exact hk.elim (fun h ↦ Or.inr ⟨odd_of_even_succ h.1, h.2⟩)
        (fun h ↦ Or.inl ⟨even_of_odd_succ h.1, h.2⟩)
    have ih := piNegTwo_mono_of_diff_at k (shift 1 v) (shift 1 u)
      (fun j hj ↦ by
        simpa [shift_apply, add_comm 1 j] using (heq (j + 1) (Nat.succ_lt_succ hj)).symm) hstep
    rw [piNegTwo_eq_head_shift u, piNegTwo_eq_head_shift v, h0]; linarith

/-- `piNegTwo` is monotone non-decreasing with respect to the alternating order `altLe`. -/
theorem piNegTwo_mono {u v : ℕ → Sym} (h : altLe u v) : piNegTwo u ≤ piNegTwo v :=
  h.elim (fun e ↦ e ▸ le_rfl) fun ⟨k, heq, hk⟩ ↦ piNegTwo_mono_of_diff_at k u v heq hk

/-- Sequences sharing a prefix of length `N` have addresses differing by at most $(1 / 2)^N$. -/
theorem abs_piNegTwo_sub_le_of_prefixWord_eq {u v : ℕ → Sym} {N : ℕ}
    (h : prefixWord u N = prefixWord v N) : |piNegTwo u - piNegTwo v| ≤ (1 / 2 : ℝ) ^ N := by
  induction N generalizing u v with
  | zero =>
    rw [pow_zero, abs_sub_le_iff]
    exact ⟨by linarith [piNegTwo_le_one u, piNegTwo_nonneg v],
      by linarith [piNegTwo_le_one v, piNegTwo_nonneg u]⟩
  | succ N ih =>
    have h0 : u 0 = v 0 := prefixWord_eq_iff.mp h 0 (Nat.zero_lt_succ N)
    have htail : prefixWord (shift 1 u) N = prefixWord (shift 1 v) N :=
      prefixWord_eq_iff.mpr fun j hj ↦ by
        simpa [shift_apply, add_comm 1 j] using
          prefixWord_eq_iff.mp h (j + 1) (Nat.succ_lt_succ hj)
    have hdiff : piNegTwo u - piNegTwo v = -(piNegTwo (shift 1 u) - piNegTwo (shift 1 v)) / 2 := by
      rw [piNegTwo_eq_head_shift u, piNegTwo_eq_head_shift v, h0]; ring
    rw [hdiff, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num, pow_succ]
    linarith [ih htail]

/-- The negative-base address map `piNegTwo : (ℕ → Sym) → ℝ` is continuous. -/
theorem continuous_piNegTwo : Continuous piNegTwo := by
  rw [continuous_iff_continuousAt]; intro u
  rw [Metric.continuousAt_iff']; intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hmem : (fun v ↦ prefixWord v N) ⁻¹' {prefixWord u N} ∈ nhds u :=
    ((isOpen_discrete ({prefixWord u N})).preimage (continuous_prefixWord N)).mem_nhds rfl
  refine Filter.mem_of_superset hmem fun v hv ↦ ?_
  change dist (piNegTwo v) (piNegTwo u) < ε
  rw [Real.dist_eq]
  exact (abs_piNegTwo_sub_le_of_prefixWord_eq hv).trans_lt hN

private theorem piNegTwo_shift_eq_of_prefixWord_eq {u v : ℕ → Sym} {n : ℕ}
    (hp : prefixWord u n = prefixWord v n) (hpi : piNegTwo u = piNegTwo v) :
    piNegTwo (shift n u) = piNegTwo (shift n v) := by
  induction n generalizing u v with
  | zero => simpa using hpi
  | succ n ih =>
    have h0 : u 0 = v 0 := prefixWord_eq_iff.mp hp 0 (Nat.zero_lt_succ n)
    have hshift1 : piNegTwo (shift 1 u) = piNegTwo (shift 1 v) := by
      have hu := piNegTwo_eq_head_shift u; have hv := piNegTwo_eq_head_shift v
      rw [h0] at hu; linarith
    have htail : prefixWord (shift 1 u) n = prefixWord (shift 1 v) n :=
      prefixWord_eq_iff.mpr fun j hj ↦ by
        simpa [shift_apply, add_comm 1 j] using
          prefixWord_eq_iff.mp hp (j + 1) (Nat.succ_lt_succ hj)
    have hstep := ih htail hshift1
    rwa [← shift_add, ← shift_add, add_comm 1 n] at hstep

/-- Any two distinct sequences with the same $\pi_{-2}$-address take the form
$\{w \ell_0, w r_0\}$ for a common finite prefix $w$. -/
theorem eq_prependWord_ellZero_rZero_of_piNegTwo_eq {u v : ℕ → Sym}
    (hne : u ≠ v) (hpi : piNegTwo u = piNegTwo v) :
    ∃ (n : ℕ) (w : Fin n → Sym),
      (u = prependWord w ellZero ∧ v = prependWord w rZero) ∨
        (u = prependWord w rZero ∧ v = prependWord w ellZero) := by
  classical
  have hex : ∃ n : ℕ, u n ≠ v n := Function.ne_iff.mp hne
  let n := Nat.find hex
  have hp : prefixWord u n = prefixWord v n :=
    prefixWord_eq_iff.mpr fun j hj ↦ not_ne_iff.mp (Nat.find_min hex hj)
  have hshift_pi : piNegTwo (shift n u) = piNegTwo (shift n v) :=
    piNegTwo_shift_eq_of_prefixWord_eq hp hpi
  have hu0_ne : shift n u 0 ≠ shift n v 0 := by simpa using Nat.find_spec hex
  refine ⟨n, prefixWord u n, ?_⟩
  rcases Sym.eq_one_or_eq_two (shift n u 0) with hu0 | hu0
  · have hv0 : shift n v 0 = .two := Sym.ne_one_iff_eq_two.mp (hu0 ▸ hu0_ne.symm)
    have hhalf_u : piNegTwo (shift n u) = 1 / 2 :=
      le_antisymm (piNegTwo_le_half_of_head_one hu0)
        (hshift_pi ▸ half_le_piNegTwo_of_head_two hv0)
    have hu_eq : shift n u = ellZero := (piNegTwo_eq_half_iff.mp hhalf_u).elim id
      fun h ↦ by rw [h, rZero_zero] at hu0; cases hu0
    have hv_eq : shift n v = rZero := (piNegTwo_eq_half_iff.mp (hshift_pi ▸ hhalf_u)).elim
      (fun h ↦ by rw [h, ellZero_zero] at hv0; cases hv0) id
    exact Or.inl ⟨by conv_lhs => rw [← prependWord_prefixWord_shift u n, hu_eq],
      by conv_lhs => rw [← prependWord_prefixWord_shift v n, ← hp, hv_eq]⟩
  · have hv0 : shift n v 0 = .one := Sym.ne_two_iff_eq_one.mp (hu0 ▸ hu0_ne.symm)
    have hhalf_v : piNegTwo (shift n v) = 1 / 2 :=
      le_antisymm (piNegTwo_le_half_of_head_one hv0)
        (hshift_pi.symm ▸ half_le_piNegTwo_of_head_two hu0)
    have hv_eq : shift n v = ellZero := (piNegTwo_eq_half_iff.mp hhalf_v).elim id
      fun h ↦ by rw [h, rZero_zero] at hv0; cases hv0
    have hu_eq : shift n u = rZero := (piNegTwo_eq_half_iff.mp (hshift_pi.symm ▸ hhalf_v)).elim
      (fun h ↦ by rw [h, ellZero_zero] at hu0; cases hu0) id
    exact Or.inr ⟨by conv_lhs => rw [← prependWord_prefixWord_shift u n, hu_eq],
      by conv_lhs => rw [← prependWord_prefixWord_shift v n, ← hp, hv_eq]⟩

/-- For a decreasing-admissible pair $(k_-, k_+)$, $0 < \pi_{-2}(k_-)$. -/
theorem IsDecreasingAdmissible.piNegTwo_kNeg_pos {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) : 0 < piNegTwo kNeg :=
  lt_of_le_of_ne (piNegTwo_nonneg kNeg) fun h0 ↦ by
    have hlt := h.2.2.1
    rw [piNegTwo_eq_zero_iff.mp h0.symm, shift_one_eZero] at hlt
    exact not_altLt_eOne _ hlt
/-- For a decreasing-admissible pair $(k_-, k_+)$, $\pi_{-2}(k_-) \le 1 / 2$. -/
theorem IsDecreasingAdmissible.piNegTwo_kNeg_le_half {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) : piNegTwo kNeg ≤ 1 / 2 :=
  piNegTwo_le_half_of_head_one h.1
/-- For a decreasing-admissible pair $(k_-, k_+)$, $1 / 2 \le \pi_{-2}(k_+)$. -/
theorem IsDecreasingAdmissible.half_le_piNegTwo_kPos {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) : 1 / 2 ≤ piNegTwo kPos :=
  half_le_piNegTwo_of_head_two h.2.1
/-- For a decreasing-admissible pair $(k_-, k_+)$, $\pi_{-2}(k_+) < 1$. -/
theorem IsDecreasingAdmissible.piNegTwo_kPos_lt_one {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) : piNegTwo kPos < 1 :=
  lt_of_le_of_ne (piNegTwo_le_one kPos) fun h1 ↦ by
    have hlt := h.2.2.1
    rw [piNegTwo_eq_one_iff.mp h1, shift_one_eOne] at hlt
    exact not_altLt_eZero _ hlt

/-- For $a_0 = 1$ and $b_0 = 2$, $\pi_{-2}(a) = \pi_{-2}(b)$ holds iff $(a, b) = (\ell_0, r_0)$. -/
theorem piNegTwo_eq_iff_eq_ellZero_rZero {a b : ℕ → Sym} (ha : a 0 = .one) (hb : b 0 = .two) :
    piNegTwo a = piNegTwo b ↔ a = ellZero ∧ b = rZero := by
  refine ⟨fun heq ↦ ?_, fun ⟨ha', hb'⟩ ↦ by simp [ha', hb']⟩
  have hhalf_a : piNegTwo a = 1 / 2 :=
    le_antisymm (piNegTwo_le_half_of_head_one ha) (heq ▸ half_le_piNegTwo_of_head_two hb)
  refine ⟨?_, ?_⟩
  · rcases piNegTwo_eq_half_iff.mp hhalf_a with h | h
    · exact h
    · rw [h, rZero_zero] at ha; cases ha
  · rcases piNegTwo_eq_half_iff.mp (heq ▸ hhalf_a) with h | h
    · rw [h, ellZero_zero] at hb; cases hb
    · exact h
/-- For a decreasing-admissible pair $(k_-, k_+)$, $\pi_{-2}(k_-) = \pi_{-2}(k_+)$ holds iff
$(k_-, k_+) = (\ell_0, r_0)$. -/
theorem IsDecreasingAdmissible.piNegTwo_eq_iff {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) :
    piNegTwo kNeg = piNegTwo kPos ↔ kNeg = ellZero ∧ kPos = rZero :=
  piNegTwo_eq_iff_eq_ellZero_rZero h.1 h.2.1

/-- Whenever $a_0 = 1$, $b_0 = 2$, and $\pi_{-2}(a) < \pi_{-2}(b)$, `piNegTwo` is injective on
`omegaSpace a b`. -/
theorem injOn_piNegTwo_omegaSpace {a b : ℕ → Sym}
    (ha : a 0 = .one) (hb : b 0 = .two) (hab : piNegTwo a < piNegTwo b) :
    InjOn piNegTwo (omegaSpace a b) := by
  intro u hu v hv hpi
  by_contra hne
  have hnot_both : ¬ (a = ellZero ∧ b = rZero) :=
    fun h ↦ hab.ne ((piNegTwo_eq_iff_eq_ellZero_rZero ha hb).mpr h)
  have hgap : inAltIoo a b ellZero ∨ inAltIoo a b rZero := by
    have ha_le := altLe_ellZero_of_head_one ha
    have hb_le := altLe_rZero_of_head_two hb
    by_cases ha_eq : a = ellZero
    · have hrb : altLt rZero b :=
        altLt_iff_altLe_and_ne.mpr ⟨hb_le, fun h ↦ hnot_both ⟨ha_eq, h.symm⟩⟩
      exact Or.inr ⟨altLt_of_altLe_of_altLt ha_le altLt_ellZero_rZero, hrb⟩
    · exact Or.inl ⟨altLt_iff_altLe_and_ne.mpr ⟨ha_le, ha_eq⟩,
        altLt_of_altLt_of_altLe altLt_ellZero_rZero hb_le⟩
  obtain ⟨n, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := eq_prependWord_ellZero_rZero_of_piNegTwo_eq hne hpi
  · exact hgap.elim (fun h ↦ hu n (by simpa using h)) (fun h ↦ hv n (by simpa using h))
  · exact hgap.elim (fun h ↦ hv n (by simpa using h)) (fun h ↦ hu n (by simpa using h))
/-- For a decreasing-admissible pair $(k_-, k_+)$ with $\pi_{-2}(k_-) < \pi_{-2}(k_+)$,
`piNegTwo` is injective on `omegaSpace kNeg kPos`. -/
theorem IsDecreasingAdmissible.injOn_piNegTwo {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    InjOn piNegTwo (omegaSpace kNeg kPos) :=
  injOn_piNegTwo_omegaSpace h.1 h.2.1 hlt

/-- Whenever $a_0 = 1$, $b_0 = 2$, and $\pi_{-2}(a) < \pi_{-2}(b)$, `piNegTwo` is strictly
order-preserving on `omegaSpace a b`. -/
theorem altLt_iff_piNegTwo_lt_of_mem_omegaSpace {a b : ℕ → Sym}
    (ha : a 0 = .one) (hb : b 0 = .two) (hab : piNegTwo a < piNegTwo b)
    {u v : ℕ → Sym} (hu : u ∈ omegaSpace a b) (hv : v ∈ omegaSpace a b) :
    altLt u v ↔ piNegTwo u < piNegTwo v :=
  ⟨fun huv ↦ lt_of_le_of_ne (piNegTwo_mono (altLe_of_altLt huv)) fun heq ↦
      altLt_irrefl u (injOn_piNegTwo_omegaSpace ha hb hab hu hv heq ▸ huv),
    fun hlt ↦ not_altLe_iff_altLt.mp fun hvu ↦ not_le_of_gt hlt (piNegTwo_mono hvu)⟩
/-- For a decreasing-admissible pair $(k_-, k_+)$ with $\pi_{-2}(k_-) < \pi_{-2}(k_+)$, `piNegTwo`
is strictly order-preserving on `omegaSpace kNeg kPos`. -/
theorem IsDecreasingAdmissible.altLt_iff_piNegTwo_lt {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos)
    {u v : ℕ → Sym} (hu : u ∈ omegaSpace kNeg kPos) (hv : v ∈ omegaSpace kNeg kPos) :
    altLt u v ↔ piNegTwo u < piNegTwo v :=
  altLt_iff_piNegTwo_lt_of_mem_omegaSpace h.1 h.2.1 hlt hu hv

/-- Degree-$(-2)$ circle endomorphism $m_{-2}(\theta) = -2\theta \pmod 1$ on `UnitAddCircle`. -/
def mNegTwo (θ : UnitAddCircle) : UnitAddCircle := (-2 : ℤ) • θ
theorem mNegTwo_def (θ : UnitAddCircle) : mNegTwo θ = (-2 : ℤ) • θ := rfl
@[simp] theorem mNegTwo_coe (x : ℝ) :
    mNegTwo (x : UnitAddCircle) = ((-2 * x : ℝ) : UnitAddCircle) := by
  rw [mNegTwo_def, ← AddCircle.coe_zsmul, zsmul_eq_mul]; push_cast; ring_nf
@[simp] theorem mNegTwo_zero : mNegTwo 0 = 0 := smul_zero (-2 : ℤ)
/-- `mNegTwo` preserves addition on `UnitAddCircle`. -/
theorem mNegTwo_add (x y : UnitAddCircle) : mNegTwo (x + y) = mNegTwo x + mNegTwo y :=
  smul_add (-2 : ℤ) x y
/-- `mNegTwo` preserves subtraction on `UnitAddCircle`. -/
theorem mNegTwo_sub (x y : UnitAddCircle) : mNegTwo (x - y) = mNegTwo x - mNegTwo y :=
  smul_sub (-2 : ℤ) x y
/-- `mNegTwo` commutes with negation on `UnitAddCircle`. -/
theorem mNegTwo_neg (x : UnitAddCircle) : mNegTwo (-x) = -mNegTwo x := smul_neg (-2 : ℤ) x
/-- `mNegTwo` equals the negation of the positive doubling map `Dynamics.circleMulMap 2`. -/
theorem mNegTwo_eq_neg_circleMulMap_two (θ : UnitAddCircle) :
    mNegTwo θ = -Dynamics.circleMulMap 2 θ := by
  rw [mNegTwo_def, Dynamics.circleMulMap_apply, neg_zsmul]; rfl
/-- `mNegTwo` is continuous on `UnitAddCircle`. -/
theorem continuous_mNegTwo : Continuous mNegTwo := continuous_zsmul (-2 : ℤ)

/-- Circle address $[\omega] = \pi_{-2}(\omega) \pmod 1 \in \mathrm{UnitAddCircle}$. -/
noncomputable def circleAddr (u : ℕ → Sym) : UnitAddCircle := (piNegTwo u : UnitAddCircle)
theorem circleAddr_def (u : ℕ → Sym) : circleAddr u = (piNegTwo u : UnitAddCircle) := rfl
/-- The circle address map `circleAddr : (ℕ → Sym) → UnitAddCircle` is continuous. -/
theorem continuous_circleAddr : Continuous circleAddr :=
  (AddCircle.continuous_mk' 1).comp continuous_piNegTwo
@[simp] theorem circleAddr_eZero : circleAddr eZero = 0 := by simp [circleAddr_def]
@[simp] theorem circleAddr_eOne : circleAddr eOne = 0 := by
  rw [circleAddr_def, piNegTwo_eOne]; exact AddCircle.coe_period 1
/-- Shift semiconjugacy $m_{-2}([u]) = [\sigma(u)]$ on `UnitAddCircle`. -/
@[simp] theorem mNegTwo_circleAddr (u : ℕ → Sym) :
    mNegTwo (circleAddr u) = circleAddr (shift 1 u) := by
  rw [circleAddr_def, circleAddr_def, mNegTwo_coe]
  have hrec : -2 * piNegTwo u = piNegTwo (shift 1 u) - ((u 0).toInt : ℝ) := by
    have h := piNegTwo_eq_head_shift u
    rw [← Sym.coe_toInt_eq_toReal] at h; linarith
  rw [hrec]; exact UnitAddCircle.coe_sub_int (piNegTwo (shift 1 u)) (u 0).toInt
@[simp] theorem mNegTwo_iterate_circleAddr (n : ℕ) (u : ℕ → Sym) :
    mNegTwo^[n] (circleAddr u) = circleAddr (shift n u) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, mNegTwo_circleAddr, ih, ← shift_add, add_comm]

end Papers.arxiv_2610_03327
