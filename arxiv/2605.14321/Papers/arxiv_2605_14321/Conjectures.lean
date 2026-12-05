module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urban Larsson, Hikaru Manabe, Ryohei
   Miyadera, "A Subtraction Nim with a Pass", arXiv:2605.14321,
   https://arxiv.org/abs/2605.14321. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14321.Defs

/-!
# Subtraction Nim with a Pass: Conjectures and Counterexamples

This module formalizes the conjectures, modular shift and distance definitions, and concrete
counterexamples from Section 4 of *A Subtraction Nim with a Pass* (`arXiv:2605.14321`) inside
`namespace Papers.arxiv_2605_14321`.

## Main declarations

- Helpers: `grundySubNoPass`, `grundySubPass`, `HasPassDirectMexFrom`, `EventuallyPeriodicFrom`
- Modular shift and distance: `loopShift`, `loopShift_def`, `loopShift_of_le`,
  `loopShift_lt_mem_Icc`, `loopShift_exists_nat_mul`, `subtractionDist`, `subtractionDist_def`,
  `subtractionDist_eq_of`
- Conjectures: `SubtractionConditionA`, `ConjectureOne`, `ConjectureTwo`, `ConjectureThreeA`,
  `ConjectureThreeB`, `ConjectureThreeIII`
- Counterexamples: `not_conjectureOne_2_4_7`, `not_conjectureThreeA_1_2`,
  `not_conjectureThreeB_1_1`, `not_conjectureThreeIII_1_2`

## Source correspondence

- `subtraction.tex` (`\label{conject}`, L1276–1347):
  - Definitions 12–13 (L1283–1299): `loopShift`, `subtractionDist`.
  - Conjecture 1 (`\label{conditiona}`, L1301–1308): `SubtractionConditionA`, `ConjectureOne`.
  - Conjecture 2 (L1310–1312): `ConjectureTwo`.
  - Equations `\label{conjecture1}`–`\label{conjecture3}` and Conjecture 3 `(a)`, `(b)`, `(iii)`
    (L1314–1346): `HasPassDirectMexFrom`, `EventuallyPeriodicFrom`, `ConjectureThreeA`,
    `ConjectureThreeB`, `ConjectureThreeIII`.

## Formalization Notes

- `subtraction.tex:1301–1308` (`arXiv:2605.14321`): Conjecture 1 fails for
  `S = {2, 4, 7}`, `(p, q) = (3, 7)`: `grundySubNoPass` has period `3` from `8`, every `w` has
  `subtractionDist {2, 4, 7} 2 3 7 w ≤ 3` (vacuously satisfying `SubtractionConditionA`), yet
  `Digraph.IsReverseMex` fails at `x = 3` (`not_conjectureOne_2_4_7`).
- `subtraction.tex:1331–1346` (`arXiv:2605.14321`): all three parts of Conjecture 3 fail because
  `\label{conjecture2}` (`HasPassDirectMexFrom`) omits the pass option `G(x, 0) = 0`: `(a)` fails
  at `(1, 2)` (`x = 18`, `not_conjectureThreeA_1_2`), `(b)` at `(1, 1)` (`x = 6`,
  `not_conjectureThreeB_1_1`), and `(iii)` at `(1, 2)` (`x = 10`, `not_conjectureThreeIII_1_2`).
-/

public section

namespace Papers.arxiv_2605_14321

/-! ### 1. General subtraction-game Grundy functions and tail predicates -/

/-- Grundy function of the standard subtraction game without pass on `S : Finset ℕ`. -/
noncomputable def grundySubNoPass (S : Finset ℕ) (x : ℕ) : ℕ :=
  (Digraph.subtraction S).grundy
    (Digraph.subtraction_wellFounded_flip S) (Digraph.subtraction_isOutLocallyFinite S) x

/-- Definitional unfolding of `grundySubNoPass`. -/
lemma grundySubNoPass_def (S : Finset ℕ) (x : ℕ) :
    grundySubNoPass S x = (Digraph.subtraction S).grundy
      (Digraph.subtraction_wellFounded_flip S) (Digraph.subtraction_isOutLocallyFinite S) x := by
  rfl

/-- At heap `0`, `grundySubNoPass S 0 = 0`. -/
@[simp, grind =]
theorem grundySubNoPass_zero (S : Finset ℕ) : grundySubNoPass S 0 = 0 := by
  rw [grundySubNoPass_def]; exact Digraph.grundy_subtraction_zero S

/-- Computable `Finset.mex` recurrence for `grundySubNoPass S x`. -/
theorem grundySubNoPass_eq_mex (S : Finset ℕ) (x : ℕ) :
    grundySubNoPass S x =
      ((S.filter fun s ↦ 0 < s ∧ s ≤ x).image fun s ↦ grundySubNoPass S (x - s)).mex := by
  simp only [grundySubNoPass_def]; exact Digraph.grundy_subtraction_eq_mex S x

/-- `grundySubNoPass S x = 0` if and only if `x` is a P-position of `Digraph.subtraction S`. -/
theorem grundySubNoPass_eq_zero_iff_isPPosition (S : Finset ℕ) (x : ℕ) :
    grundySubNoPass S x = 0 ↔
      (Digraph.subtraction S).IsPPosition (Digraph.subtraction_wellFounded_flip S) x := by
  rw [grundySubNoPass_def]; exact Digraph.grundy_eq_zero_iff_isPPosition

/-- Grundy function at `(x, true)` (pass available) for `Digraph.subtraction S` with pass on
`0 < ·`. -/
noncomputable def grundySubPass (S : Finset ℕ) (x : ℕ) : ℕ :=
  ((Digraph.subtraction S).withPass (0 < ·)).grundy
    (Digraph.withPass_wellFounded_flip (0 < ·) (Digraph.subtraction_wellFounded_flip S))
    ((Digraph.subtraction_isOutLocallyFinite S).withPass (0 < ·)) (x, true)

/-- Definitional unfolding of `grundySubPass`. -/
lemma grundySubPass_def (S : Finset ℕ) (x : ℕ) :
    grundySubPass S x = ((Digraph.subtraction S).withPass (0 < ·)).grundy
      (Digraph.withPass_wellFounded_flip (0 < ·) (Digraph.subtraction_wellFounded_flip S))
      ((Digraph.subtraction_isOutLocallyFinite S).withPass (0 < ·)) (x, true) := by rfl

/-- At heap `0`, `grundySubPass S 0 = 0`. -/
@[simp, grind =]
theorem grundySubPass_zero (S : Finset ℕ) : grundySubPass S 0 = 0 := by
  rw [grundySubPass_def, Digraph.grundy_subtraction_withPass_true_eq_mex_of_not_canPass S (0 < ·)
    (Nat.lt_irrefl 0)]
  rw [show S.filter (fun s ↦ 0 < s ∧ s ≤ 0) = ∅ by
    ext s; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]; omega]
  simp [Finset.mex_empty]

/-- Computable `Finset.mex` recurrence for `grundySubPass S x` when `0 < x`. -/
theorem grundySubPass_eq_mex_of_pos (S : Finset ℕ) {x : ℕ} (hx : 0 < x) :
    grundySubPass S x =
      (insert (grundySubNoPass S x)
        ((S.filter fun s ↦ 0 < s ∧ s ≤ x).image fun s ↦ grundySubPass S (x - s))).mex := by
  simp only [grundySubPass_def, grundySubNoPass_def]
  exact Digraph.grundy_subtraction_withPass_true_eq_mex_of_canPass S (0 < ·) hx

/-- Once the pass has been used at `(x, false)`, the Grundy value agrees with
`grundySubNoPass S x`. -/
@[simp, grind =]
theorem grundy_withPass_false_eq_grundySubNoPass (S : Finset ℕ) (x : ℕ) :
    ((Digraph.subtraction S).withPass (0 < ·)).grundy
      (Digraph.withPass_wellFounded_flip (0 < ·) (Digraph.subtraction_wellFounded_flip S))
      ((Digraph.subtraction_isOutLocallyFinite S).withPass (0 < ·)) (x, false) =
      grundySubNoPass S x := by
  rw [grundySubNoPass_def]; exact Digraph.grundy_withPass_false x

/-- Direct no-pass-free `mex` property from threshold `x₀`: for all `x ≥ x₀`, `grundySubPass S x`
equals the `mex` of `{grundySubPass S (x - s) | s ∈ S, 0 < s ≤ x}` without including
`grundySubNoPass S x`. -/
def HasPassDirectMexFrom (S : Finset ℕ) (x₀ : ℕ) : Prop :=
  ∀ x : ℕ, x₀ ≤ x →
    grundySubPass S x =
      ((S.filter fun s ↦ 0 < s ∧ s ≤ x).image fun s ↦ grundySubPass S (x - s)).mex

/-- Definitional unfolding of `HasPassDirectMexFrom`. -/
lemma hasPassDirectMexFrom_def (S : Finset ℕ) (x₀ : ℕ) :
    HasPassDirectMexFrom S x₀ =
      (∀ x : ℕ, x₀ ≤ x →
        grundySubPass S x =
          ((S.filter fun s ↦ 0 < s ∧ s ≤ x).image fun s ↦ grundySubPass S (x - s)).mex) := by
  rfl

/-- Characterization of `HasPassDirectMexFrom`. -/
@[simp, grind =]
theorem hasPassDirectMexFrom_iff {S : Finset ℕ} {x₀ : ℕ} :
    HasPassDirectMexFrom S x₀ ↔
      ∀ x : ℕ, x₀ ≤ x →
        grundySubPass S x =
          ((S.filter fun s ↦ 0 < s ∧ s ≤ x).image fun s ↦ grundySubPass S (x - s)).mex := by
  rfl

/-- Eventual periodicity of a sequence `f : ℕ → ℕ` from threshold `x₀` with positive period `p`. -/
def EventuallyPeriodicFrom (f : ℕ → ℕ) (x₀ : ℕ) : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ ∀ x : ℕ, x₀ ≤ x → f (x + p) = f x

/-- Definitional unfolding of `EventuallyPeriodicFrom`. -/
lemma eventuallyPeriodicFrom_def (f : ℕ → ℕ) (x₀ : ℕ) :
    EventuallyPeriodicFrom f x₀ =
      (∃ p : ℕ, 1 ≤ p ∧ ∀ x : ℕ, x₀ ≤ x → f (x + p) = f x) := by rfl

/-- Characterization of `EventuallyPeriodicFrom`. -/
@[simp, grind =]
theorem eventuallyPeriodicFrom_iff {f : ℕ → ℕ} {x₀ : ℕ} :
    EventuallyPeriodicFrom f x₀ ↔
      ∃ p : ℕ, 1 ≤ p ∧ ∀ x : ℕ, x₀ ≤ x → f (x + p) = f x := by rfl

/-- Multiples of the period preserve `f` on the periodic tail `x₀ ≤ x`. -/
theorem eventuallyPeriodicFrom_add_mul {f : ℕ → ℕ} {x₀ p : ℕ}
    (hper : ∀ x : ℕ, x₀ ≤ x → f (x + p) = f x) (k : ℕ) {x : ℕ} (hx : x₀ ≤ x) :
    f (x + k * p) = f x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ih]

/-! ### 2. Modular loop shift and distance -/

/-- Canonical shift of an integer `z : ℤ` modulo `p` into the periodic tail `[q + 1, ∞)` (and
specifically into `[q + 1, q + p]` when `z ≤ q` and `1 ≤ p`). -/
def loopShift (p q : ℕ) (z : ℤ) : ℕ :=
  if (q + 1 : ℤ) ≤ z then z.toNat
  else ((q + 1 : ℤ) + (z - (q + 1 : ℤ)) % (p : ℤ)).toNat

/-- Definitional unfolding of `loopShift`. -/
lemma loopShift_def (p q : ℕ) (z : ℤ) :
    loopShift p q z =
      if (q + 1 : ℤ) ≤ z then z.toNat
      else ((q + 1 : ℤ) + (z - (q + 1 : ℤ)) % (p : ℤ)).toNat := by rfl

/-- When `q + 1 ≤ z`, `loopShift p q z` reduces to `z.toNat`. -/
@[simp]
theorem loopShift_of_le {p q : ℕ} {z : ℤ} (hz : (q + 1 : ℤ) ≤ z) :
    loopShift p q z = z.toNat := by
  rw [loopShift_def, ite_eq_left_iff.mpr (fun h ↦ (h hz).elim)]

/-- When `1 ≤ p` and `z ≤ q`, `loopShift p q z` lands in the fundamental period block
`Set.Icc (q + 1) (q + p)`. -/
theorem loopShift_lt_mem_Icc {p q : ℕ} (hp : 1 ≤ p) {z : ℤ} (hz : z ≤ q) :
    loopShift p q z ∈ Set.Icc (q + 1) (q + p) := by
  rw [loopShift_def, ite_eq_right_iff.mpr (fun h ↦ by omega), Set.mem_Icc]
  have hppos : (0 : ℤ) < (p : ℤ) := by omega
  have hmod0 : 0 ≤ (z - (q + 1 : ℤ)) % (p : ℤ) := Int.emod_nonneg _ hppos.ne'
  have hmodlt : (z - (q + 1 : ℤ)) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hppos
  omega

/-- When `1 ≤ p` and `z ≤ q`, `loopShift p q z` equals `z + n * p` for some positive natural
number `1 ≤ n`. -/
theorem loopShift_exists_nat_mul {p q : ℕ} (hp : 1 ≤ p) {z : ℤ} (hz : z ≤ q) :
    ∃ n : ℕ, 1 ≤ n ∧ (loopShift p q z : ℤ) = z + (n : ℤ) * (p : ℤ) := by
  have hppos : (0 : ℤ) < (p : ℤ) := by omega
  have hmod0 : 0 ≤ (z - (q + 1 : ℤ)) % (p : ℤ) := Int.emod_nonneg _ hppos.ne'
  have hdiv : (z - (q + 1 : ℤ)) % (p : ℤ) +
      (p : ℤ) * ((z - (q + 1 : ℤ)) / (p : ℤ)) = z - (q + 1 : ℤ) :=
    Int.emod_add_mul_ediv _ _
  have hneg : (z - (q + 1 : ℤ)) / (p : ℤ) ≤ -1 := by
    by_contra! hge
    have hnn := Int.mul_nonneg hppos.le hge
    omega
  refine ⟨(-((z - (q + 1 : ℤ)) / (p : ℤ))).toNat, by omega, ?_⟩
  rw [loopShift_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
    Int.toNat_of_nonneg (by omega), show ((-((z - (q + 1 : ℤ)) / (p : ℤ))).toNat : ℤ) =
      -((z - (q + 1 : ℤ)) / (p : ℤ)) by omega]
  nlinarith

/-- For `1 ≤ p` and any `z : ℤ`, `q + 1 ≤ loopShift p q z`. -/
theorem loopShift_ge_succ {p q : ℕ} (hp : 1 ≤ p) (z : ℤ) : q + 1 ≤ loopShift p q z := by
  by_cases hz : (q + 1 : ℤ) ≤ z
  · rw [loopShift_of_le hz]; omega
  · exact (Set.mem_Icc.mp (loopShift_lt_mem_Icc hp (by omega))).1

/-- For `1 ≤ p` and any `z : ℤ`, `(loopShift p q z : ℤ) % (p : ℤ) = z % (p : ℤ)`. -/
theorem loopShift_emod {p q : ℕ} (hp : 1 ≤ p) (z : ℤ) :
    (loopShift p q z : ℤ) % (p : ℤ) = z % (p : ℤ) := by
  by_cases hz : (q + 1 : ℤ) ≤ z
  · rw [loopShift_of_le hz, Int.toNat_of_nonneg (by omega)]
  · obtain ⟨n, _, hn⟩ := loopShift_exists_nat_mul hp (by omega : z ≤ q)
    rw [hn, Int.add_mul_emod_self_right]

/-- Distance from a position `w` to the nearest preceding P-position along steps of size `s₁`
modulo the period `p` above threshold `q + 1`. -/
noncomputable def subtractionDist (S : Finset ℕ) (s₁ p q w : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧
    grundySubNoPass S (loopShift p q ((w : ℤ) - (k : ℤ) * (s₁ : ℤ))) = 0}

/-- Definitional unfolding of `subtractionDist`. -/
lemma subtractionDist_def (S : Finset ℕ) (s₁ p q w : ℕ) :
    subtractionDist S s₁ p q w =
      sInf {k : ℕ | 1 ≤ k ∧
        grundySubNoPass S (loopShift p q ((w : ℤ) - (k : ℤ) * (s₁ : ℤ))) = 0} := by rfl

/-- Unfolding `subtractionDist` directly in terms of `Digraph.subtraction`. -/
lemma subtractionDist_eq_sInf (S : Finset ℕ) (s₁ p q w : ℕ) :
    subtractionDist S s₁ p q w =
      sInf {k : ℕ | 1 ≤ k ∧
        (Digraph.subtraction S).grundy (Digraph.subtraction_wellFounded_flip S)
          (Digraph.subtraction_isOutLocallyFinite S)
          (loopShift p q ((w : ℤ) - (k : ℤ) * (s₁ : ℤ))) = 0} := by rfl

/-- Upper bound on `subtractionDist` from an explicit witness `k ≥ 1`. -/
theorem subtractionDist_le_of {S : Finset ℕ} {s₁ p q w k : ℕ} (hk : 1 ≤ k)
    (h0 : grundySubNoPass S (loopShift p q ((w : ℤ) - (k : ℤ) * (s₁ : ℤ))) = 0) :
    subtractionDist S s₁ p q w ≤ k := by
  rw [subtractionDist_def]
  exact Nat.sInf_le ⟨hk, h0⟩

/-- Exact characterization of `subtractionDist`: if `k ≥ 1` gives a P-position after `loopShift`
and no `1 ≤ j < k` does, then `subtractionDist S s₁ p q w = k`. -/
theorem subtractionDist_eq_of {S : Finset ℕ} {s₁ p q w k : ℕ} (hk : 1 ≤ k)
    (h0 : grundySubNoPass S (loopShift p q ((w : ℤ) - (k : ℤ) * (s₁ : ℤ))) = 0)
    (hmin : ∀ j : ℕ, 1 ≤ j → j < k →
      grundySubNoPass S (loopShift p q ((w : ℤ) - (j : ℤ) * (s₁ : ℤ))) ≠ 0) :
    subtractionDist S s₁ p q w = k := by
  refine le_antisymm (subtractionDist_le_of hk h0) ?_
  rw [subtractionDist_def]
  have hne : {j : ℕ | 1 ≤ j ∧
      grundySubNoPass S (loopShift p q ((w : ℤ) - (j : ℤ) * (s₁ : ℤ))) = 0}.Nonempty :=
    ⟨k, hk, h0⟩
  obtain ⟨hj1, hj0⟩ := Nat.sInf_mem hne
  by_contra! hlt
  exact hmin _ hj1 hlt hj0

/-! ### 3. Conjecture predicates -/

/-- Backward-step parity condition on a three-element subtraction set `{s₁, s₂, s₃}` with period
`p` and threshold `q`: for every P-position `w` whose backward step distance along `s₁` is
`2 * m` with `2 ≤ m`, shifting `w + s₃ - s₁` produces an N-position while shifting
`w + s₃ - 3 * s₁` produces a P-position. -/
def SubtractionConditionA (s₁ s₂ s₃ p q : ℕ) : Prop :=
  ∀ w : ℕ, grundySubNoPass {s₁, s₂, s₃} w = 0 →
    (∃ m : ℕ, 2 ≤ m ∧ subtractionDist {s₁, s₂, s₃} s₁ p q w = 2 * m) →
    grundySubNoPass {s₁, s₂, s₃} (loopShift p q ((w : ℤ) + (s₃ : ℤ) - (s₁ : ℤ))) ≠ 0 ∧
      grundySubNoPass {s₁, s₂, s₃} (loopShift p q ((w : ℤ) + (s₃ : ℤ) - 3 * (s₁ : ℤ))) = 0

/-- Definitional unfolding of `SubtractionConditionA`. -/
lemma subtractionConditionA_def (s₁ s₂ s₃ p q : ℕ) :
    SubtractionConditionA s₁ s₂ s₃ p q =
      (∀ w : ℕ, grundySubNoPass {s₁, s₂, s₃} w = 0 →
        (∃ m : ℕ, 2 ≤ m ∧ subtractionDist {s₁, s₂, s₃} s₁ p q w = 2 * m) →
        grundySubNoPass {s₁, s₂, s₃} (loopShift p q ((w : ℤ) + (s₃ : ℤ) - (s₁ : ℤ))) ≠ 0 ∧
          grundySubNoPass {s₁, s₂, s₃}
            (loopShift p q ((w : ℤ) + (s₃ : ℤ) - 3 * (s₁ : ℤ))) = 0) := by rfl

/-- Characterization of `SubtractionConditionA`. -/
@[simp, grind =]
theorem subtractionConditionA_iff {s₁ s₂ s₃ p q : ℕ} :
    SubtractionConditionA s₁ s₂ s₃ p q ↔
      ∀ w : ℕ, grundySubNoPass {s₁, s₂, s₃} w = 0 →
        (∃ m : ℕ, 2 ≤ m ∧ subtractionDist {s₁, s₂, s₃} s₁ p q w = 2 * m) →
        grundySubNoPass {s₁, s₂, s₃} (loopShift p q ((w : ℤ) + (s₃ : ℤ) - (s₁ : ℤ))) ≠ 0 ∧
          grundySubNoPass {s₁, s₂, s₃}
            (loopShift p q ((w : ℤ) + (s₃ : ℤ) - 3 * (s₁ : ℤ))) = 0 := .rfl

/-- Equivalence predicting that `{s₁, s₂, s₃}` has the global reverse-mex property if and only
if `SubtractionConditionA s₁ s₂ s₃ p q` holds. -/
def ConjectureOne (s₁ s₂ s₃ p q : ℕ) : Prop :=
  Digraph.IsReverseMex {s₁, s₂, s₃} (grundySubNoPass {s₁, s₂, s₃}) ↔
    SubtractionConditionA s₁ s₂ s₃ p q

/-- Definitional unfolding of `ConjectureOne`. -/
lemma conjectureOne_def (s₁ s₂ s₃ p q : ℕ) :
    ConjectureOne s₁ s₂ s₃ p q =
      (Digraph.IsReverseMex {s₁, s₂, s₃} (grundySubNoPass {s₁, s₂, s₃}) ↔
        SubtractionConditionA s₁ s₂ s₃ p q) := by rfl

/-- Characterization of `ConjectureOne`. -/
@[simp, grind =]
theorem conjectureOne_iff {s₁ s₂ s₃ p q : ℕ} :
    ConjectureOne s₁ s₂ s₃ p q ↔
      (Digraph.IsReverseMex {s₁, s₂, s₃} (grundySubNoPass {s₁, s₂, s₃}) ↔
        SubtractionConditionA s₁ s₂ s₃ p q) := .rfl

/-- Prediction that every additive triple `s₃ = s₁ + s₂` with `0 < s₁ < s₂ < s₃` and eventual
period `p ≥ 1` above `q + 1` (`q ≥ 1`) satisfies `SubtractionConditionA s₁ s₂ s₃ p q`. -/
def ConjectureTwo : Prop :=
  ∀ s₁ s₂ s₃ p q : ℕ,
    0 < s₁ → s₁ < s₂ → s₂ < s₃ → s₃ = s₁ + s₂ → 1 ≤ p → 1 ≤ q →
    (∀ x : ℕ, q + 1 ≤ x →
      grundySubNoPass {s₁, s₂, s₃} (x + p) = grundySubNoPass {s₁, s₂, s₃} x) →
    SubtractionConditionA s₁ s₂ s₃ p q

/-- Definitional unfolding of `ConjectureTwo`. -/
lemma conjectureTwo_def :
    ConjectureTwo =
      (∀ s₁ s₂ s₃ p q : ℕ,
        0 < s₁ → s₁ < s₂ → s₂ < s₃ → s₃ = s₁ + s₂ → 1 ≤ p → 1 ≤ q →
        (∀ x : ℕ, q + 1 ≤ x →
          grundySubNoPass {s₁, s₂, s₃} (x + p) = grundySubNoPass {s₁, s₂, s₃} x) →
        SubtractionConditionA s₁ s₂ s₃ p q) := by rfl

/-- Characterization of `ConjectureTwo`. -/
theorem conjectureTwo_iff :
    ConjectureTwo ↔
      ∀ s₁ s₂ s₃ p q : ℕ,
        0 < s₁ → s₁ < s₂ → s₂ < s₃ → s₃ = s₁ + s₂ → 1 ≤ p → 1 ≤ q →
        (∀ x : ℕ, q + 1 ≤ x →
          grundySubNoPass {s₁, s₂, s₃} (x + p) = grundySubNoPass {s₁, s₂, s₃} x) →
        SubtractionConditionA s₁ s₂ s₃ p q := .rfl

/-- Conjecture for the pass family `{a, 2 * a * n, 2 * a * n + a}` from `6 * a * n + 4 * a + 1`. -/
def ConjectureThreeA (a n : ℕ) : Prop :=
  Digraph.IsReverseMex {a, 2 * a * n, 2 * a * n + a}
      (grundySubNoPass {a, 2 * a * n, 2 * a * n + a}) ∧
    HasPassDirectMexFrom {a, 2 * a * n, 2 * a * n + a} (6 * a * n + 4 * a + 1) ∧
    Digraph.IsReverseMexFrom {a, 2 * a * n, 2 * a * n + a}
      (grundySubPass {a, 2 * a * n, 2 * a * n + a}) (6 * a * n + 4 * a + 1) ∧
    EventuallyPeriodicFrom (grundySubPass {a, 2 * a * n, 2 * a * n + a}) (6 * a * n + 4 * a + 1)

/-- Definitional unfolding of `ConjectureThreeA`. -/
lemma conjectureThreeA_def (a n : ℕ) :
    ConjectureThreeA a n =
      (Digraph.IsReverseMex {a, 2 * a * n, 2 * a * n + a}
          (grundySubNoPass {a, 2 * a * n, 2 * a * n + a}) ∧
        HasPassDirectMexFrom {a, 2 * a * n, 2 * a * n + a} (6 * a * n + 4 * a + 1) ∧
        Digraph.IsReverseMexFrom {a, 2 * a * n, 2 * a * n + a}
          (grundySubPass {a, 2 * a * n, 2 * a * n + a}) (6 * a * n + 4 * a + 1) ∧
        EventuallyPeriodicFrom (grundySubPass {a, 2 * a * n, 2 * a * n + a})
          (6 * a * n + 4 * a + 1)) := by rfl

/-- Characterization of `ConjectureThreeA`. -/
theorem conjectureThreeA_iff {a n : ℕ} :
    ConjectureThreeA a n ↔
      Digraph.IsReverseMex {a, 2 * a * n, 2 * a * n + a}
          (grundySubNoPass {a, 2 * a * n, 2 * a * n + a}) ∧
        HasPassDirectMexFrom {a, 2 * a * n, 2 * a * n + a} (6 * a * n + 4 * a + 1) ∧
        Digraph.IsReverseMexFrom {a, 2 * a * n, 2 * a * n + a}
          (grundySubPass {a, 2 * a * n, 2 * a * n + a}) (6 * a * n + 4 * a + 1) ∧
        EventuallyPeriodicFrom (grundySubPass {a, 2 * a * n, 2 * a * n + a})
          (6 * a * n + 4 * a + 1) := .rfl

/-- Conjecture for the pass family `{a, (2 * n + 1) * a, (2 * n + 3) * a}` from
`a * (2 * n + 3) + 1`, including the global bound `grundySubPass S x < 4`. -/
def ConjectureThreeB (a n : ℕ) : Prop :=
  Digraph.IsReverseMex {a, (2 * n + 1) * a, (2 * n + 3) * a}
      (grundySubNoPass {a, (2 * n + 1) * a, (2 * n + 3) * a}) ∧
    HasPassDirectMexFrom {a, (2 * n + 1) * a, (2 * n + 3) * a} (a * (2 * n + 3) + 1) ∧
    Digraph.IsReverseMexFrom {a, (2 * n + 1) * a, (2 * n + 3) * a}
      (grundySubPass {a, (2 * n + 1) * a, (2 * n + 3) * a}) (a * (2 * n + 3) + 1) ∧
    (∀ x : ℕ, grundySubPass {a, (2 * n + 1) * a, (2 * n + 3) * a} x < 4) ∧
    EventuallyPeriodicFrom (grundySubPass {a, (2 * n + 1) * a, (2 * n + 3) * a})
      (a * (2 * n + 3) + 1)

/-- Definitional unfolding of `ConjectureThreeB`. -/
lemma conjectureThreeB_def (a n : ℕ) :
    ConjectureThreeB a n =
      (Digraph.IsReverseMex {a, (2 * n + 1) * a, (2 * n + 3) * a}
          (grundySubNoPass {a, (2 * n + 1) * a, (2 * n + 3) * a}) ∧
        HasPassDirectMexFrom {a, (2 * n + 1) * a, (2 * n + 3) * a} (a * (2 * n + 3) + 1) ∧
        Digraph.IsReverseMexFrom {a, (2 * n + 1) * a, (2 * n + 3) * a}
          (grundySubPass {a, (2 * n + 1) * a, (2 * n + 3) * a}) (a * (2 * n + 3) + 1) ∧
        (∀ x : ℕ, grundySubPass {a, (2 * n + 1) * a, (2 * n + 3) * a} x < 4) ∧
        EventuallyPeriodicFrom (grundySubPass {a, (2 * n + 1) * a, (2 * n + 3) * a})
          (a * (2 * n + 3) + 1)) := by rfl

/-- Characterization of `ConjectureThreeB`. -/
theorem conjectureThreeB_iff {a n : ℕ} :
    ConjectureThreeB a n ↔
      Digraph.IsReverseMex {a, (2 * n + 1) * a, (2 * n + 3) * a}
          (grundySubNoPass {a, (2 * n + 1) * a, (2 * n + 3) * a}) ∧
        HasPassDirectMexFrom {a, (2 * n + 1) * a, (2 * n + 3) * a} (a * (2 * n + 3) + 1) ∧
        Digraph.IsReverseMexFrom {a, (2 * n + 1) * a, (2 * n + 3) * a}
          (grundySubPass {a, (2 * n + 1) * a, (2 * n + 3) * a}) (a * (2 * n + 3) + 1) ∧
        (∀ x : ℕ, grundySubPass {a, (2 * n + 1) * a, (2 * n + 3) * a} x < 4) ∧
        EventuallyPeriodicFrom (grundySubPass {a, (2 * n + 1) * a, (2 * n + 3) * a})
          (a * (2 * n + 3) + 1) := .rfl

/-- Conjecture for the pass family `{a, (2 * n + 1) * a, (2 * n + 5) * a}` from
`a * (2 * n + 5) + 1`, including the global bound `grundySubPass S x < 4`. -/
def ConjectureThreeIII (a n : ℕ) : Prop :=
  Digraph.IsReverseMex {a, (2 * n + 1) * a, (2 * n + 5) * a}
      (grundySubNoPass {a, (2 * n + 1) * a, (2 * n + 5) * a}) ∧
    HasPassDirectMexFrom {a, (2 * n + 1) * a, (2 * n + 5) * a} (a * (2 * n + 5) + 1) ∧
    Digraph.IsReverseMexFrom {a, (2 * n + 1) * a, (2 * n + 5) * a}
      (grundySubPass {a, (2 * n + 1) * a, (2 * n + 5) * a}) (a * (2 * n + 5) + 1) ∧
    (∀ x : ℕ, grundySubPass {a, (2 * n + 1) * a, (2 * n + 5) * a} x < 4) ∧
    EventuallyPeriodicFrom (grundySubPass {a, (2 * n + 1) * a, (2 * n + 5) * a})
      (a * (2 * n + 5) + 1)

/-- Definitional unfolding of `ConjectureThreeIII`. -/
lemma conjectureThreeIII_def (a n : ℕ) :
    ConjectureThreeIII a n =
      (Digraph.IsReverseMex {a, (2 * n + 1) * a, (2 * n + 5) * a}
          (grundySubNoPass {a, (2 * n + 1) * a, (2 * n + 5) * a}) ∧
        HasPassDirectMexFrom {a, (2 * n + 1) * a, (2 * n + 5) * a} (a * (2 * n + 5) + 1) ∧
        Digraph.IsReverseMexFrom {a, (2 * n + 1) * a, (2 * n + 5) * a}
          (grundySubPass {a, (2 * n + 1) * a, (2 * n + 5) * a}) (a * (2 * n + 5) + 1) ∧
        (∀ x : ℕ, grundySubPass {a, (2 * n + 1) * a, (2 * n + 5) * a} x < 4) ∧
        EventuallyPeriodicFrom (grundySubPass {a, (2 * n + 1) * a, (2 * n + 5) * a})
          (a * (2 * n + 5) + 1)) := by rfl

/-- Characterization of `ConjectureThreeIII`. -/
theorem conjectureThreeIII_iff {a n : ℕ} :
    ConjectureThreeIII a n ↔
      Digraph.IsReverseMex {a, (2 * n + 1) * a, (2 * n + 5) * a}
          (grundySubNoPass {a, (2 * n + 1) * a, (2 * n + 5) * a}) ∧
        HasPassDirectMexFrom {a, (2 * n + 1) * a, (2 * n + 5) * a} (a * (2 * n + 5) + 1) ∧
        Digraph.IsReverseMexFrom {a, (2 * n + 1) * a, (2 * n + 5) * a}
          (grundySubPass {a, (2 * n + 1) * a, (2 * n + 5) * a}) (a * (2 * n + 5) + 1) ∧
        (∀ x : ℕ, grundySubPass {a, (2 * n + 1) * a, (2 * n + 5) * a} x < 4) ∧
        EventuallyPeriodicFrom (grundySubPass {a, (2 * n + 1) * a, (2 * n + 5) * a})
          (a * (2 * n + 5) + 1) := .rfl

/-! ### 4. Small-prefix computable evaluator for finite Grundy verification -/

private def revBothList (S : Finset ℕ) : ℕ → List ℕ × List ℕ
  | 0 => ([], [])
  | k + 1 =>
    let p := revBothList S k
    let v0 := ((S.filter fun s ↦ 0 < s ∧ s ≤ k).image fun s ↦ (p.1[s - 1]?).getD 0).mex
    let v1 := if k = 0 then 0 else
      (insert v0 ((S.filter fun s ↦ 0 < s ∧ s ≤ k).image fun s ↦ (p.2[s - 1]?).getD 0)).mex
    (v0 :: p.1, v1 :: p.2)

private lemma length_revBothList (S : Finset ℕ) (n : ℕ) :
    (revBothList S n).1.length = n ∧ (revBothList S n).2.length = n := by
  induction n with
  | zero => simp [revBothList]
  | succ k ih => simp only [revBothList, List.length_cons, ih, and_self]

private theorem getElem_revBothList (S : Finset ℕ) (n i : ℕ) (hi : i < n) :
    (revBothList S n).1[n - 1 - i]'(by rw [(length_revBothList S n).1]; omega) =
        grundySubNoPass S i ∧
      (revBothList S n).2[n - 1 - i]'(by rw [(length_revBothList S n).2]; omega) =
        grundySubPass S i := by
  induction n generalizing i with
  | zero => omega
  | succ k ih =>
    have hlen := length_revBothList S k
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hik | rfl
    · simpa only [revBothList, show k + 1 - 1 - i = (k - 1 - i) + 1 by omega,
        List.getElem_cons_succ] using ih i hik
    · simp only [revBothList, show i + 1 - 1 - i = 0 by omega, List.getElem_cons_zero]
      have himg0 : ((S.filter fun s ↦ 0 < s ∧ s ≤ i).image fun s ↦
            ((revBothList S i).1[s - 1]?).getD 0) =
          ((S.filter fun s ↦ 0 < s ∧ s ≤ i).image fun s ↦ grundySubNoPass S (i - s)) := by
        refine Finset.image_congr fun s hs ↦ ?_
        obtain ⟨_, hsle⟩ := (Finset.mem_filter.mp hs).2
        rw [List.getElem?_eq_getElem (by rw [hlen.1]; omega), Option.getD_some]
        simpa only [show i - 1 - (i - s) = s - 1 by omega] using (ih (i - s) (by omega)).1
      have hv0 : ((S.filter fun s ↦ 0 < s ∧ s ≤ i).image fun s ↦
            ((revBothList S i).1[s - 1]?).getD 0).mex = grundySubNoPass S i := by
        rw [himg0, ← grundySubNoPass_eq_mex]
      refine ⟨hv0, ?_⟩
      by_cases hi0 : i = 0
      · subst hi0; simp [grundySubPass_zero]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hi0 h).elim), hv0]
        have himg1 : ((S.filter fun s ↦ 0 < s ∧ s ≤ i).image fun s ↦
              ((revBothList S i).2[s - 1]?).getD 0) =
            ((S.filter fun s ↦ 0 < s ∧ s ≤ i).image fun s ↦ grundySubPass S (i - s)) := by
          refine Finset.image_congr fun s hs ↦ ?_
          obtain ⟨_, hsle⟩ := (Finset.mem_filter.mp hs).2
          rw [List.getElem?_eq_getElem (by rw [hlen.2]; omega), Option.getD_some]
          simpa only [show i - 1 - (i - s) = s - 1 by omega] using (ih (i - s) (by omega)).2
        rw [himg1, ← grundySubPass_eq_mex_of_pos S (Nat.pos_of_ne_zero hi0)]

private lemma grundySubPass_eq_revBoth (S : Finset ℕ) {n : ℕ} {l : List ℕ}
    (htab : (revBothList S n).2 = l) {i v : ℕ} (hi : i < n) (hl : l[n - 1 - i]? = some v) :
    grundySubPass S i = v := by
  have hlt : n - 1 - i < (revBothList S n).2.length := by rw [(length_revBothList S n).2]; omega
  have h1 : (revBothList S n).2[n - 1 - i]? = some (grundySubPass S i) := by
    rw [List.getElem?_eq_getElem hlt, (getElem_revBothList S n i hi).2]
  rw [htab, hl] at h1
  exact Option.some.inj h1.symm

/-! ### 5. Counterexample for `{2, 4, 7}` with `(p, q) = (3, 7)` -/

private lemma step_2_4_7 {x : ℕ} (hx : 7 ≤ x) :
    grundySubNoPass {2, 4, 7} x =
      ({grundySubNoPass {2, 4, 7} (x - 2), grundySubNoPass {2, 4, 7} (x - 4),
        grundySubNoPass {2, 4, 7} (x - 7)} : Finset ℕ).mex := by
  have hfilt : ({2, 4, 7} : Finset ℕ).filter (fun s ↦ 0 < s ∧ s ≤ x) = {2, 4, 7} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, by rintro (rfl | rfl | rfl) <;> refine ⟨by simp, by omega, by omega⟩⟩
  rw [grundySubNoPass_eq_mex, hfilt]
  simp only [Finset.image_insert, Finset.image_singleton]

private lemma grundySubNoPass_2_4_7_lt17 {i : ℕ} (hi : i < 17) :
    grundySubNoPass {2, 4, 7} i =
      ([0, 0, 1, 1, 2, 2, 0, 3, 1, 0, 2, 1, 0, 2, 1, 0, 2] : List ℕ)[i]'(by simp; omega) := by
  have htab : (revBothList {2, 4, 7} 17).1 =
      [2, 0, 1, 2, 0, 1, 2, 0, 1, 3, 0, 2, 2, 1, 1, 0, 0] := by decide
  have hcheck : ∀ j < 17,
      ([2, 0, 1, 2, 0, 1, 2, 0, 1, 3, 0, 2, 2, 1, 1, 0, 0] : List ℕ)[17 - 1 - j]? =
        ([0, 0, 1, 1, 2, 2, 0, 3, 1, 0, 2, 1, 0, 2, 1, 0, 2] : List ℕ)[j]? := by decide
  have h1 : (revBothList {2, 4, 7} 17).1[17 - 1 - i]? = some (grundySubNoPass {2, 4, 7} i) := by
    rw [List.getElem?_eq_getElem (by rw [(length_revBothList _ _).1]; omega),
      (getElem_revBothList {2, 4, 7} 17 i hi).1]
  rw [htab, hcheck i hi, List.getElem?_eq_getElem (by simp; omega)] at h1
  exact (Option.some.inj h1).symm

/-- Closed-form period-3 pattern for `grundySubNoPass {2, 4, 7}` on `x ≥ 8`. -/
theorem grundySubNoPass_2_4_7_pattern (k : ℕ) :
    grundySubNoPass {2, 4, 7} (3 * k + 8) = 1 ∧
      grundySubNoPass {2, 4, 7} (3 * k + 9) = 0 ∧
      grundySubNoPass {2, 4, 7} (3 * k + 10) = 2 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < 3
    · interval_cases k <;> exact ⟨grundySubNoPass_2_4_7_lt17 (by omega),
        grundySubNoPass_2_4_7_lt17 (by omega), grundySubNoPass_2_4_7_lt17 (by omega)⟩
    · have h8 : grundySubNoPass {2, 4, 7} (3 * k + 8) = 1 := by
        rw [step_2_4_7 (by omega), show 3 * k + 8 - 2 = 3 * (k - 1) + 9 by omega,
          (ih (k - 1) (by omega)).2.1, show 3 * k + 8 - 4 = 3 * (k - 2) + 10 by omega,
          (ih (k - 2) (by omega)).2.2, show 3 * k + 8 - 7 = 3 * (k - 3) + 10 by omega,
          (ih (k - 3) (by omega)).2.2]
        decide
      have h9 : grundySubNoPass {2, 4, 7} (3 * k + 9) = 0 := by
        rw [step_2_4_7 (by omega), show 3 * k + 9 - 2 = 3 * (k - 1) + 10 by omega,
          (ih (k - 1) (by omega)).2.2, show 3 * k + 9 - 4 = 3 * (k - 1) + 8 by omega,
          (ih (k - 1) (by omega)).1, show 3 * k + 9 - 7 = 3 * (k - 2) + 8 by omega,
          (ih (k - 2) (by omega)).1]
        decide
      have h10 : grundySubNoPass {2, 4, 7} (3 * k + 10) = 2 := by
        rw [step_2_4_7 (by omega), show 3 * k + 10 - 2 = 3 * k + 8 by omega, h8,
          show 3 * k + 10 - 4 = 3 * (k - 1) + 9 by omega, (ih (k - 1) (by omega)).2.1,
          show 3 * k + 10 - 7 = 3 * (k - 2) + 9 by omega, (ih (k - 2) (by omega)).2.1]
        decide
      exact ⟨h8, h9, h10⟩

/-- Eventual periodicity of `grundySubNoPass {2, 4, 7}` with period `p = 3` from `8 = q + 1`. -/
theorem grundySubNoPass_2_4_7_periodic (x : ℕ) (hx : 8 ≤ x) :
    grundySubNoPass {2, 4, 7} (x + 3) = grundySubNoPass {2, 4, 7} x := by
  let k := (x - 8) / 3
  rcases (by omega : (x - 8) % 3 = 0 ∨ (x - 8) % 3 = 1 ∨ (x - 8) % 3 = 2) with h0 | h1 | h2
  · rw [show x = 3 * k + 8 by omega, show 3 * k + 8 + 3 = 3 * (k + 1) + 8 by omega,
      (grundySubNoPass_2_4_7_pattern k).1, (grundySubNoPass_2_4_7_pattern (k + 1)).1]
  · rw [show x = 3 * k + 9 by omega, show 3 * k + 9 + 3 = 3 * (k + 1) + 9 by omega,
      (grundySubNoPass_2_4_7_pattern k).2.1, (grundySubNoPass_2_4_7_pattern (k + 1)).2.1]
  · rw [show x = 3 * k + 10 by omega, show 3 * k + 10 + 3 = 3 * (k + 1) + 10 by omega,
      (grundySubNoPass_2_4_7_pattern k).2.2, (grundySubNoPass_2_4_7_pattern (k + 1)).2.2]

/-- Joint verification of all parameter and periodicity preconditions for `{2, 4, 7}`
with `p = 3` and `q = 7`. -/
theorem subtraction_2_4_7_preconditions :
    0 < 2 ∧ 2 < 4 ∧ 4 < 7 ∧ 1 ≤ 3 ∧ 1 ≤ 7 ∧
      ∀ x : ℕ, 8 ≤ x → grundySubNoPass {2, 4, 7} (x + 3) = grundySubNoPass {2, 4, 7} x :=
  ⟨by omega, by omega, by omega, by omega, by omega, grundySubNoPass_2_4_7_periodic⟩

/-- For `S = {2, 4, 7}`, `p = 3`, `q = 7`, every position `w` has `subtractionDist ≤ 3`. -/
theorem subtractionDist_2_4_7_le_three (w : ℕ) : subtractionDist {2, 4, 7} 2 3 7 w ≤ 3 := by
  let k : ℕ := if w % 3 = 0 then 3 else if w % 3 = 1 then 2 else 1
  have hk : 1 ≤ k ∧ k ≤ 3 := by dsimp [k]; split_ifs <;> omega
  have hmodw : ((w : ℤ) - (k : ℤ) * 2) % (3 : ℤ) = 0 := by dsimp [k]; split_ifs <;> omega
  have hy := loopShift_ge_succ (q := 7) (by omega : 1 ≤ 3) ((w : ℤ) - (k : ℤ) * 2)
  have hmod := loopShift_emod (q := 7) (by omega : 1 ≤ 3) ((w : ℤ) - (k : ℤ) * 2)
  have hnat : loopShift 3 7 ((w : ℤ) - (k : ℤ) * 2) % 3 = 0 := by
    change (loopShift 3 7 ((w : ℤ) - (k : ℤ) * 2) : ℤ) % (3 : ℕ) = _ at hmod
    norm_num at hmod; omega
  refine le_trans (subtractionDist_le_of hk.1 ?_) hk.2
  rw [show ((w : ℤ) - (k : ℤ) * (2 : ℕ)) = (w : ℤ) - (k : ℤ) * 2 from rfl,
    show loopShift 3 7 ((w : ℤ) - (k : ℤ) * 2) =
      3 * ((loopShift 3 7 ((w : ℤ) - (k : ℤ) * 2) - 9) / 3) + 9 by omega]
  exact (grundySubNoPass_2_4_7_pattern _).2.1

/-- `SubtractionConditionA 2 4 7 3 7` holds vacuously because `subtractionDist ≤ 3`. -/
theorem subtractionConditionA_2_4_7 : SubtractionConditionA 2 4 7 3 7 := by
  rw [subtractionConditionA_iff]
  intro w _ ⟨m, hm, hdist⟩
  have := subtractionDist_2_4_7_le_three w; omega

/-- Global reverse-mex fails for `{2, 4, 7}` at `x = 3`. -/
theorem not_isReverseMex_2_4_7 : ¬ Digraph.IsReverseMex {2, 4, 7} (grundySubNoPass {2, 4, 7}) := by
  intro hrev
  have h3 := (Digraph.isReverseMex_iff.mp hrev) 3
  rw [Digraph.isReverseMexAt_def, show ({2, 4, 7} : Finset ℕ).filter (0 < ·) = {2, 4, 7} by
    decide, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
    grundySubNoPass_2_4_7_lt17 (by omega), grundySubNoPass_2_4_7_lt17 (by omega),
    grundySubNoPass_2_4_7_lt17 (by omega), grundySubNoPass_2_4_7_lt17 (by omega)] at h3
  exact absurd h3 (by decide)

/-- Counterexample refuting `ConjectureOne 2 4 7 3 7`. -/
theorem not_conjectureOne_2_4_7 : ¬ ConjectureOne 2 4 7 3 7 := by
  rw [conjectureOne_iff]
  exact fun heqv ↦ not_isReverseMex_2_4_7 (heqv.mpr subtractionConditionA_2_4_7)

/-- Universal refutation of `ConjectureOne` under all order, positivity, and periodicity
preconditions. -/
theorem not_forall_conjectureOne :
    ¬ ∀ s₁ s₂ s₃ p q : ℕ, 0 < s₁ → s₁ < s₂ → s₂ < s₃ → 1 ≤ p → 1 ≤ q →
      (∀ x : ℕ, q + 1 ≤ x →
        grundySubNoPass {s₁, s₂, s₃} (x + p) = grundySubNoPass {s₁, s₂, s₃} x) →
      ConjectureOne s₁ s₂ s₃ p q := by
  intro hall
  obtain ⟨h1, h2, h3, h4, h5, hper⟩ := subtraction_2_4_7_preconditions
  exact not_conjectureOne_2_4_7 (hall 2 4 7 3 7 h1 h2 h3 h4 h5 hper)

/-! ### 6. Counterexamples to the pass-game conjectures -/

private lemma not_hasPassDirectMexFrom_triple {s₁ s₂ s₃ x₀ x : ℕ}
    (hord : 0 < s₁ ∧ 0 < s₂ ∧ 0 < s₃ ∧ x₀ ≤ x ∧ s₁ ≤ x ∧ s₂ ≤ x ∧ s₃ ≤ x) {l : List ℕ}
    (htab : (revBothList {s₁, s₂, s₃} (x + 1)).2 = l) {v₀ v₁ v₂ v₃ : ℕ}
    (h0 : l[0]? = some v₀) (h1 : l[s₁]? = some v₁) (h2 : l[s₂]? = some v₂)
    (h3 : l[s₃]? = some v₃) (hne : v₀ ≠ ({v₁, v₂, v₃} : Finset ℕ).mex) :
    ¬ HasPassDirectMexFrom {s₁, s₂, s₃} x₀ := by
  rcases hord with ⟨hs₁, hs₂, hs₃, hx, hle₁, hle₂, hle₃⟩
  intro hdirect
  have h := (hasPassDirectMexFrom_iff.mp hdirect) x hx
  have hfilt : ({s₁, s₂, s₃} : Finset ℕ).filter (fun s ↦ 0 < s ∧ s ≤ x) = {s₁, s₂, s₃} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun a ↦ a.1, by rintro (rfl | rfl | rfl) <;> refine ⟨by simp, by omega, by omega⟩⟩
  rw [hfilt, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
    grundySubPass_eq_revBoth {s₁, s₂, s₃} htab (i := x) (by omega) (by simpa using h0),
    grundySubPass_eq_revBoth {s₁, s₂, s₃} htab (i := x - s₁) (by omega)
      (by simpa [Nat.sub_sub_self hle₁] using h1),
    grundySubPass_eq_revBoth {s₁, s₂, s₃} htab (i := x - s₂) (by omega)
      (by simpa [Nat.sub_sub_self hle₂] using h2),
    grundySubPass_eq_revBoth {s₁, s₂, s₃} htab (i := x - s₃) (by omega)
      (by simpa [Nat.sub_sub_self hle₃] using h3)] at h
  exact hne h

/-- Counterexample refuting `ConjectureThreeA 1 2` (`S = {1, 4, 5}`, `x₀ = 17`), where
`HasPassDirectMexFrom {1, 4, 5} 17` fails at `x = 18`. -/
theorem not_conjectureThreeA_1_2 : ¬ ConjectureThreeA 1 2 := by
  rw [conjectureThreeA_iff]
  rintro ⟨_, hdirect, _, _⟩
  rw [show ({1, 2 * 1 * 2, 2 * 1 * 2 + 1} : Finset ℕ) = {1, 4, 5} by decide] at hdirect
  exact not_hasPassDirectMexFrom_triple (x₀ := 6 * 1 * 2 + 4 * 1 + 1) (x := 18) (by omega)
    (by decide : (revBothList {1, 4, 5} 19).2 =
      [4, 2, 1, 0, 3, 1, 0, 3, 1, 0, 3, 2, 0, 4, 1, 0, 1, 2, 0])
    rfl rfl rfl rfl (by decide) hdirect

/-- Universal refutation of Conjecture 3(a) for positive integers `1 ≤ a`, `1 ≤ n`. -/
theorem not_forall_conjectureThreeA :
    ¬ ∀ a n : ℕ, 1 ≤ a → 1 ≤ n → ConjectureThreeA a n :=
  fun hall ↦ not_conjectureThreeA_1_2 (hall 1 2 (by omega) (by omega))

/-- Counterexample refuting `ConjectureThreeB 1 1` (`S = {1, 3, 5}`, `x₀ = 6`), where
`HasPassDirectMexFrom {1, 3, 5} 6` fails at `x = 6`. -/
theorem not_conjectureThreeB_1_1 : ¬ ConjectureThreeB 1 1 := by
  rw [conjectureThreeB_iff]
  rintro ⟨_, hdirect, _, _, _⟩
  rw [show ({1, (2 * 1 + 1) * 1, (2 * 1 + 3) * 1} : Finset ℕ) = {1, 3, 5} by decide] at hdirect
  exact not_hasPassDirectMexFrom_triple (x₀ := 1 * (2 * 1 + 3) + 1) (x := 6) (by omega)
    (by decide : (revBothList {1, 3, 5} 7).2 = [1, 2, 1, 2, 1, 2, 0])
    rfl rfl rfl rfl (by decide) hdirect

/-- Universal refutation of Conjecture 3(b) for positive integers `1 ≤ a`, `1 ≤ n`. -/
theorem not_forall_conjectureThreeB :
    ¬ ∀ a n : ℕ, 1 ≤ a → 1 ≤ n → ConjectureThreeB a n :=
  fun hall ↦ not_conjectureThreeB_1_1 (hall 1 1 (by omega) (by omega))

/-- Counterexample refuting `ConjectureThreeIII 1 2` (`S = {1, 5, 9}`, `x₀ = 10`), where
`HasPassDirectMexFrom {1, 5, 9} 10` fails at `x = 10`. -/
theorem not_conjectureThreeIII_1_2 : ¬ ConjectureThreeIII 1 2 := by
  rw [conjectureThreeIII_iff]
  rintro ⟨_, hdirect, _, _, _⟩
  rw [show ({1, (2 * 2 + 1) * 1, (2 * 2 + 5) * 1} : Finset ℕ) = {1, 5, 9} by decide] at hdirect
  exact not_hasPassDirectMexFrom_triple (x₀ := 1 * (2 * 2 + 5) + 1) (x := 10) (by omega)
    (by decide : (revBothList {1, 5, 9} 11).2 = [1, 2, 1, 0, 1, 2, 1, 0, 1, 2, 0])
    rfl rfl rfl rfl (by decide) hdirect

/-- Universal refutation of Conjecture 3(iii) for positive integers `1 ≤ a`, `1 ≤ n`. -/
theorem not_forall_conjectureThreeIII :
    ¬ ∀ a n : ℕ, 1 ≤ a → 1 ≤ n → ConjectureThreeIII a n :=
  fun hall ↦ not_conjectureThreeIII_1_2 (hall 1 2 (by omega) (by omega))

end Papers.arxiv_2605_14321
