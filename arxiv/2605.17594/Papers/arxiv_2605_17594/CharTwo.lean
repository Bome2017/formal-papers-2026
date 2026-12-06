module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William M. Kantor, "MUBs from bent
   functions", arXiv:2605.17594, https://arxiv.org/abs/2605.17594. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.MutuallyUnbiasedBases
public import Mathlib.Algebra.Field.ZMod

/-!
# Characteristic-Two MUBs from $\mathbb{Z}_4$-Valued Bent Functions

Formalization of the first half of Section 3 (*Characteristic $2$*,
Theorem 3.1) of William M. Kantor's preprint *"MUBs from bent functions"*
(`arXiv:2605.17594v1`), proved under standard Lean axioms.

For $V = \mathbb{Z}_2^n$ and $N = 2^n$ ($n \ge 1$), a function $B : V \to \mathbb{Z}_4$ is *bent*
if for every $0 \ne u \in V$, the difference map $v \mapsto B(v + u) - B(v)$ takes values $0$ and
$2$ equally often, and takes values $1$ and $3$ equally often. A *mubent set* is a set $\beth$ of
$|V|$ functions $V \to \mathbb{Z}_4$ whose pairwise differences are bent. Any mubent set produces
a complete set of $2^n + 1$ mutually unbiased bases in $\mathbb{C}^{2^n}$ via the vectors
$e_{a,B} = \sum_{v \in V} (-1)^{a \cdot v} i^{B(v)} e_v$.

## Main declarations

- `Papers.arxiv_2605_17594.bentDiffCount`, `Papers.arxiv_2605_17594.IsCharTwoBent`,
  `Papers.arxiv_2605_17594.IsCharTwoMubentSet`: $\mathbb{Z}_4$-valued bent and mubent predicates
  on $\mathbb{Z}_2^n \to \mathbb{Z}_4$, together with fiberwise difference-sum decomposition,
  negation invariance, character-sum vanishing `IsCharTwoBent.sum_I_pow_diff_eq_zero`, and
  negative witnesses `not_isCharTwoBent_zero` and `not_isCharTwoMubentSet_singleton`.
- `Papers.arxiv_2605_17594.charTwoMUBInf`, `Papers.arxiv_2605_17594.charTwoBentVec`,
  `Papers.arxiv_2605_17594.charTwoBentBasis`, `Papers.arxiv_2605_17594.charTwoMUBCollection`:
  standard computational basis $\mathfrak{M}_\infty$, bent basis vectors $e_{a,B}$, normalized
  orthonormal bases $\mathfrak{M}_B$, and the MUB collection
  $\{\mathfrak{M}_\infty\} \cup \{\mathfrak{M}_B \mid B \in \beth\}$.
- `Papers.arxiv_2605_17594.areMutuallyUnbiased_charTwoMUBInf_charTwoBentBasis`,
  `Papers.arxiv_2605_17594.areMutuallyUnbiased_charTwoBentBasis_of_isCharTwoBent`,
  `Papers.arxiv_2605_17594.char_2_bent`: pairwise mutual unbiasedness and completeness of
  `charTwoMUBCollection n beth` in `EuclideanSpace ℂ (Fin n → ZMod 2)` when $n \ge 1$.

## Source correspondence

- `MUBs_from_bent_functions,.tex`, Section 3 (`Characteristic 2`):
  - Bent & mubent definitions (lines 589–605): `bentDiffCount`, `IsCharTwoBent`,
    `IsCharTwoMubentSet`, `charTwoMUBInf`, `charTwoBentVec`, `charTwoBentBasis`,
    `charTwoMUBCollection`.
  - Theorem 3.1 (lines 607–656): `char_2_bent`.

## Formalization Notes

- Positive dimension (`hn : 1 ≤ n`, so $N = 2^n \ge 2$) is assumed explicitly in `char_2_bent`
  (implicitly assumed in the preprint so that distinct MUBs do not collapse in $\mathbb{C}^1$).
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2605_17594

section BentAndMubentDefs

/-- Count of vectors $v \in \mathbb{Z}_2^n$ with $B(v + u) - B(v) = k$ in $\mathbb{Z}_4$. -/
@[nolint defsWithUnderscore]
def bentDiffCount (n : ℕ) (B : (Fin n → ZMod 2) → ZMod 4)
    (u : Fin n → ZMod 2) (k : ZMod 4) : ℕ :=
  (Finset.univ.filter fun v : Fin n → ZMod 2 ↦ B (v + u) - B v = k).card

/-- Definitional expansion of `bentDiffCount`. -/
lemma bentDiffCount_def (n : ℕ) (B : (Fin n → ZMod 2) → ZMod 4)
    (u : Fin n → ZMod 2) (k : ZMod 4) :
    bentDiffCount n B u k =
      (Finset.univ.filter fun v : Fin n → ZMod 2 ↦ B (v + u) - B v = k).card := by
  rfl

/-- Grouping a sum over $v \in \mathbb{Z}_2^n$ of $f(B(v + u) - B(v))$ by difference values
$k \in \mathbb{Z}_4$. -/
lemma sum_map_diff_eq_sum_bentDiffCount {α : Type*} [AddCommMonoid α]
    (n : ℕ) (B : (Fin n → ZMod 2) → ZMod 4) (u : Fin n → ZMod 2) (f : ZMod 4 → α) :
    (∑ v : Fin n → ZMod 2, f (B (v + u) - B v)) =
      ∑ k : ZMod 4, bentDiffCount n B u k • f k := by
  classical
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n → ZMod 2)))
    (t := (Finset.univ : Finset (ZMod 4)))
    (g := fun v ↦ B (v + u) - B v)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun v ↦ f (B (v + u) - B v))
  rw [← hpart]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst :
      (∑ x ∈ Finset.univ.filter (fun v : Fin n → ZMod 2 ↦ B (v + u) - B v = k),
        f (B (x + u) - B x)) =
      ∑ _x ∈ Finset.univ.filter (fun v : Fin n → ZMod 2 ↦ B (v + u) - B v = k), f k :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hconst, Finset.sum_const, bentDiffCount_def]

/-- A function $B : \mathbb{Z}_2^n \to \mathbb{Z}_4$ is *bent* if for every $u \ne 0$, the
differences $B(v + u) - B(v)$ take values $0$ and $2$ equally often and values $1$ and $3$
equally often. -/
@[nolint defsWithUnderscore]
def IsCharTwoBent (n : ℕ) (B : (Fin n → ZMod 2) → ZMod 4) : Prop :=
  ∀ u : Fin n → ZMod 2, u ≠ 0 →
    bentDiffCount n B u 0 = bentDiffCount n B u 2 ∧
      bentDiffCount n B u 1 = bentDiffCount n B u 3

/-- Definitional equality for `IsCharTwoBent`. -/
lemma isCharTwoBent_def (n : ℕ) (B : (Fin n → ZMod 2) → ZMod 4) :
    IsCharTwoBent n B =
      (∀ u : Fin n → ZMod 2, u ≠ 0 →
        bentDiffCount n B u 0 = bentDiffCount n B u 2 ∧
          bentDiffCount n B u 1 = bentDiffCount n B u 3) := by
  rfl

/-- Unfolding characterization of `IsCharTwoBent`. -/
@[simp, grind =]
lemma isCharTwoBent_iff (n : ℕ) (B : (Fin n → ZMod 2) → ZMod 4) :
    IsCharTwoBent n B ↔
      ∀ u : Fin n → ZMod 2, u ≠ 0 →
        bentDiffCount n B u 0 = bentDiffCount n B u 2 ∧
          bentDiffCount n B u 1 = bentDiffCount n B u 3 := by
  rfl

/-- Negating a $\mathbb{Z}_4$-valued bent function preserves bentness. -/
lemma IsCharTwoBent.neg {n : ℕ} {B : (Fin n → ZMod 2) → ZMod 4} (hB : IsCharTwoBent n B) :
    IsCharTwoBent n (-B) := by
  intro u hu
  have hneg (k : ZMod 4) : bentDiffCount n (-B) u k = bentDiffCount n B u (-k) := by
    simp only [bentDiffCount_def, Pi.neg_apply]
    congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show -B (v + u) - -B v = -(B (v + u) - B v) by ring, neg_eq_iff_eq_neg]
  obtain ⟨h02, h13⟩ := hB u hu
  have h2 : (-2 : ZMod 4) = 2 := rfl
  have h1 : (-1 : ZMod 4) = 3 := rfl
  have h3 : (-3 : ZMod 4) = 1 := rfl
  rw [hneg 0, neg_zero, hneg 2, h2, hneg 1, h1, hneg 3, h3]
  exact ⟨h02, h13.symm⟩

/-- When $n \ge 1$, the zero function $\mathbb{Z}_2^n \to \mathbb{Z}_4$ is not bent. -/
lemma not_isCharTwoBent_zero {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsCharTwoBent n (0 : (Fin n → ZMod 2) → ZMod 4) := by
  intro h
  let u : Fin n → ZMod 2 := Pi.single ⟨0, hn⟩ 1
  have hu : u ≠ 0 := fun hu0 ↦ by
    have h0 := congr_fun hu0 ⟨0, hn⟩
    simp [u] at h0
  have h02 := (h u hu).1
  have hc0 : bentDiffCount n (0 : (Fin n → ZMod 2) → ZMod 4) u 0 = 2 ^ n := by
    simp [bentDiffCount_def, ZMod.card]
  have hc2 : bentDiffCount n (0 : (Fin n → ZMod 2) → ZMod 4) u 2 = 0 := by
    rw [bentDiffCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _
    simp only [Pi.zero_apply, sub_zero]
    decide
  rw [hc0, hc2] at h02
  exact (pow_ne_zero n (by norm_num : (2 : ℕ) ≠ 0)) h02

/-- When $n \ge 1$, every bent function $\mathbb{Z}_2^n \to \mathbb{Z}_4$ is nonzero. -/
lemma IsCharTwoBent.ne_zero {n : ℕ} (hn : 1 ≤ n) {B : (Fin n → ZMod 2) → ZMod 4}
    (hB : IsCharTwoBent n B) : B ≠ 0 :=
  fun h ↦ not_isCharTwoBent_zero hn (h ▸ hB)

/-- For a bent function $B : \mathbb{Z}_2^n \to \mathbb{Z}_4$ and $u \ne 0$, the character sum
$\sum_{v \in \mathbb{Z}_2^n} i^{B(v + u) - B(v)}$ vanishes. -/
lemma IsCharTwoBent.sum_I_pow_diff_eq_zero {n : ℕ} {B : (Fin n → ZMod 2) → ZMod 4}
    (hB : IsCharTwoBent n B) {u : Fin n → ZMod 2} (hu : u ≠ 0) :
    (∑ v : Fin n → ZMod 2, Complex.I ^ (B (v + u) - B v).val) = 0 := by
  rw [sum_map_diff_eq_sum_bentDiffCount n B u (fun k : ZMod 4 ↦ Complex.I ^ k.val)]
  have hfour : (∑ k : ZMod 4, bentDiffCount n B u k • Complex.I ^ k.val) =
      bentDiffCount n B u 0 • Complex.I ^ (0 : ZMod 4).val +
        bentDiffCount n B u 1 • Complex.I ^ (1 : ZMod 4).val +
        bentDiffCount n B u 2 • Complex.I ^ (2 : ZMod 4).val +
        bentDiffCount n B u 3 • Complex.I ^ (3 : ZMod 4).val :=
    Fin.sum_univ_four fun k : Fin 4 ↦ bentDiffCount n B u k • Complex.I ^ (k : ZMod 4).val
  have hv0 : (0 : ZMod 4).val = 0 := rfl
  have hv1 : (1 : ZMod 4).val = 1 := rfl
  have hv2 : (2 : ZMod 4).val = 2 := rfl
  have hv3 : (3 : ZMod 4).val = 3 := rfl
  rw [hfour, hv0, hv1, hv2, hv3]
  simp only [nsmul_eq_mul, pow_zero, pow_one, Complex.I_sq, Complex.I_pow_three]
  rw [(hB u hu).1, (hB u hu).2]
  ring

/-- A set $\beth$ of functions $\mathbb{Z}_2^n \to \mathbb{Z}_4$ is a *mubent set* if
$|\beth| = |\mathbb{Z}_2^n|$ and $B_1 - B_2$ is bent for all distinct $B_1, B_2 \in \beth$. -/
@[nolint defsWithUnderscore]
def IsCharTwoMubentSet (n : ℕ) (beth : Set ((Fin n → ZMod 2) → ZMod 4)) : Prop :=
  beth.ncard = Fintype.card (Fin n → ZMod 2) ∧
    beth.Pairwise (fun B₁ B₂ ↦ IsCharTwoBent n (B₁ - B₂))

/-- Definitional equality for `IsCharTwoMubentSet`. -/
lemma isCharTwoMubentSet_def (n : ℕ) (beth : Set ((Fin n → ZMod 2) → ZMod 4)) :
    IsCharTwoMubentSet n beth =
      (beth.ncard = Fintype.card (Fin n → ZMod 2) ∧
        beth.Pairwise (fun B₁ B₂ ↦ IsCharTwoBent n (B₁ - B₂))) := by
  rfl

/-- Unfolding characterization of `IsCharTwoMubentSet`. -/
@[simp, grind =]
lemma isCharTwoMubentSet_iff (n : ℕ) (beth : Set ((Fin n → ZMod 2) → ZMod 4)) :
    IsCharTwoMubentSet n beth ↔
      beth.ncard = Fintype.card (Fin n → ZMod 2) ∧
        beth.Pairwise (fun B₁ B₂ ↦ IsCharTwoBent n (B₁ - B₂)) := by
  rfl

/-- Every mubent set $\beth$ is finite. -/
lemma IsCharTwoMubentSet.finite {n : ℕ} {beth : Set ((Fin n → ZMod 2) → ZMod 4)}
    (hbeth : IsCharTwoMubentSet n beth) : beth.Finite :=
  Set.finite_of_ncard_ne_zero (by rw [hbeth.1, Fintype.card_fun, ZMod.card]; positivity)

/-- Every mubent set $\beth$ is nonempty. -/
lemma IsCharTwoMubentSet.nonempty {n : ℕ} {beth : Set ((Fin n → ZMod 2) → ZMod 4)}
    (hbeth : IsCharTwoMubentSet n beth) : beth.Nonempty :=
  Set.nonempty_of_ncard_ne_zero (by rw [hbeth.1, Fintype.card_fun, ZMod.card]; positivity)

/-- When $n \ge 1$, no singleton $\{B\}$ is a mubent set of functions $\mathbb{Z}_2^n \to
\mathbb{Z}_4$. -/
lemma not_isCharTwoMubentSet_singleton {n : ℕ} (hn : 1 ≤ n)
    (B : (Fin n → ZMod 2) → ZMod 4) : ¬ IsCharTwoMubentSet n {B} := by
  intro h
  have hcard := h.1
  rw [Set.ncard_singleton, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  have hpow : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

end BentAndMubentDefs

section CharTwoMUBTheorem

private lemma neg_one_pow_mod_two (m : ℕ) : (-1 : ℂ) ^ (m % 2) = (-1 : ℂ) ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul]
  norm_num

private lemma neg_one_pow_zmod2_val_add (x y : ZMod 2) :
    (-1 : ℂ) ^ (x + y).val = (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val := by
  rw [ZMod.val_add, neg_one_pow_mod_two, pow_add]

private lemma neg_one_pow_zmod2_val_sub (x y : ZMod 2) :
    (-1 : ℂ) ^ (x - y).val = (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val := by
  have hneg : -y = y := by fin_cases y <;> rfl
  rw [sub_eq_add_neg, hneg, neg_one_pow_zmod2_val_add]

private lemma star_neg_one_pow_zmod2_val (x : ZMod 2) :
    starRingEnd ℂ ((-1 : ℂ) ^ x.val) = (-1 : ℂ) ^ x.val := by
  fin_cases x <;> simp

private lemma I_pow_mod_four (m : ℕ) : Complex.I ^ (m % 4) = Complex.I ^ m := by
  conv_rhs =>
    rw [← Nat.div_add_mod m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private lemma I_pow_zmod4_val_add (x y : ZMod 4) :
    Complex.I ^ (x + y).val = Complex.I ^ x.val * Complex.I ^ y.val := by
  rw [ZMod.val_add, I_pow_mod_four, pow_add]

private lemma star_I_pow_zmod4_val (x : ZMod 4) :
    starRingEnd ℂ (Complex.I ^ x.val) = Complex.I ^ (-x).val := by
  apply mul_right_cancel₀ (pow_ne_zero x.val Complex.I_ne_zero)
  rw [← I_pow_zmod4_val_add, neg_add_cancel, ZMod.val_zero, pow_zero, map_pow, Complex.conj_I,
    ← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]

private lemma star_I_pow_zmod4_val_mul (x y : ZMod 4) :
    starRingEnd ℂ (Complex.I ^ x.val) * Complex.I ^ y.val = Complex.I ^ (y - x).val := by
  rw [star_I_pow_zmod4_val, ← I_pow_zmod4_val_add, neg_add_eq_sub]

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

private lemma sum_neg_one_pow_dotProduct {n : ℕ} (d : Fin n → ZMod 2) :
    (∑ v : Fin n → ZMod 2, (-1 : ℂ) ^ (dotProduct d v).val) =
      if d = 0 then (2 ^ n : ℂ) else 0 := by
  split_ifs with hd
  · subst hd
    simp only [zero_dotProduct, ZMod.val_zero, pow_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat]
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, d i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hd (funext hall)
    have hdi₀ : d i₀ = 1 := zmod2_eq_one_of_ne_zero hi₀
    let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) := Equiv.addRight (Pi.single i₀ (1 : ZMod 2))
    have hshift :
        (∑ v : Fin n → ZMod 2, (-1 : ℂ) ^ (dotProduct d v).val) =
          - ∑ v : Fin n → ZMod 2, (-1 : ℂ) ^ (dotProduct d v).val := by
      conv_lhs => rw [← Equiv.sum_comp e]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hdot : dotProduct d (e v) = dotProduct d v + 1 := by
        simp only [e, Equiv.coe_addRight, dotProduct_add, dotProduct_single, hdi₀, mul_one]
      have h1 : (1 : ZMod 2).val = 1 := rfl
      rw [hdot, neg_one_pow_zmod2_val_add, h1]
      ring
    have h2 : (2 : ℂ) * ∑ v : Fin n → ZMod 2, (-1 : ℂ) ^ (dotProduct d v).val = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The standard computational orthonormal basis $\mathfrak{M}_\infty = \{ e_a \mid a \in V \}$
in `EuclideanSpace ℂ (Fin n → ZMod 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def charTwoMUBInf (n : ℕ) : Set (EuclideanSpace ℂ (Fin n → ZMod 2)) :=
  Set.range (fun a : Fin n → ZMod 2 ↦ EuclideanSpace.single a (1 : ℂ))

/-- Definitional expansion of `charTwoMUBInf`. -/
lemma charTwoMUBInf_def (n : ℕ) :
    charTwoMUBInf n = Set.range (fun a : Fin n → ZMod 2 ↦ EuclideanSpace.single a (1 : ℂ)) := by
  rfl

/-- The unnormalized bent basis vector
$e_{a,B} = \sum_{v \in \mathbb{Z}_2^n} (-1)^{a \cdot v} i^{B(v)} e_v$ in
`EuclideanSpace ℂ (Fin n → ZMod 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def charTwoBentVec (n : ℕ) (a : Fin n → ZMod 2)
    (B : (Fin n → ZMod 2) → ZMod 4) : EuclideanSpace ℂ (Fin n → ZMod 2) :=
  ∑ v : Fin n → ZMod 2,
    ((-1 : ℂ) ^ (dotProduct a v).val * Complex.I ^ (B v).val) •
      EuclideanSpace.single v (1 : ℂ)

/-- Definitional expansion of `charTwoBentVec`. -/
lemma charTwoBentVec_def (n : ℕ) (a : Fin n → ZMod 2) (B : (Fin n → ZMod 2) → ZMod 4) :
    charTwoBentVec n a B =
      ∑ v : Fin n → ZMod 2,
        ((-1 : ℂ) ^ (dotProduct a v).val * Complex.I ^ (B v).val) •
          EuclideanSpace.single v (1 : ℂ) := by
  rfl

/-- Coordinate evaluation of `charTwoBentVec n a B` at $v \in \mathbb{Z}_2^n$. -/
@[simp, grind =]
lemma charTwoBentVec_apply (n : ℕ) (a : Fin n → ZMod 2) (B : (Fin n → ZMod 2) → ZMod 4)
    (v : Fin n → ZMod 2) :
    (charTwoBentVec n a B).ofLp v =
      (-1 : ℂ) ^ (dotProduct a v).val * Complex.I ^ (B v).val := by
  classical
  have h := EuclideanSpace.inner_single_left v (1 : ℂ) (charTwoBentVec n a B)
  rw [map_one, one_mul] at h
  rw [← h, charTwoBentVec_def, inner_sum]
  simp_rw [inner_smul_right, EuclideanSpace.inner_single_left, map_one, one_mul,
    PiLp.single_apply]
  simp

/-- The orthonormal basis $\mathfrak{M}_B = \{ \frac{1}{\sqrt{2^n}} e_{a,B} \mid a \in V \}$
associated with a function $B : \mathbb{Z}_2^n \to \mathbb{Z}_4$. -/
@[nolint defsWithUnderscore]
noncomputable def charTwoBentBasis (n : ℕ) (B : (Fin n → ZMod 2) → ZMod 4) :
    Set (EuclideanSpace ℂ (Fin n → ZMod 2)) :=
  Set.range (fun a : Fin n → ZMod 2 ↦
    (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) • charTwoBentVec n a B)

/-- Definitional expansion of `charTwoBentBasis`. -/
lemma charTwoBentBasis_def (n : ℕ) (B : (Fin n → ZMod 2) → ZMod 4) :
    charTwoBentBasis n B =
      Set.range (fun a : Fin n → ZMod 2 ↦
        (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) • charTwoBentVec n a B) := by
  rfl

/-- The complete MUB collection
$\{ \mathfrak{M}_\infty \} \cup \{ \mathfrak{M}_B \mid B \in \beth \}$
attached to a set $\beth$ of functions $\mathbb{Z}_2^n \to \mathbb{Z}_4$. -/
@[nolint defsWithUnderscore]
noncomputable def charTwoMUBCollection (n : ℕ) (beth : Set ((Fin n → ZMod 2) → ZMod 4)) :
    Set (Set (EuclideanSpace ℂ (Fin n → ZMod 2))) :=
  insert (charTwoMUBInf n) (charTwoBentBasis n '' beth)

/-- Definitional expansion of `charTwoMUBCollection`. -/
lemma charTwoMUBCollection_def (n : ℕ) (beth : Set ((Fin n → ZMod 2) → ZMod 4)) :
    charTwoMUBCollection n beth = insert (charTwoMUBInf n) (charTwoBentBasis n '' beth) := by
  rfl

/-- `charTwoMUBInf n` is an orthonormal basis set of `EuclideanSpace ℂ (Fin n → ZMod 2)`. -/
theorem isOrthonormalBasisSet_charTwoMUBInf (n : ℕ) :
    QuantumInformation.IsOrthonormalBasisSet (EuclideanSpace ℂ (Fin n → ZMod 2))
      (charTwoMUBInf n) :=
  QuantumInformation.isOrthonormalBasisSet_euclideanSpace_single (Fin n → ZMod 2)

/-- Exact inner product between two unnormalized vectors `charTwoBentVec n a B` and
`charTwoBentVec n a' B'` for general $B, B' : \mathbb{Z}_2^n \to \mathbb{Z}_4$. -/
lemma inner_charTwoBentVec (n : ℕ) (a a' : Fin n → ZMod 2)
    (B B' : (Fin n → ZMod 2) → ZMod 4) :
    ⟪charTwoBentVec n a B, charTwoBentVec n a' B'⟫_ℂ =
      ∑ v : Fin n → ZMod 2,
        (-1 : ℂ) ^ (dotProduct (a' - a) v).val * Complex.I ^ (B' v - B v).val := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [RCLike.inner_apply, charTwoBentVec_apply, charTwoBentVec_apply, map_mul,
    star_neg_one_pow_zmod2_val]
  have hd : dotProduct (a' - a) v = dotProduct a' v - dotProduct a v := sub_dotProduct a' a v
  rw [hd, neg_one_pow_zmod2_val_sub, ← star_I_pow_zmod4_val_mul]
  ring

/-- Inner product of two unnormalized vectors from the same `charTwoBentBasis n B`: orthogonal when
$a \ne a'$ and norm-squared $2^n$ when $a = a'$. -/
lemma inner_charTwoBentVec_same (n : ℕ) (a a' : Fin n → ZMod 2)
    (B : (Fin n → ZMod 2) → ZMod 4) :
    ⟪charTwoBentVec n a B, charTwoBentVec n a' B⟫_ℂ =
      if a = a' then (2 ^ n : ℂ) else 0 := by
  rw [inner_charTwoBentVec]
  simp only [sub_self, ZMod.val_zero, pow_zero, mul_one, sum_neg_one_pow_dotProduct]
  by_cases h : a = a'
  · subst h; simp
  · have hsub : a' - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hsub]

/-- For any function $B : \mathbb{Z}_2^n \to \mathbb{Z}_4$, `charTwoBentBasis n B` is an
orthonormal basis set of `EuclideanSpace ℂ (Fin n → ZMod 2)`. -/
theorem isOrthonormalBasisSet_charTwoBentBasis (n : ℕ) (B : (Fin n → ZMod 2) → ZMod 4) :
    QuantumInformation.IsOrthonormalBasisSet (EuclideanSpace ℂ (Fin n → ZMod 2))
      (charTwoBentBasis n B) := by
  let c : ℂ := (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ)
  let f : (Fin n → ZMod 2) → EuclideanSpace ℂ (Fin n → ZMod 2) :=
    fun a ↦ c • charTwoBentVec n a B
  have hc_mul : starRingEnd ℂ c * c = ((2 ^ n : ℂ))⁻¹ := by
    simp only [c, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg (2 ^ n : ℕ))]
    push_cast
    rfl
  have horth : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro a a'
    simp only [f, inner_smul_left, inner_smul_right, inner_charTwoBentVec_same]
    split_ifs with h
    · have h2n : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
      calc c * (starRingEnd ℂ c * (2 ^ n : ℂ))
          = (starRingEnd ℂ c * c) * (2 ^ n : ℂ) := by ring
        _ = (2 ^ n : ℂ)⁻¹ * (2 ^ n : ℂ) := by rw [hc_mul]
        _ = 1 := inv_mul_cancel₀ h2n
    · simp
  have hcard : Fintype.card (Fin n → ZMod 2) =
      Module.finrank ℂ (EuclideanSpace ℂ (Fin n → ZMod 2)) := by
    rw [finrank_euclideanSpace]
  exact QuantumInformation.isOrthonormalBasisSet_of_orthonormal_of_card_eq_finrank horth hcard

/-- The standard basis `charTwoMUBInf n` and any bent basis `charTwoBentBasis n B` are mutually
unbiased in `EuclideanSpace ℂ (Fin n → ZMod 2)`. -/
theorem areMutuallyUnbiased_charTwoMUBInf_charTwoBentBasis (n : ℕ)
    (B : (Fin n → ZMod 2) → ZMod 4) :
    QuantumInformation.AreMutuallyUnbiased (EuclideanSpace ℂ (Fin n → ZMod 2))
      (charTwoMUBInf n) (charTwoBentBasis n B) := by
  have hpos : 0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin n → ZMod 2)) := by
    rw [finrank_euclideanSpace, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact pow_pos (by norm_num) n
  rw [QuantumInformation.areMutuallyUnbiased_iff]
  refine ⟨hpos, isOrthonormalBasisSet_charTwoMUBInf n,
    isOrthonormalBasisSet_charTwoBentBasis n B, ?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.smul_apply, smul_eq_mul,
    charTwoBentVec_apply, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), norm_pow, norm_pow, norm_neg,
    norm_one, one_pow, Complex.norm_I, one_pow, mul_one, mul_one, finrank_euclideanSpace,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Squared overlap norm of `⟪charTwoBentVec n a B, charTwoBentVec n a' B'⟫_ℂ` when $B' - B$ is
bent: equals $2^n$. -/
lemma norm_sq_inner_charTwoBentVec_of_isCharTwoBent {n : ℕ}
    {B B' : (Fin n → ZMod 2) → ZMod 4} (hΔ : IsCharTwoBent n (B' - B))
    (a a' : Fin n → ZMod 2) :
    ‖⟪charTwoBentVec n a B, charTwoBentVec n a' B'⟫_ℂ‖ ^ 2 = (2 ^ n : ℝ) := by
  let d : Fin n → ZMod 2 := a' - a
  let Δ : (Fin n → ZMod 2) → ZMod 4 := B' - B
  let α : ℂ := ⟪charTwoBentVec n a B, charTwoBentVec n a' B'⟫_ℂ
  have hα : α = ∑ v : Fin n → ZMod 2, (-1 : ℂ) ^ (dotProduct d v).val * Complex.I ^ (Δ v).val :=
    inner_charTwoBentVec n a a' B B'
  have hα_conj : starRingEnd ℂ α =
      ∑ v : Fin n → ZMod 2,
        (-1 : ℂ) ^ (dotProduct d v).val * starRingEnd ℂ (Complex.I ^ (Δ v).val) := by
    rw [hα, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_mul, star_neg_one_pow_zmod2_val]
  have hmul : α * starRingEnd ℂ α = (2 ^ n : ℂ) := by
    rw [hα_conj]
    conv_lhs => arg 1; rw [hα]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hreidx :
        (∑ v : Fin n → ZMod 2, ∑ v' : Fin n → ZMod 2,
          ((-1 : ℂ) ^ (dotProduct d v').val * Complex.I ^ (Δ v').val) *
            ((-1 : ℂ) ^ (dotProduct d v).val * starRingEnd ℂ (Complex.I ^ (Δ v).val))) =
        ∑ v : Fin n → ZMod 2, ∑ u : Fin n → ZMod 2,
          (-1 : ℂ) ^ (dotProduct d u).val * Complex.I ^ (Δ (v + u) - Δ v).val := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Equiv.sum_comp (Equiv.addLeft v)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hd : dotProduct d (v + u) = dotProduct d v + dotProduct d u := dotProduct_add d v u
      rw [Equiv.coe_addLeft, hd, neg_one_pow_zmod2_val_add, ← star_I_pow_zmod4_val_mul]
      have hsq1 : ((-1 : ℂ) ^ (dotProduct d v).val) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      calc ((-1 : ℂ) ^ (dotProduct d v).val * (-1 : ℂ) ^ (dotProduct d u).val *
              Complex.I ^ (Δ (v + u)).val) *
            ((-1 : ℂ) ^ (dotProduct d v).val * starRingEnd ℂ (Complex.I ^ (Δ v).val))
          = ((-1 : ℂ) ^ (dotProduct d v).val) ^ 2 * (-1 : ℂ) ^ (dotProduct d u).val *
              (starRingEnd ℂ (Complex.I ^ (Δ v).val) * Complex.I ^ (Δ (v + u)).val) := by ring
        _ = (-1 : ℂ) ^ (dotProduct d u).val *
              (starRingEnd ℂ (Complex.I ^ (Δ v).val) * Complex.I ^ (Δ (v + u)).val) := by
            rw [hsq1, one_mul]
    rw [hreidx, Finset.sum_comm]
    have hfactor :
        (∑ u : Fin n → ZMod 2, ∑ v : Fin n → ZMod 2,
          (-1 : ℂ) ^ (dotProduct d u).val * Complex.I ^ (Δ (v + u) - Δ v).val) =
        ∑ u : Fin n → ZMod 2,
          (-1 : ℂ) ^ (dotProduct d u).val *
            (∑ v : Fin n → ZMod 2, Complex.I ^ (Δ (v + u) - Δ v).val) :=
      Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hfactor, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → ZMod 2))]
    have h0 :
        (-1 : ℂ) ^ (dotProduct d 0).val *
          (∑ v : Fin n → ZMod 2, Complex.I ^ (Δ (v + 0) - Δ v).val) = (2 ^ n : ℂ) := by
      simp [ZMod.card]
    have hne0 :
        (∑ u ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
          (-1 : ℂ) ^ (dotProduct d u).val *
            (∑ v : Fin n → ZMod 2, Complex.I ^ (Δ (v + u) - Δ v).val)) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        rw [hΔ.sum_I_pow_diff_eq_zero (Finset.ne_of_mem_erase hu), mul_zero]
    rw [h0, hne0, add_zero]
  have hnormSq : (Complex.normSq α : ℂ) = (2 ^ n : ℂ) := by
    rw [← Complex.mul_conj, hmul]
  have hnormSq_real : Complex.normSq α = (2 ^ n : ℝ) := by
    exact_mod_cast hnormSq
  rwa [Complex.normSq_eq_norm_sq] at hnormSq_real

/-- If $B - B'$ is bent, then `charTwoBentBasis n B` and `charTwoBentBasis n B'` are mutually
unbiased in `EuclideanSpace ℂ (Fin n → ZMod 2)`. -/
theorem areMutuallyUnbiased_charTwoBentBasis_of_isCharTwoBent {n : ℕ}
    {B B' : (Fin n → ZMod 2) → ZMod 4} (hΔ : IsCharTwoBent n (B - B')) :
    QuantumInformation.AreMutuallyUnbiased (EuclideanSpace ℂ (Fin n → ZMod 2))
      (charTwoBentBasis n B) (charTwoBentBasis n B') := by
  have hpos : 0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin n → ZMod 2)) := by
    rw [finrank_euclideanSpace, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact pow_pos (by norm_num) n
  refine (QuantumInformation.areMutuallyUnbiased_iff_norm_sq
    (H := EuclideanSpace ℂ (Fin n → ZMod 2)) (charTwoBentBasis n B)
    (charTwoBentBasis n B')).mpr ⟨hpos, isOrthonormalBasisSet_charTwoBentBasis n B,
    isOrthonormalBasisSet_charTwoBentBasis n B', ?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
  have hΔ' : IsCharTwoBent n (B' - B) := by
    rw [← neg_sub B B']
    exact hΔ.neg
  have hsq : ‖⟪charTwoBentVec n a B, charTwoBentVec n a' B'⟫_ℂ‖ ^ 2 = (2 ^ n : ℝ) :=
    norm_sq_inner_charTwoBentVec_of_isCharTwoBent hΔ' a a'
  let c : ℂ := (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ)
  have hcnorm : ‖c‖ ^ 2 = (2 ^ n : ℝ)⁻¹ := by
    simp only [c, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_pow, Real.sq_sqrt (Nat.cast_nonneg (2 ^ n : ℕ))]
    push_cast; rfl
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, mul_pow, mul_pow,
    hcnorm, hsq, finrank_euclideanSpace, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have h2n : (2 ^ n : ℝ) ≠ 0 := pow_ne_zero n (by norm_num)
  push_cast
  field_simp [h2n]

/-- If $\beth$ is a mubent set of functions $\mathbb{Z}_2^n \to \mathbb{Z}_4$ with $n \ge 1$,
then $\{ \mathfrak{M}_\infty \} \cup \{ \mathfrak{M}_B \mid B \in \beth \}$ is a complete set
of mutually unbiased bases in `EuclideanSpace ℂ (Fin n → ZMod 2)`. -/
theorem char_2_bent {n : ℕ} (hn : 1 ≤ n)
    {beth : Set ((Fin n → ZMod 2) → ZMod 4)} (hbeth : IsCharTwoMubentSet n beth) :
    QuantumInformation.IsCompleteMUBSet (EuclideanSpace ℂ (Fin n → ZMod 2))
      (charTwoMUBCollection n beth) := by
  have hdim_two : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n → ZMod 2)) := by
    rw [finrank_euclideanSpace, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hpow : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    simpa using hpow
  have hpos : 0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin n → ZMod 2)) := by omega
  have hpair : (charTwoMUBCollection n beth).Pairwise
      (QuantumInformation.AreMutuallyUnbiased (EuclideanSpace ℂ (Fin n → ZMod 2))) := by
    rintro M₁ (rfl | ⟨B₁, hB₁, rfl⟩) M₂ (rfl | ⟨B₂, hB₂, rfl⟩) hne
    · exact (hne rfl).elim
    · exact areMutuallyUnbiased_charTwoMUBInf_charTwoBentBasis n B₂
    · exact (areMutuallyUnbiased_charTwoMUBInf_charTwoBentBasis n B₁).symm
    · have hBne : B₁ ≠ B₂ := fun h ↦ hne (congrArg (charTwoBentBasis n) h)
      exact areMutuallyUnbiased_charTwoBentBasis_of_isCharTwoBent (hbeth.2 hB₁ hB₂ hBne)
  have hnotMem : charTwoMUBInf n ∉ charTwoBentBasis n '' beth := by
    rintro ⟨B, _, hEq⟩
    exact (areMutuallyUnbiased_charTwoMUBInf_charTwoBentBasis n B).ne_of_two_le_finrank
      hdim_two hEq.symm
  have hinjOn : Set.InjOn (charTwoBentBasis n) beth := by
    intro B₁ hB₁ B₂ hB₂ hEq
    by_contra hne
    exact (areMutuallyUnbiased_charTwoBentBasis_of_isCharTwoBent
      (hbeth.2 hB₁ hB₂ hne)).ne_of_two_le_finrank hdim_two hEq
  rw [QuantumInformation.isCompleteMUBSet_iff]
  refine ⟨hpos, ?_, hpair, ?_⟩
  · rintro M (rfl | ⟨B, _, rfl⟩)
    · exact isOrthonormalBasisSet_charTwoMUBInf n
    · exact isOrthonormalBasisSet_charTwoBentBasis n B
  · rw [charTwoMUBCollection_def, Set.ncard_insert_of_notMem hnotMem
        (hbeth.finite.image (charTwoBentBasis n)),
      hinjOn.ncard_image, hbeth.1, finrank_euclideanSpace]

end CharTwoMUBTheorem

end Papers.arxiv_2605_17594
