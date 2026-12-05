module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah MacAulay, "Group Theory of the
   Kolakoski Sequence", arXiv:2605.14234, https://arxiv.org/abs/2605.14234. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Perm.CycleCount.Basic
public import Papers.arxiv_2605_14234.SubgroupAndOrder

import PaperLib.GroupTheory.Perm.CycleCount.FixedPoint

/-!
# Orbits of the Automaton `A_n^{p,q}`, Cycle Decomposition, and Maximal Orbits

This module formalizes Section 4 ("Orbits of `A_n^{p,q}`", `kolakoski.tex` lines 699–796) of
Noah MacAulay's preprint *"Group Theory of the Kolakoski Sequence"* (`arXiv:2605.14234`):

1. **Bottom-level permutation `permOfAutOp` and Shen's Conjecture**:
   - `permOfAutOp : AutOp n → Equiv.Perm (List.Vector (Fin 2) n)` embedding right-acting tree
     automorphisms faithfully into permutations of depth-`n` binary words, with compatibility
     `permOfAutOp_automatonTreeAut : permOfAutOp (automatonTreeAut ...) = automatonPerm ...`.
   - `ShenOrbitConjecture` (`kolakoski.tex` line 701, citing Shen 2020): the orbit of `(1, ..., 1)`
     under `A_n^{1, 2m}(-, [1])` has length `2 ^ ⌈n / 2⌉` for all `m ≥ 1` and odd `n`, verified
     concretely at `n = 1` (all `m ≥ 1`) and `m = 1, n = 3`.
2. **Power-of-2 orbit lengths (Lemma 5)**:
   - `autOp_pow_two_pow_eq_one`, `autOp_orbit_length_pow_two`, and `all_orbit_lengths_pow_two`:
     every orbit of `A_n^{p,q}(-, s)` has length `2 ^ k` with `k ≤ n`.
3. **Squaring cycle-count identity and subtree splitting (Lemma 6)**:
   - `cycleEncard_sq_eq_two_mul_of_two_le` (`v ≥ 2`), exact `v = 1` identity
     `cycleEncard_sq_some_one` (`C_{σ^2}(1) = C_σ(1) + 2 C_σ(2)`), four-subtree decomposition
     `cycleEncard_permOfAutOp_sq_eq_sum_four` on `J_n^{p,q}`, combined repaired Lemma 6
     `lemma6_repaired` / `lemma6_repaired_iff` (`v ≥ 2`), and concrete `KGroup` counterexamples at
     `v = 1` (`lemma6_counterexample_kgroup_one` and `lemma6_counterexample_kgroup_nonid`).
4. **Maximal orbit upper bound (Corollary 3)**:
   - `jGroup_pow_two_pow_ceil_eq_one`, `autOp_orbit_length_le_pow_ceil`, single-letter factorization
     `automatonTreeAut_singleton_eq` (`[a]_n = y_n^a f_n` for arbitrary `a > 0`), membership
     `automatonTreeAut_mem_JGroup_of_pos`, and `automaton_orbit_length_le_pow_ceil` bounding all
     orbit lengths of `A_n^{p,q}(-, s)` by `2 ^ ⌈n / 2⌉` when `Odd (p + q)`.
5. **Modulo-2 `ψ` criterion and Theorem 3**:
   - `psiModTwo_even_eq_rootFlip_leftSub` and `psiModTwo_odd_add_left_right` (extending Lemma 7).
   - `theorem3_jGroup`, `theorem3_automaton`, and `theorem3_automaton_iff`: for odd `n ≥ 3` and
     `Odd (p + q)`, `A_n^{p,q}(-, s)` has exactly two orbits of length `2 ^ ⌈n / 2⌉` iff `|s|` and
     `Σ(s)` are both odd, and zero otherwise.
   - `shen_partial_exists_max_orbit`: partial resolution of Shen's conjecture proving existence of
     an orbit of length `2 ^ ⌈n / 2⌉` for `A_n^{1, 2m}(-, [1])` for all `m ≥ 1` and odd `n`.

## Main declarations

- `Papers.arxiv_2605_14234.permOfAutOp`, `Papers.arxiv_2605_14234.permOfAutOp_injective`,
  `Papers.arxiv_2605_14234.permOfAutOp_automatonTreeAut`
- `Papers.arxiv_2605_14234.ShenOrbitConjecture`,
  `Papers.arxiv_2605_14234.shenOrbitConjecture_one`,
  `Papers.arxiv_2605_14234.shenOrbitConjecture_three`
- `Papers.arxiv_2605_14234.autOp_pow_two_pow_eq_one`,
  `Papers.arxiv_2605_14234.autOp_orbit_length_pow_two`,
  `Papers.arxiv_2605_14234.all_orbit_lengths_pow_two`
- `Papers.arxiv_2605_14234.cycleEncard_sq_eq_two_mul_of_two_le`,
  `Papers.arxiv_2605_14234.cycleEncard_sq_some_one`,
  `Papers.arxiv_2605_14234.cycleEncard_permOfAutOp_sq_eq_sum_four`,
  `Papers.arxiv_2605_14234.lemma6_repaired`,
  `Papers.arxiv_2605_14234.lemma6_repaired_iff`,
  `Papers.arxiv_2605_14234.lemma6_counterexample_kgroup_one`,
  `Papers.arxiv_2605_14234.lemma6_counterexample_kgroup_nonid`
- `Papers.arxiv_2605_14234.jGroup_pow_two_pow_ceil_eq_one`,
  `Papers.arxiv_2605_14234.autOp_orbit_length_le_pow_ceil`,
  `Papers.arxiv_2605_14234.automatonTreeAut_singleton_eq`,
  `Papers.arxiv_2605_14234.automatonTreeAut_mem_JGroup_of_pos`,
  `Papers.arxiv_2605_14234.automaton_orbit_length_le_pow_ceil`
- `Papers.arxiv_2605_14234.psiModTwo_even_eq_rootFlip_leftSub`,
  `Papers.arxiv_2605_14234.psiModTwo_odd_add_left_right`,
  `Papers.arxiv_2605_14234.psiVal_automatonTreeAut`,
  `Papers.arxiv_2605_14234.psiModTwo_automatonTreeAut`,
  `Papers.arxiv_2605_14234.rootFlip_automatonTreeAut`,
  `Papers.arxiv_2605_14234.theorem3_jGroup`,
  `Papers.arxiv_2605_14234.theorem3_automaton`,
  `Papers.arxiv_2605_14234.theorem3_automaton_iff`,
  `Papers.arxiv_2605_14234.shen_partial_exists_max_orbit`

## Source correspondence

- `kolakoski.tex` (`arXiv:2605.14234`):
  - Section 4: Shen's conjecture, Lemma 5, Lemma 6 (`\label{obvious}`), Corollary 3, Theorem 3,
    and the partial resolution of Shen's conjecture.
  - Formalization note (see `README.md`): Lemma 6 (`kolakoski.tex` line 719) omits the guard
    `v > 1` (`v ≥ 2`), since for `v = 1` fixed points of `s` become fixed points of `s^2`,
    violating `C_{s^2}(1) = 2 C_s(2)` (`lemma6_counterexample_kgroup_one`,
    `lemma6_counterexample_kgroup_nonid`, repaired in `lemma6_repaired`).
-/

@[expose] public section

namespace Papers.arxiv_2605_14234

/-! ### 1. Bottom-Level Permutation `permOfAutOp` and Shen's Conjecture -/

section PermOfAutOpAndShen

/-- Bottom-level permutation on `List.Vector (Fin 2) n` induced by `g : AutOp n`. -/
def permOfAutOp {n : ℕ} (g : AutOp n) : Equiv.Perm (List.Vector (Fin 2) n) :=
  TruncatedTreeAut.bottomHom (MulOpposite.unop g)

/-- Definitional unfolding of `permOfAutOp`. -/
theorem permOfAutOp_def {n : ℕ} (g : AutOp n) :
    permOfAutOp g = TruncatedTreeAut.bottomHom (MulOpposite.unop g) := rfl

/-- Evaluation of `permOfAutOp g` on `x` agrees with the tree action `MulOpposite.unop g • x`. -/
theorem permOfAutOp_apply_eq_smul {n : ℕ} (g : AutOp n) (x : List.Vector (Fin 2) n) :
    permOfAutOp g x = MulOpposite.unop g • x :=
  (TruncatedTreeAut.smul_eq_levelPerm le_rfl (MulOpposite.unop g) x).symm

@[simp, grind =]
theorem permOfAutOp_one (n : ℕ) : permOfAutOp (1 : AutOp n) = 1 :=
  map_one TruncatedTreeAut.bottomHom

/-- Because `AutOp` multiplies in right-action order while `Equiv.Perm` composes on the left,
`permOfAutOp (g * h) = permOfAutOp h * permOfAutOp g`. -/
theorem permOfAutOp_mul {n : ℕ} (g h : AutOp n) :
    permOfAutOp (g * h) = permOfAutOp h * permOfAutOp g :=
  map_mul TruncatedTreeAut.bottomHom (MulOpposite.unop h) (MulOpposite.unop g)

@[simp, grind =]
theorem permOfAutOp_inv {n : ℕ} (g : AutOp n) :
    permOfAutOp g⁻¹ = (permOfAutOp g)⁻¹ :=
  map_inv TruncatedTreeAut.bottomHom (MulOpposite.unop g)

@[simp, grind =]
theorem permOfAutOp_pow {n : ℕ} (g : AutOp n) (k : ℕ) :
    permOfAutOp (g ^ k) = permOfAutOp g ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, permOfAutOp_mul, ih, pow_succ']

/-- Faithfulness of the bottom-level action: `permOfAutOp` is injective at every depth `n`. -/
theorem permOfAutOp_injective (n : ℕ) : Function.Injective (@permOfAutOp n) := by
  intro g h hgh
  exact MulOpposite.unop_injective (TruncatedTreeAut.bottomHom_injective hgh)

/-- The bottom-level permutation of `automatonTreeAut` is `automatonPerm`. -/
@[simp, grind =]
theorem permOfAutOp_automatonTreeAut (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    (s : List ℕ) (hs : ∀ a ∈ s, 0 < a) :
    permOfAutOp (automatonTreeAut p q hp hq n s hs) = automatonPerm p q hp hq n s hs := by
  ext1 x
  rw [permOfAutOp_apply_eq_smul, smul_unop_automatonTreeAut, automatonPerm_apply]

/-- Action of `permOfAutOp (wreathMkOp f A B)` on `x₀ ::ᵥ xs`. -/
theorem permOfAutOp_wreathMkOp_cons {n : ℕ} (f : ZMod 2) (A B : AutOp n) (x₀ : Fin 2)
    (xs : List.Vector (Fin 2) n) :
    permOfAutOp (wreathMkOp f A B) (x₀ ::ᵥ xs) =
      (if f = 0 then x₀ else x₀ + 1) ::ᵥ permOfAutOp (if x₀ = 0 then A else B) xs := by
  rw [permOfAutOp_apply_eq_smul, smul_unop_wreathMkOp, ← permOfAutOp_apply_eq_smul]

/-- Action of `permOfAutOp g` on `x₀ ::ᵥ xs` in terms of `rootFlip`, `leftSub`, and `rightSub`. -/
theorem permOfAutOp_cons {n : ℕ} (g : AutOp (n + 1)) (x₀ : Fin 2) (xs : List.Vector (Fin 2) n) :
    permOfAutOp g (x₀ ::ᵥ xs) =
      (if rootFlip g = 0 then x₀ else x₀ + 1) ::ᵥ
        permOfAutOp (if x₀ = 0 then leftSub g else rightSub g) xs := by
  conv_lhs => rw [← wreathMkOp_eta g]
  exact permOfAutOp_wreathMkOp_cons (rootFlip g) (leftSub g) (rightSub g) x₀ xs

private lemma minimalPeriod_eq_two_pow {α : Type*} (σ : Equiv.Perm α) (x : α) (k : ℕ)
    (hfix : (σ ^ (2 ^ (k + 1))) x = x) (hne : (σ ^ (2 ^ k)) x ≠ x) :
    Function.minimalPeriod σ x = 2 ^ (k + 1) := by
  have hper : Function.IsPeriodicPt σ (2 ^ (k + 1)) x := by
    simpa [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow] using hfix
  have hdvd : Function.minimalPeriod σ x ∣ 2 ^ (k + 1) :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  by_cases hjk : j ≤ k
  · exfalso
    have hdvd' : Function.minimalPeriod σ x ∣ 2 ^ k := hj_eq ▸ pow_dvd_pow 2 hjk
    have hper' : Function.IsPeriodicPt σ (2 ^ k) x :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hdvd'
    exact hne (by simpa [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
      using hper')
  · have hjeq : j = k + 1 := by omega
    rw [hj_eq, hjeq]

/-- Shen's conjecture (`kolakoski.tex` line 701, citing Shen 2020): for all `m ≥ 1` and odd `n`,
the orbit of the all-ones state `(1, ..., 1)` (encoded by `List.Vector.replicate n 0` via
`symVal 1 (2 * m) 0 = 1`) under `A_n^{1, 2m}(-, [1])` has maximal length `2 ^ ⌈n / 2⌉`. -/
def ShenOrbitConjecture : Prop :=
  ∀ (m n : ℕ) (hm : 1 ≤ m), Odd n →
    Function.minimalPeriod
      (automatonPerm 1 (2 * m) Nat.one_pos (Nat.mul_pos (by decide) hm) n [1] (by simp))
      (List.Vector.replicate n 0) =
    2 ^ ((n + 1) / 2)

/-- Definitional unfolding of `ShenOrbitConjecture`. -/
theorem shenOrbitConjecture_def :
    ShenOrbitConjecture =
      (∀ (m n : ℕ) (hm : 1 ≤ m), Odd n →
        Function.minimalPeriod
          (automatonPerm 1 (2 * m) Nat.one_pos (Nat.mul_pos (by decide) hm) n [1] (by simp))
          (List.Vector.replicate n 0) =
        2 ^ ((n + 1) / 2)) := rfl

/-- Equivalence characterization of `ShenOrbitConjecture`. -/
theorem shenOrbitConjecture_iff :
    ShenOrbitConjecture ↔
      ∀ (m n : ℕ) (hm : 1 ≤ m), Odd n →
        Function.minimalPeriod
          (automatonPerm 1 (2 * m) Nat.one_pos (Nat.mul_pos (by decide) hm) n [1] (by simp))
          (List.Vector.replicate n 0) =
        2 ^ ((n + 1) / 2) := Iff.rfl

/-- Shen's conjecture holds at depth `n = 1` for every `m ≥ 1`. -/
theorem shenOrbitConjecture_one {m : ℕ} (hm : 1 ≤ m) :
    Function.minimalPeriod
      (automatonPerm 1 (2 * m) Nat.one_pos (Nat.mul_pos (by decide) hm) 1 [1] (by simp))
      (List.Vector.replicate 1 0) =
    2 ^ ((1 + 1) / 2) := by
  let σ := automatonPerm 1 (2 * m) Nat.one_pos (Nat.mul_pos (by decide) hm) 1 [1] (by simp)
  let x : List.Vector (Fin 2) 1 := List.Vector.replicate 1 0
  have h1 : σ x = 1 ::ᵥ .nil := rfl
  have h2 : (σ ^ 2) x = x := by
    rw [sq, Equiv.Perm.mul_apply, h1]
    rfl
  have hne : (σ ^ 1) x ≠ x := by
    rw [pow_one, h1]
    decide
  exact minimalPeriod_eq_two_pow σ x 0 h2 hne

/-- Shen's conjecture holds at `m = 1, n = 3` (`A_3^{1,2}(-, [1])` on `(1, 1, 1)` has orbit
length `4`). -/
theorem shenOrbitConjecture_three :
    Function.minimalPeriod
      (automatonPerm 1 (2 * 1) Nat.one_pos (by decide) 3 [1] (by simp))
      (List.Vector.replicate 3 0) =
    2 ^ ((3 + 1) / 2) := by
  let σ := automatonPerm 1 (2 * 1) Nat.one_pos (by decide) 3 [1] (by simp)
  let x : List.Vector (Fin 2) 3 := List.Vector.replicate 3 0
  have hfix : (σ ^ 4) x = x := by
    change automatonVec 1 2 3
      (automatonVec 1 2 3 (automatonVec 1 2 3 (automatonVec 1 2 3 x [1]) [1]) [1]) [1] = x
    decide
  have hne : (σ ^ 2) x ≠ x := by
    change automatonVec 1 2 3 (automatonVec 1 2 3 x [1]) [1] ≠ x
    decide
  exact minimalPeriod_eq_two_pow σ x 1 hfix hne

end PermOfAutOpAndShen

/-! ### 2. Lemma 5: Orbit Lengths Are Powers of 2 -/

section Lemma5

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_eq_zero_or_one_orbits (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Raising `(0, A, B)` to the `k`-th power raises both subtrees independently to the `k`-th
power. -/
theorem wreathMkOp_zero_pow {n : ℕ} (A B : AutOp n) (k : ℕ) :
    wreathMkOp 0 A B ^ k = wreathMkOp 0 (A ^ k) (B ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, wreathMkOp_zero_mul, ← pow_succ, ← pow_succ]

@[simp, grind =]
theorem rootFlip_sq {n : ℕ} (g : AutOp (n + 1)) : rootFlip (g ^ 2) = 0 := by
  rw [sq, rootFlip_mul, zmod2_add_self]

/-- Every element of `AutOp n` has order dividing `2 ^ n`. -/
theorem autOp_pow_two_pow_eq_one (n : ℕ) (g : AutOp n) : g ^ (2 ^ n) = 1 := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have hsq : g ^ 2 = wreathMkOp 0 (leftSub (g ^ 2)) (rightSub (g ^ 2)) := by
      conv_lhs => rw [← wreathMkOp_eta (g ^ 2), rootFlip_sq]
    rw [pow_succ', pow_mul, hsq, wreathMkOp_zero_pow, ih, ih, wreathMkOp_one]

/-- Every orbit of `g : AutOp n` on `List.Vector (Fin 2) n` has length `2 ^ k` for some
`k ≤ n`. -/
theorem autOp_orbit_length_pow_two (n : ℕ) (g : AutOp n) (x : List.Vector (Fin 2) n) :
    ∃ k ≤ n, Function.minimalPeriod (permOfAutOp g) x = 2 ^ k := by
  have hper : Function.IsPeriodicPt (permOfAutOp g) (2 ^ n) x := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, ← permOfAutOp_pow,
      autOp_pow_two_pow_eq_one, permOfAutOp_one, Equiv.Perm.one_apply]
  exact (Nat.dvd_prime_pow Nat.prime_two).mp (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper)

/-- Lemma 5 (`kolakoski.tex` line 704): for all positive `p, q` and every positive-entry input
sequence `s`, every orbit of `A_n^{p,q}(-, s)` has length a power of `2` (at most `2 ^ n`). -/
theorem all_orbit_lengths_pow_two {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    (s : List ℕ) (hs : ∀ a ∈ s, 0 < a) (x : List.Vector (Fin 2) n) :
    ∃ k ≤ n, Function.minimalPeriod (automatonPerm p q hp hq n s hs) x = 2 ^ k := by
  rw [← permOfAutOp_automatonTreeAut]
  exact autOp_orbit_length_pow_two n (automatonTreeAut p q hp hq n s hs) x

end Lemma5

/-! ### 3. Lemma 6: Cycle Multiplicity Under Squaring and Four-Subtree Decomposition -/

section Lemma6

private lemma enat_mul_left_cancel {c : ℕ} (hc : 0 < c) {a b : ℕ∞}
    (h : (c : ℕ∞) * a = (c : ℕ∞) * b) : a = b := by
  have hc0 : (c : ℕ∞) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  cases a using ENat.recTopCoe with
  | top =>
    cases b using ENat.recTopCoe with
    | top => rfl
    | coe m =>
      rw [ENat.mul_top hc0, ← Nat.cast_mul] at h
      exact absurd h.symm (ENat.natCast_ne_top _)
  | coe n =>
    cases b using ENat.recTopCoe with
    | top =>
      rw [ENat.mul_top hc0, ← Nat.cast_mul] at h
      exact absurd h (ENat.natCast_ne_top _)
    | coe m =>
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_inj] at h
      exact congrArg Nat.cast (Nat.mul_left_cancel hc h)

private lemma minimalPeriodEqSet_sq_pow_two {α : Type*} (σ : Equiv.Perm α) (w : ℕ) :
    (σ ^ 2).minimalPeriodEqSet (⟨2 ^ (w + 1), pow_pos (by decide) _⟩ : ℕ+) =
      σ.minimalPeriodEqSet (⟨2 ^ (w + 2), pow_pos (by decide) _⟩ : ℕ+) := by
  refine Set.ext fun x ↦ ?_
  change Function.minimalPeriod (⇑(σ ^ 2)) x = 2 ^ (w + 1) ↔
    Function.minimalPeriod σ x = 2 ^ (w + 2)
  constructor
  · intro h2
    have hfix : (σ ^ (2 ^ (w + 2))) x = x := by
      rw [show 2 ^ (w + 2) = 2 * 2 ^ (w + 1) from pow_succ' 2 (w + 1), pow_mul, ← h2]
      exact Equiv.Perm.pow_minimalPeriod (σ ^ 2) x
    have hne : (σ ^ (2 ^ (w + 1))) x ≠ x := by
      rw [show 2 ^ (w + 1) = 2 * 2 ^ w from pow_succ' 2 w, pow_mul]
      refine Equiv.Perm.pow_ne_self_of_lt_minimalPeriod (σ ^ 2) x (pow_pos (by decide) w) ?_
      rw [h2, pow_succ]
      have hp : 0 < 2 ^ w := pow_pos (by decide) w
      omega
    exact minimalPeriod_eq_two_pow σ x (w + 1) hfix hne
  · intro h1
    have hfix2 : ((σ ^ 2) ^ (2 ^ (w + 1))) x = x := by
      rw [← pow_mul, show 2 * 2 ^ (w + 1) = 2 ^ (w + 2) from (pow_succ' 2 (w + 1)).symm, ← h1]
      exact Equiv.Perm.pow_minimalPeriod σ x
    have hne2 : ((σ ^ 2) ^ (2 ^ w)) x ≠ x := by
      rw [← pow_mul, show 2 * 2 ^ w = 2 ^ (w + 1) from (pow_succ' 2 w).symm]
      refine Equiv.Perm.pow_ne_self_of_lt_minimalPeriod σ x (pow_pos (by decide) (w + 1)) ?_
      rw [h1, pow_succ 2 (w + 1)]
      have hp : 0 < 2 ^ (w + 1) := pow_pos (by decide) (w + 1)
      omega
    exact minimalPeriod_eq_two_pow (σ ^ 2) x w hfix2 hne2

/-- First part of Lemma 6 (`\label{obvious}`, repaired for `v ≥ 2`): for any permutation `σ` and
any `v ≥ 2`, the number of `(2 ^ (v - 1))`-cycles of `σ ^ 2` equals twice the number of
`(2 ^ v)`-cycles of `σ`. -/
theorem cycleEncard_sq_eq_two_mul_of_two_le {α : Type*} (σ : Equiv.Perm α) {v : ℕ}
    (hv : 2 ≤ v) :
    (σ ^ 2).cycleEncard (some (⟨2 ^ (v - 1), pow_pos (by decide) _⟩ : ℕ+)) =
      2 * σ.cycleEncard (some (⟨2 ^ v, pow_pos (by decide) _⟩ : ℕ+)) := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' hv
  let ℓ₁ : ℕ+ := ⟨2 ^ (w + 1), pow_pos (by decide) _⟩
  let ℓ₂ : ℕ+ := ⟨2 ^ (w + 2), pow_pos (by decide) _⟩
  have hset : (ℓ₁ : ℕ∞) * (σ ^ 2).cycleEncard (some ℓ₁) =
      (ℓ₂ : ℕ∞) * σ.cycleEncard (some ℓ₂) :=
    (Equiv.Perm.encard_minimalPeriodEqSet (σ ^ 2) ℓ₁).symm.trans
      ((congrArg Set.encard (minimalPeriodEqSet_sq_pow_two σ w)).trans
        (Equiv.Perm.encard_minimalPeriodEqSet σ ℓ₂))
  have hcast : (ℓ₂ : ℕ∞) = (ℓ₁ : ℕ∞) * 2 := by
    change ((2 ^ (w + 2) : ℕ) : ℕ∞) = ((2 ^ (w + 1) : ℕ) : ℕ∞) * 2
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  rw [hcast, mul_assoc] at hset
  exact enat_mul_left_cancel (pow_pos (by decide) (w + 1)) hset

/-- Exact `v = 1` cycle-count relation under squaring: every fixed point of `σ` remains a fixed
point of `σ ^ 2`, while every `2`-cycle of `σ` splits into two fixed points of `σ ^ 2`. -/
theorem cycleEncard_sq_some_one {α : Type*} (σ : Equiv.Perm α) :
    (σ ^ 2).cycleEncard (some 1) = σ.cycleEncard (some 1) + 2 * σ.cycleEncard (some 2) := by
  have hunion : (σ ^ 2).minimalPeriodEqSet 1 =
      σ.minimalPeriodEqSet 1 ∪ σ.minimalPeriodEqSet 2 := by
    ext x
    simp only [Equiv.Perm.mem_minimalPeriodEqSet_iff, Set.mem_union, PNat.val_ofNat]
    rw [Function.minimalPeriod_eq_one_iff_isFixedPt]
    change (σ ^ 2) x = x ↔ Function.minimalPeriod σ x = 1 ∨ Function.minimalPeriod σ x = 2
    rw [Equiv.Perm.coe_pow]
    change Function.IsPeriodicPt σ 2 x ↔ _
    rw [Function.isPeriodicPt_iff_minimalPeriod_dvd]
    exact Nat.dvd_prime Nat.prime_two
  have hdisj : Disjoint (σ.minimalPeriodEqSet 1) (σ.minimalPeriodEqSet 2) := by
    refine Set.disjoint_left.mpr fun x h1 h2 ↦ ?_
    rw [Equiv.Perm.mem_minimalPeriodEqSet_iff, PNat.val_ofNat] at h1
    rw [Equiv.Perm.mem_minimalPeriodEqSet_iff, PNat.val_ofNat] at h2
    omega
  have henc := congrArg Set.encard hunion
  rw [Set.encard_union_eq hdisj, Equiv.Perm.encard_minimalPeriodEqSet,
    Equiv.Perm.encard_minimalPeriodEqSet, Equiv.Perm.encard_minimalPeriodEqSet] at henc
  simpa using henc

/-- Canonical splitting of `List.Vector (Fin 2) (n + 1)` into words starting with `0` and words
starting with `1`. -/
def vectorConsSumEquiv (n : ℕ) :
    List.Vector (Fin 2) n ⊕ List.Vector (Fin 2) n ≃ List.Vector (Fin 2) (n + 1) where
  toFun := Sum.elim (fun xs ↦ 0 ::ᵥ xs) (fun xs ↦ 1 ::ᵥ xs)
  invFun v := if v.head = 0 then Sum.inl v.tail else Sum.inr v.tail
  left_inv s := by cases s <;> rfl
  right_inv v := by
    obtain ⟨x₀, xs, rfl⟩ := List.Vector.exists_eq_cons v
    fin_cases x₀ <;> rfl

/-- When `rootFlip g = 0`, `permOfAutOp g` decomposes along `vectorConsSumEquiv n` as the disjoint
sum of `permOfAutOp (leftSub g)` and `permOfAutOp (rightSub g)`. -/
theorem permCongr_permOfAutOp_of_rootFlip_eq_zero {n : ℕ} {g : AutOp (n + 1)}
    (hg : rootFlip g = 0) :
    (vectorConsSumEquiv n).symm.permCongr (permOfAutOp g) =
      Equiv.Perm.sumCongr (permOfAutOp (leftSub g)) (permOfAutOp (rightSub g)) := by
  ext s
  cases s with
  | inl xs =>
    change (vectorConsSumEquiv n).symm (permOfAutOp g (0 ::ᵥ xs)) =
      Sum.inl (permOfAutOp (leftSub g) xs)
    rw [permOfAutOp_cons, ite_eq_left hg, ite_eq_left rfl]
    rfl
  | inr xs =>
    change (vectorConsSumEquiv n).symm (permOfAutOp g (1 ::ᵥ xs)) =
      Sum.inr (permOfAutOp (rightSub g) xs)
    rw [permOfAutOp_cons, ite_eq_left hg, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    rfl

/-- Cycle-count additivity for `permOfAutOp g` when `rootFlip g = 0`. -/
theorem cycleEncard_permOfAutOp_of_rootFlip_eq_zero {n : ℕ} {g : AutOp (n + 1)}
    (hg : rootFlip g = 0) (L : Option ℕ+) :
    (permOfAutOp g).cycleEncard L =
      (permOfAutOp (leftSub g)).cycleEncard L + (permOfAutOp (rightSub g)).cycleEncard L := by
  rw [← Equiv.Perm.cycleEncard_permCongr (vectorConsSumEquiv n).symm (permOfAutOp g) L,
    permCongr_permOfAutOp_of_rootFlip_eq_zero hg, Equiv.Perm.cycleEncard_sumCongr]

private lemma rootFlip_leftSub_eq_rightSub_of_mem_JGroup {p q n : ℕ} (hpq : Odd (p + q))
    {g : AutOp (n + 2)} (hg : g ∈ JGroup p q hpq (n + 2)) :
    rootFlip (leftSub g) = rootFlip (rightSub g) := by
  rcases n with _ | m
  · rw [mem_JGroup_iff, isInJ_two] at hg
    exact congrArg rootFlip hg
  · exact rootFlip_leftSub_eq_rightSub hg

private lemma rootFlip_children_sq_eq_zero {p q n : ℕ} (hpq : Odd (p + q))
    {g : AutOp (n + 2)} (hg : g ∈ JGroup p q hpq (n + 2)) :
    rootFlip (leftSub (g ^ 2)) = 0 ∧ rootFlip (rightSub (g ^ 2)) = 0 := by
  have hLR : rootFlip (leftSub g) = rootFlip (rightSub g) :=
    rootFlip_leftSub_eq_rightSub_of_mem_JGroup hpq hg
  rw [sq]
  rcases zmod2_eq_zero_or_one_orbits (rootFlip g) with hf | hf
  · rw [leftSub_mul_of_zero hf, rightSub_mul_of_zero hf, rootFlip_mul, rootFlip_mul,
      zmod2_add_self, zmod2_add_self]
    exact ⟨rfl, rfl⟩
  · rw [leftSub_mul_of_one hf, rightSub_mul_of_one hf, rootFlip_mul, rootFlip_mul, ← hLR,
      zmod2_add_self]
    exact ⟨rfl, rfl⟩

/-- Second part of Lemma 6 (`\label{obvious}`, `kolakoski.tex` lines 719–728): for every
`g ∈ J_{n+2}^{p,q}`, `(g^2)_f = (g^2)_{Lf} = (g^2)_{Rf} = 0`, so the cycle count of `g^2` at any
length `L` splits as the sum across `(g^2)_{LL}`, `(g^2)_{LR}`, `(g^2)_{RL}`, `(g^2)_{RR}`. -/
theorem cycleEncard_permOfAutOp_sq_eq_sum_four {p q n : ℕ} (hpq : Odd (p + q))
    {g : AutOp (n + 2)} (hg : g ∈ JGroup p q hpq (n + 2)) (L : Option ℕ+) :
    (permOfAutOp (g ^ 2)).cycleEncard L =
      (permOfAutOp (leftSub (leftSub (g ^ 2)))).cycleEncard L +
        (permOfAutOp (rightSub (leftSub (g ^ 2)))).cycleEncard L +
        (permOfAutOp (leftSub (rightSub (g ^ 2)))).cycleEncard L +
        (permOfAutOp (rightSub (rightSub (g ^ 2)))).cycleEncard L := by
  obtain ⟨hL0, hR0⟩ := rootFlip_children_sq_eq_zero hpq hg
  rw [cycleEncard_permOfAutOp_of_rootFlip_eq_zero (rootFlip_sq g),
    cycleEncard_permOfAutOp_of_rootFlip_eq_zero hL0,
    cycleEncard_permOfAutOp_of_rootFlip_eq_zero hR0]
  ac_rfl

/-- Repaired Lemma 6 (`\label{obvious}`, `kolakoski.tex` line 719): for `g ∈ J_{n+2}^{p,q}` and
`v ≥ 2`, twice the `(2 ^ v)`-cycle count of `g` equals the sum of the `(2 ^ (v - 1))`-cycle counts
of `(g^2)_{LL}`, `(g^2)_{LR}`, `(g^2)_{RL}`, and `(g^2)_{RR}`. -/
theorem lemma6_repaired {p q n : ℕ} (hpq : Odd (p + q)) {g : AutOp (n + 2)}
    (hg : g ∈ JGroup p q hpq (n + 2)) {v : ℕ} (hv : 2 ≤ v) :
    2 * (permOfAutOp g).cycleEncard (some (⟨2 ^ v, pow_pos (by decide) _⟩ : ℕ+)) =
      (permOfAutOp (leftSub (leftSub (g ^ 2)))).cycleEncard
          (some (⟨2 ^ (v - 1), pow_pos (by decide) _⟩ : ℕ+)) +
        (permOfAutOp (rightSub (leftSub (g ^ 2)))).cycleEncard
          (some (⟨2 ^ (v - 1), pow_pos (by decide) _⟩ : ℕ+)) +
        (permOfAutOp (leftSub (rightSub (g ^ 2)))).cycleEncard
          (some (⟨2 ^ (v - 1), pow_pos (by decide) _⟩ : ℕ+)) +
        (permOfAutOp (rightSub (rightSub (g ^ 2)))).cycleEncard
          (some (⟨2 ^ (v - 1), pow_pos (by decide) _⟩ : ℕ+)) := by
  rw [← cycleEncard_sq_eq_two_mul_of_two_le (permOfAutOp g) hv, ← permOfAutOp_pow,
    cycleEncard_permOfAutOp_sq_eq_sum_four hpq hg]

/-- Equivalence phrasing of repaired Lemma 6 for `v ≥ 2`: `g ∈ J_{n+2}^{p,q}` has `m` cycles of
length `2 ^ v` iff `g ^ 2` has `2 * m` cycles of length `2 ^ (v - 1)`, decomposed across the four
grandchildren `(g^2)_{LL}`, `(g^2)_{LR}`, `(g^2)_{RL}`, `(g^2)_{RR}`. -/
theorem lemma6_repaired_iff {p q n : ℕ} (hpq : Odd (p + q)) {g : AutOp (n + 2)}
    (hg : g ∈ JGroup p q hpq (n + 2)) {v : ℕ} (hv : 2 ≤ v) (m : ℕ∞) :
    (permOfAutOp g).cycleEncard (some (⟨2 ^ v, pow_pos (by decide) _⟩ : ℕ+)) = m ↔
      (permOfAutOp (leftSub (leftSub (g ^ 2)))).cycleEncard
          (some (⟨2 ^ (v - 1), pow_pos (by decide) _⟩ : ℕ+)) +
        (permOfAutOp (rightSub (leftSub (g ^ 2)))).cycleEncard
          (some (⟨2 ^ (v - 1), pow_pos (by decide) _⟩ : ℕ+)) +
        (permOfAutOp (leftSub (rightSub (g ^ 2)))).cycleEncard
          (some (⟨2 ^ (v - 1), pow_pos (by decide) _⟩ : ℕ+)) +
        (permOfAutOp (rightSub (rightSub (g ^ 2)))).cycleEncard
          (some (⟨2 ^ (v - 1), pow_pos (by decide) _⟩ : ℕ+)) = 2 * m := by
  rw [← lemma6_repaired hpq hg hv]
  exact ⟨fun h ↦ congrArg (2 * ·) h, fun h ↦ enat_mul_left_cancel (by decide : 0 < 2) h⟩

private lemma cycleEncard_one_autOp_some_one :
    ∀ n : ℕ, (permOfAutOp (1 : AutOp n)).cycleEncard (some 1) = (2 ^ n : ℕ)
  | 0 => by
    let : Unique (List.Vector (Fin 2) 0) :=
      ⟨⟨.nil⟩, fun v ↦ List.Vector.eq_of_length_zero rfl v .nil⟩
    let : Fintype (List.Vector (Fin 2) 0) := Fintype.ofSubsingleton .nil
    rw [permOfAutOp_one, Equiv.Perm.cycleEncard_one_some_one, ENat.card_eq_coe_fintype_card,
      Fintype.card_unique, pow_zero]
  | n + 1 => by
    rw [cycleEncard_permOfAutOp_of_rootFlip_eq_zero (rootFlip_one n), leftSub_one, rightSub_one,
      cycleEncard_one_autOp_some_one n, ← Nat.cast_add, pow_succ]
    congr 1
    ring

private lemma cycleEncard_flipRoot_zero_some_two :
    (permOfAutOp (flipRoot 0)).cycleEncard (some 2) = 1 := by
  have huniv : (permOfAutOp (flipRoot 0)).minimalPeriodEqSet 2 = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    rw [Equiv.Perm.mem_minimalPeriodEqSet_iff, PNat.val_ofNat]
    have hfix : (permOfAutOp (flipRoot 0) ^ 2) x = x := by
      rw [← permOfAutOp_pow, flipRoot_sq, permOfAutOp_one, Equiv.Perm.one_apply]
    have hne : (permOfAutOp (flipRoot 0) ^ 1) x ≠ x := by
      obtain ⟨x₀, xs, rfl⟩ := List.Vector.exists_eq_cons x
      rw [Subsingleton.elim xs .nil, pow_one, flipRoot_def, permOfAutOp_wreathMkOp_cons,
        ite_eq_right (by decide : (1 : ZMod 2) ≠ 0), ite_self, permOfAutOp_one,
        Equiv.Perm.one_apply]
      fin_cases x₀ <;> decide
    simpa using minimalPeriod_eq_two_pow (permOfAutOp (flipRoot 0)) x 0 hfix hne
  have henc := congrArg Set.encard huniv
  rw [Equiv.Perm.encard_minimalPeriodEqSet, Set.encard_univ,
    ← Equiv.Perm.cycleEncard_one_some_one, ← permOfAutOp_one 1,
    cycleEncard_one_autOp_some_one 1] at henc
  exact enat_mul_left_cancel (by decide : 0 < 2) (by simpa using henc)

/-- Counterexample to unguarded `v = 1` in Lemma 6 using `1 ∈ K_3^{1,2}`: `1` has `0` cycles of
length `2`, whereas `1^2 = 1` has `8 ≠ 2 * 0` fixed points. -/
theorem lemma6_counterexample_kgroup_one :
    (1 : AutOp 3) ∈ KGroup 1 2 3 ∧
      (permOfAutOp (1 : AutOp 3)).cycleEncard (some 2) = 0 ∧
      (permOfAutOp ((1 : AutOp 3) ^ 2)).cycleEncard (some 1) = 8 ∧
      (permOfAutOp ((1 : AutOp 3) ^ 2)).cycleEncard (some 1) ≠
        2 * (permOfAutOp (1 : AutOp 3)).cycleEncard (some 2) := by
  have h1 : (permOfAutOp (1 : AutOp 3)).cycleEncard (some 2) = 0 := by
    rw [permOfAutOp_one]
    exact Equiv.Perm.cycleEncard_one_eq_zero (by decide)
  have h2 : (permOfAutOp ((1 : AutOp 3) ^ 2)).cycleEncard (some 1) = 8 := by
    rw [one_pow, cycleEncard_one_autOp_some_one 3]
    rfl
  refine ⟨(KGroup 1 2 3).one_mem, h1, h2, ?_⟩
  rw [h1, h2, mul_zero]
  decide

/-- Non-identity counterexample to unguarded `v = 1` in Lemma 6 inside `K_4^{1,2}`:
`s = ([1]_4 [2]_4)^2` (induced by input `[1, 2, 1, 2]`) satisfies `s ≠ 1`, has `4` cycles of
length `2` (and `8` fixed points), while `s^2 = 1` has `16 ≠ 2 * 4` cycles of length `1`. -/
theorem lemma6_counterexample_kgroup_nonid :
    let s : AutOp 4 := (genP 1 2 4 * genQ 1 2 4) ^ 2
    s ∈ KGroup 1 2 4 ∧ s ≠ 1 ∧
      (permOfAutOp s).cycleEncard (some 2) = 4 ∧
      (permOfAutOp (s ^ 2)).cycleEncard (some 1) = 16 ∧
      (permOfAutOp (s ^ 2)).cycleEncard (some 1) ≠
        2 * (permOfAutOp s).cycleEncard (some 2) := by
  intro s
  have hsK : s ∈ KGroup 1 2 4 :=
    (KGroup 1 2 4).pow_mem ((KGroup 1 2 4).mul_mem (genP_mem_KGroup 1 2 4) (genQ_mem_KGroup 1 2 4))
      2
  let u : AutOp 2 := wreathMkOp 1 (flipRoot 0) (flipRoot 0)
  let v : AutOp 2 := flipRoot 1
  let w : AutOp 2 := wreathMkOp 0 (flipRoot 0) (flipRoot 0)
  have hp2 : genP 1 2 2 = u := by
    rw [genP_succ, genP_one, genQ_one, pow_one]
  have hq2 : genQ 1 2 2 = v := by
    rw [genQ_succ, genP_one, genQ_one, flipRoot_sq, ← flipRoot_def 1]
  have hu_sq : u ^ 2 = 1 := by
    dsimp only [u]
    rw [sq, wreathMkOp_one_mul, ← sq, flipRoot_sq, show (1 + 1 : ZMod 2) = 0 by decide,
      wreathMkOp_one]
  have hv_sq : v ^ 2 = 1 := flipRoot_sq 1
  have huv : u * v = w := by
    dsimp only [u, v, w]
    rw [flipRoot_def 1, wreathMkOp_one_mul, mul_one, show (1 + 1 : ZMod 2) = 0 by decide]
  have hvu : v * u = w := by
    dsimp only [u, v, w]
    rw [flipRoot_def 1, wreathMkOp_one_mul, one_mul, show (1 + 1 : ZMod 2) = 0 by decide]
  have hw_sq : w ^ 2 = 1 := by
    dsimp only [w]
    rw [wreathMkOp_zero_pow, flipRoot_sq, wreathMkOp_one]
  have hp3 : genP 1 2 3 = wreathMkOp 1 u v := by
    rw [genP_succ 1 2 2, hp2, hq2, pow_one, pow_one]
  have hq3 : genQ 1 2 3 = flipRoot 2 := by
    rw [genQ_succ 1 2 2, hp2, hq2, hu_sq, hv_sq, ← flipRoot_def 2]
  have hp3_sq : genP 1 2 3 ^ 2 = wreathMkOp 0 w w := by
    rw [hp3, sq, wreathMkOp_one_mul, huv, hvu, show (1 + 1 : ZMod 2) = 0 by decide]
  have hq3_sq : genQ 1 2 3 ^ 2 = 1 := by
    rw [hq3, flipRoot_sq]
  have hprod4 : genP 1 2 4 * genQ 1 2 4 =
      wreathMkOp 0 (wreathMkOp 1 u v) (wreathMkOp 1 w w) := by
    rw [genP_succ 1 2 3, genQ_succ 1 2 3, pow_one, pow_one, hp3_sq, hq3_sq, hp3, hq3,
      wreathMkOp_one_mul, mul_one, flipRoot_def 2, wreathMkOp_one_mul, one_mul,
      show (1 + 1 : ZMod 2) = 0 by decide, show (1 + 0 : ZMod 2) = 1 by decide]
  have hs_eq : s = wreathMkOp 0 (wreathMkOp 0 w w) 1 := by
    dsimp only [s]
    rw [hprod4, wreathMkOp_zero_pow, ← hp3, hp3_sq]
    have hww_sq : wreathMkOp 1 w w ^ 2 = 1 := by
      rw [sq, wreathMkOp_one_mul, ← sq, hw_sq, show (1 + 1 : ZMod 2) = 0 by decide, wreathMkOp_one]
    rw [hww_sq]
  have hs_ne : s ≠ 1 := by
    intro h1
    have h01 : rootFlip (leftSub (leftSub (leftSub s))) =
        rootFlip (leftSub (leftSub (leftSub (1 : AutOp 4)))) :=
      congrArg (fun x ↦ rootFlip (leftSub (leftSub (leftSub x)))) h1
    rw [hs_eq] at h01
    simp only [leftSub_wreathMkOp, leftSub_one, rootFlip_one, w, rootFlip_flipRoot] at h01
    exact absurd h01 (by decide)
  have hs_sq : s ^ 2 = 1 := by
    rw [hs_eq, wreathMkOp_zero_pow, wreathMkOp_zero_pow, hw_sq, one_pow, wreathMkOp_one,
      wreathMkOp_one]
  have hc_w : (permOfAutOp w).cycleEncard (some 2) = 2 := by
    dsimp only [w]
    rw [cycleEncard_permOfAutOp_of_rootFlip_eq_zero (rootFlip_wreathMkOp 0 _ _),
      leftSub_wreathMkOp, rightSub_wreathMkOp, cycleEncard_flipRoot_zero_some_two]
    rfl
  have hc_s : (permOfAutOp s).cycleEncard (some 2) = 4 := by
    rw [hs_eq, cycleEncard_permOfAutOp_of_rootFlip_eq_zero (rootFlip_wreathMkOp 0 _ _),
      leftSub_wreathMkOp, rightSub_wreathMkOp,
      cycleEncard_permOfAutOp_of_rootFlip_eq_zero (rootFlip_wreathMkOp 0 _ _),
      leftSub_wreathMkOp, rightSub_wreathMkOp, hc_w, permOfAutOp_one,
      Equiv.Perm.cycleEncard_one_eq_zero (by decide)]
    rfl
  have hc_s2 : (permOfAutOp (s ^ 2)).cycleEncard (some 1) = 16 := by
    rw [hs_sq, cycleEncard_one_autOp_some_one 4]
    rfl
  refine ⟨hsK, hs_ne, hc_s, hc_s2, ?_⟩
  rw [hc_s, hc_s2]
  decide

end Lemma6

/-! ### 4. Corollary 3: Orbit Length Upper Bound `2 ^ ⌈n / 2⌉` -/

section Corollary3

/-- Every element `g ∈ J_n^{p,q}` has order dividing `2 ^ ⌈n / 2⌉ = 2 ^ ((n + 1) / 2)`. -/
theorem jGroup_pow_two_pow_ceil_eq_one {p q : ℕ} (hpq : Odd (p + q)) :
    ∀ (n : ℕ) {g : AutOp n}, g ∈ JGroup p q hpq n → g ^ (2 ^ ((n + 1) / 2)) = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · intro g _; exact Subsingleton.elim _ _
    · intro g _; simpa using autOp_pow_two_pow_eq_one 1 g
    · intro g hg
      have hdiv : (m + 3) / 2 = (m + 1) / 2 + 1 := by omega
      have hsqJ : g ^ 2 ∈ JGroup p q hpq (m + 2) := (JGroup p q hpq (m + 2)).pow_mem hg 2
      obtain ⟨hL0, hR0⟩ := rootFlip_children_sq_eq_zero hpq hg
      have hLL := ih m (by omega) (leftSub_mem_JGroup (leftSub_mem_JGroup hsqJ))
      have hLR := ih m (by omega) (rightSub_mem_JGroup (leftSub_mem_JGroup hsqJ))
      have hRL := ih m (by omega) (leftSub_mem_JGroup (rightSub_mem_JGroup hsqJ))
      have hRR := ih m (by omega) (rightSub_mem_JGroup (rightSub_mem_JGroup hsqJ))
      have hL_pow : leftSub (g ^ 2) ^ (2 ^ ((m + 1) / 2)) = 1 := by
        have hL_eta : leftSub (g ^ 2) =
            wreathMkOp 0 (leftSub (leftSub (g ^ 2))) (rightSub (leftSub (g ^ 2))) := by
          conv_lhs => rw [← wreathMkOp_eta (leftSub (g ^ 2)), hL0]
        rw [hL_eta, wreathMkOp_zero_pow, hLL, hLR, wreathMkOp_one]
      have hR_pow : rightSub (g ^ 2) ^ (2 ^ ((m + 1) / 2)) = 1 := by
        have hR_eta : rightSub (g ^ 2) =
            wreathMkOp 0 (leftSub (rightSub (g ^ 2))) (rightSub (rightSub (g ^ 2))) := by
          conv_lhs => rw [← wreathMkOp_eta (rightSub (g ^ 2)), hR0]
        rw [hR_eta, wreathMkOp_zero_pow, hRL, hRR, wreathMkOp_one]
      have hsq_eta : g ^ 2 = wreathMkOp 0 (leftSub (g ^ 2)) (rightSub (g ^ 2)) := by
        conv_lhs => rw [← wreathMkOp_eta (g ^ 2), rootFlip_sq]
      rw [show (m + 2 + 1) / 2 = (m + 1) / 2 + 1 from hdiv, pow_succ', pow_mul, hsq_eta,
        wreathMkOp_zero_pow, hL_pow, hR_pow, wreathMkOp_one]

/-- Every orbit of `g ∈ J_n^{p,q}` has length upper-bounded by `2 ^ ⌈n / 2⌉ = 2 ^ ((n + 1) / 2)`. -/
theorem autOp_orbit_length_le_pow_ceil {p q n : ℕ} (hpq : Odd (p + q)) {g : AutOp n}
    (hg : g ∈ JGroup p q hpq n) (x : List.Vector (Fin 2) n) :
    Function.minimalPeriod (permOfAutOp g) x ≤ 2 ^ ((n + 1) / 2) := by
  have hper : Function.IsPeriodicPt (permOfAutOp g) (2 ^ ((n + 1) / 2)) x := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, ← permOfAutOp_pow,
      jGroup_pow_two_pow_ceil_eq_one hpq n hg, permOfAutOp_one, Equiv.Perm.one_apply]
  exact Nat.le_of_dvd (pow_pos (by decide) _)
    (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper)

/-- Single-letter factorization for arbitrary positive run lengths `a > 0`:
`automatonTreeAut p q hp hq (n + 1) [a] ha = yElem p q (n + 1) ^ a * flipRoot n`. -/
theorem automatonTreeAut_singleton_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    {a : ℕ} (ha : ∀ b ∈ [a], 0 < b) :
    automatonTreeAut p q hp hq (n + 1) [a] ha = yElem p q (n + 1) ^ a * flipRoot n := by
  apply ext_autOp
  intro x
  obtain ⟨x₀, xs, rfl⟩ := List.Vector.exists_eq_cons x
  have hnot : ¬ Even ([a] : List ℕ).length := by simp
  rw [smul_unop_automatonTreeAut, automatonVec_succ, List.Vector.head_cons,
    List.Vector.tail_cons, oppEnd_rld x₀ ha, ite_eq_right hnot]
  have hrld : (rld x₀ [a]).map (symVal p q) = List.replicate a (symVal p q x₀) := by
    simp [rld_cons, rld_nil]
  rw [hrld]
  have hrep : automatonVec p q n xs (List.replicate a (symVal p q x₀)) =
      MulOpposite.unop (if x₀ = 0 then genP p q n ^ a else genQ p q n ^ a) • xs := by
    have hxs := smul_unop_automatonTreeAut p q hp hq n
      (List.replicate a (symVal p q x₀))
      (fun b hb ↦ (List.eq_of_mem_replicate hb) ▸ symVal_pos hp hq x₀) xs
    rw [automatonTreeAut_replicate p q hp hq n (symVal_pos hp hq x₀) a] at hxs
    rw [← hxs]
    have hx0 : x₀ = 0 ∨ x₀ = 1 := by fin_cases x₀ <;> simp
    rcases hx0 with rfl | rfl
    · simp only [symVal_zero, ↓reduceIte, automatonTreeAut_singleton_p hp hq n]
    · simp only [symVal_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        automatonTreeAut_singleton_q hp hq n]
  rw [hrep, yElem_pow, flipRoot_def, wreathMkOp_zero_mul, mul_one, mul_one,
    smul_unop_wreathMkOp, ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)]

/-- For `Odd (p + q)` and any positive-entry input sequence `s` (even with entries outside
`{p, q}`), `automatonTreeAut p q hp hq n s hs` belongs to `J_n^{p,q}`. -/
theorem automatonTreeAut_mem_JGroup_of_pos {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Odd (p + q)) (n : ℕ) {s : List ℕ} (hs : ∀ a ∈ s, 0 < a) :
    automatonTreeAut p q hp hq n s hs ∈ JGroup p q hpq n := by
  rcases n with _ | m
  · trivial
  · induction s with
    | nil =>
      rw [automatonTreeAut_nil]
      exact (JGroup p q hpq (m + 1)).one_mem
    | cons a t ih =>
      have ha : ∀ b ∈ [a], 0 < b := fun b hb ↦ (List.mem_singleton.mp hb) ▸ hs a List.mem_cons_self
      have ht : ∀ b ∈ t, 0 < b := fun b hb ↦ hs b (List.mem_cons_of_mem a hb)
      have hsplit : automatonTreeAut p q hp hq (m + 1) (a :: t) hs =
          automatonTreeAut p q hp hq (m + 1) [a] ha *
            automatonTreeAut p q hp hq (m + 1) t ht := by
        simpa using automatonTreeAut_append p q hp hq (m + 1) ha ht
      rw [hsplit, automatonTreeAut_singleton_eq hp hq m ha]
      exact (JGroup p q hpq (m + 1)).mul_mem
        ((JGroup p q hpq (m + 1)).mul_mem
          ((JGroup p q hpq (m + 1)).pow_mem (yElem_mem_JGroup hpq (Nat.succ_pos m)) a)
          (flipRoot_mem_JGroup hpq m))
        (ih ht)

/-- Corollary 3 (`kolakoski.tex` line 737): when `p + q` is odd, every orbit of `A_n^{p,q}(-, s)`
for any positive-entry input sequence `s` has length at most `2 ^ ⌈n / 2⌉ = 2 ^ ((n + 1) / 2)`. -/
theorem automaton_orbit_length_le_pow_ceil {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : Odd (p + q)) (n : ℕ) (s : List ℕ) (hs : ∀ a ∈ s, 0 < a)
    (x : List.Vector (Fin 2) n) :
    Function.minimalPeriod (automatonPerm p q hp hq n s hs) x ≤ 2 ^ ((n + 1) / 2) := by
  rw [← permOfAutOp_automatonTreeAut]
  exact autOp_orbit_length_le_pow_ceil hpq (automatonTreeAut_mem_JGroup_of_pos hp hq hpq n hs) x

end Corollary3

/-! ### 5. Lemma 7, Theorem 3, and Partial Resolution of Shen's Conjecture -/

section Theorem3

private lemma natCast_zmod2_eq_one_iff_odd (a : ℕ) : (a : ZMod 2) = 1 ↔ Odd a := by
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hnot : ¬ Odd (k + k) := Nat.not_odd_iff_even.mpr ⟨k, rfl⟩
    rw [Nat.cast_add, zmod2_add_self]
    exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hnot⟩
  · refine ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ ?_⟩
    rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_add,
      Nat.cast_one]

private lemma sub_odd_zmod2 {p q : ℕ} (hpq : Odd (p + q)) :
    (p : ZMod 2) - (q : ZMod 2) = 1 := by
  have hpq2 : ((p + q : ℕ) : ZMod 2) = 1 := (natCast_zmod2_eq_one_iff_odd (p + q)).mpr hpq
  rw [Nat.cast_add] at hpq2
  rcases zmod2_eq_zero_or_one_orbits (p : ZMod 2) with hp | hp <;>
    rcases zmod2_eq_zero_or_one_orbits (q : ZMod 2) with hq | hq
  · exfalso; simp [hp, hq] at hpq2
  · rw [hp, hq]; decide
  · rw [hp, hq]; decide
  · exfalso; simp [hp, hq] at hpq2

/-- At every even depth `m + 2 ≥ 2`, `ψ_{m+2}(g) ≡ g_{Lf} (mod 2)` whenever `p + q` is odd. -/
theorem psiModTwo_even_eq_rootFlip_leftSub {p q m : ℕ} (hpq : Odd (p + q))
    (heven : Even (m + 2)) (g : AutOp (m + 2)) :
    psiModTwo (by omega : 2 ≤ m + 2) p q g = rootFlip (leftSub g) := by
  rcases m with _ | _ | k
  · exact psiModTwo_two p q g
  · exact absurd heven (by decide)
  · have hcast : psiModTwo (by omega : 2 ≤ k + 4) p q g =
        ZMod.castHom (pow_dvd_pow 2 (by omega : 1 ≤ (k + 4) / 2)) (ZMod 2)
          (psiVal p q (k + 4) g) := rfl
    rw [hcast, psiVal_even heven g, map_mul, map_sub]
    set φ := ZMod.castHom (pow_dvd_pow 2 (by omega : 1 ≤ (k + 4) / 2)) (ZMod 2)
    have htwice : φ (zmodPowEq (by have := Nat.even_iff.mp heven; omega :
          (k + 2) / 2 + 1 = (k + 4) / 2)
        (twiceCast (psiVal p q (k + 2) (leftSub (leftSub g)) +
          psiVal p q (k + 2) (leftSub (rightSub g))))) = 0 := by
      obtain ⟨z, hz⟩ := ZMod.intCast_surjective
        (psiVal p q (k + 2) (leftSub (leftSub g)) + psiVal p q (k + 2) (leftSub (rightSub g)))
      rw [← hz, twiceCast_intCast, map_intCast, map_intCast, Int.cast_mul, Int.cast_ofNat,
        show (2 : ZMod 2) = 0 from rfl, zero_mul]
    have hpq2 : ((p + q : ℕ) : ZMod 2) = 1 := (natCast_zmod2_eq_one_iff_odd (p + q)).mpr hpq
    have hinv : φ ((((p + q : ℕ) : ZMod (2 ^ ((k + 4) / 2))) ^ 2)⁻¹) = 1 := by
      have hu := congrArg φ
        (ZMod.mul_inv_of_unit _ ((isUnit_sum_pow_two hpq ((k + 4) / 2)).pow 2))
      rw [map_mul, map_pow, map_natCast, hpq2, one_pow, one_mul, map_one] at hu
      exact hu
    rw [htwice, hinv, mul_one, zero_sub]
    rcases zmod2_eq_zero_or_one_orbits (rootFlip (leftSub g)) with hLf | hLf
    · simp [hLf]
    · rw [hLf, ite_eq_left rfl, map_mul, map_natCast, map_sub, map_natCast, map_natCast,
        hpq2, sub_odd_zmod2 hpq, mul_one]
      decide

/-- Consequence of Lemma 7 (`psiModTwo_eq_add`) and `psiModTwo_even_eq_rootFlip_leftSub`: for odd
`m + 3 ≥ 3` and `h ∈ J_{m+4}^{p,q}`, `ψ_{m+3}(h_L) + ψ_{m+3}(h_R) ≡ h_{Lf} (mod 2)`. -/
theorem psiModTwo_odd_add_left_right {p q m : ℕ} (hpq : Odd (p + q)) (hodd : Odd (m + 3))
    {h : AutOp (m + 4)} (hh : h ∈ JGroup p q hpq (m + 4)) :
    psiModTwo (by omega : 2 ≤ m + 3) p q (leftSub h) +
        psiModTwo (by omega : 2 ≤ m + 3) p q (rightSub h) =
      rootFlip (leftSub h) := by
  have heven : Even (m + 4) := hodd.add_one
  rw [← psiModTwo_eq_add hpq hh]
  exact psiModTwo_even_eq_rootFlip_leftSub hpq heven h

private lemma psiModTwo_odd_eq_rootFlip_grandchildren {p q m : ℕ} (hpq : Odd (p + q))
    (hodd : Odd (m + 3)) {g : AutOp (m + 3)} (hg : g ∈ JGroup p q hpq (m + 3)) :
    psiModTwo (by omega : 2 ≤ m + 3) p q g =
      rootFlip (leftSub (leftSub g)) + rootFlip (leftSub (rightSub g)) := by
  have heven : Even (m + 2) := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  rw [psiModTwo_eq_add hpq hg, psiModTwo_even_eq_rootFlip_leftSub hpq heven (leftSub g),
    psiModTwo_even_eq_rootFlip_leftSub hpq heven (rightSub g)]

private lemma rootFlip_grandchildren_sq_odd {p q m : ℕ} (hpq : Odd (p + q))
    (hodd : Odd (m + 3)) {g : AutOp (m + 3)} (hg : g ∈ JGroup p q hpq (m + 3)) :
    let val : ZMod 2 := rootFlip g * psiModTwo (by omega : 2 ≤ m + 3) p q g
    rootFlip (leftSub (leftSub (g ^ 2))) = val ∧
      rootFlip (rightSub (leftSub (g ^ 2))) = val ∧
      rootFlip (leftSub (rightSub (g ^ 2))) = val ∧
      rootFlip (rightSub (rightSub (g ^ 2))) = val := by
  intro val
  have hLR : rootFlip (leftSub g) = rootFlip (rightSub g) := rootFlip_leftSub_eq_rightSub hg
  have hS45 : rootFlip (leftSub (leftSub g)) = rootFlip (rightSub (leftSub g)) :=
    rootFlip_leftSub_eq_rightSub_of_mem_JGroup hpq (leftSub_mem_JGroup hg)
  have hS67 : rootFlip (leftSub (rightSub g)) = rootFlip (rightSub (rightSub g)) :=
    rootFlip_leftSub_eq_rightSub_of_mem_JGroup hpq (rightSub_mem_JGroup hg)
  have hpsi : psiModTwo (by omega : 2 ≤ m + 3) p q g =
      rootFlip (leftSub (leftSub g)) + rootFlip (leftSub (rightSub g)) :=
    psiModTwo_odd_eq_rootFlip_grandchildren hpq hodd hg
  rw [sq]
  rcases zmod2_eq_zero_or_one_orbits (rootFlip g) with hgf | hgf
  · have hval : val = 0 := by simp [val, hgf]
    rw [hval, leftSub_mul_of_zero hgf, rightSub_mul_of_zero hgf]
    rcases zmod2_eq_zero_or_one_orbits (rootFlip (leftSub g)) with hLf | hLf
    · have hRf : rootFlip (rightSub g) = 0 := hLR.symm.trans hLf
      simp [hLf, hRf, zmod2_add_self]
    · have hRf : rootFlip (rightSub g) = 1 := hLR.symm.trans hLf
      simp [hLf, hRf, ← hS45, ← hS67, zmod2_add_self]
  · have hval : val = rootFlip (leftSub (leftSub g)) + rootFlip (leftSub (rightSub g)) := by
      simp [val, hgf, hpsi]
    rw [hval, leftSub_mul_of_one hgf, rightSub_mul_of_one hgf]
    rcases zmod2_eq_zero_or_one_orbits (rootFlip (leftSub g)) with hLf | hLf
    · have hRf : rootFlip (rightSub g) = 0 := hLR.symm.trans hLf
      simp [hLf, hRf, ← hS45, ← hS67, add_comm]
    · have hRf : rootFlip (rightSub g) = 1 := hLR.symm.trans hLf
      simp [hLf, hRf, ← hS45, ← hS67, add_comm]

private lemma cycleEncard_autOp_one_some_two (a : AutOp 1) :
    (permOfAutOp a).cycleEncard (some 2) = if rootFlip a = 1 then 1 else 0 := by
  rcases zmod2_eq_zero_or_one_orbits (rootFlip a) with hf | hf
  · have ha1 : a = 1 := ext_op hf (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [hf, ha1, permOfAutOp_one, Equiv.Perm.cycleEncard_one_eq_zero (by decide),
      ite_eq_right (by decide : (0 : ZMod 2) ≠ 1)]
  · have haf : a = flipRoot 0 := ext_op hf (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [hf, haf, cycleEncard_flipRoot_zero_some_two, ite_eq_left rfl]

private lemma enat_ite_two_add_of_add_eq_one {a b : ZMod 2} (h : a + b = 1) :
    (if a = 1 then (2 : ℕ∞) else 0) + (if b = 1 then (2 : ℕ∞) else 0) = 2 := by
  rcases zmod2_eq_zero_or_one_orbits a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one_orbits b with rfl | rfl
  · exact absurd h (by decide)
  · simp
  · simp
  · exact absurd h (by decide)

/-- Group-level Theorem 3 (`kolakoski.tex` lines 761–794): for odd depth `m + 3 ≥ 3` and
`g ∈ J_{m+3}^{p,q}` (with `Odd (p + q)`), `permOfAutOp g` has `2` cycles of maximal length
`2 ^ ⌈(m + 3) / 2⌉ = 2 ^ ((m + 4) / 2)` if `ψ_{m+3}(g) ≡ 1 (mod 2)` and `g_f = 1`, and `0`
otherwise. -/
theorem theorem3_jGroup {p q m : ℕ} (hpq : Odd (p + q)) (hodd : Odd (m + 3))
    {g : AutOp (m + 3)} (hg : g ∈ JGroup p q hpq (m + 3)) :
    (permOfAutOp g).cycleEncard (some (⟨2 ^ ((m + 4) / 2), pow_pos (by decide) _⟩ : ℕ+)) =
      if psiModTwo (by omega : 2 ≤ m + 3) p q g = 1 ∧ rootFlip g = 1 then 2 else 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · have hl6 := lemma6_repaired hpq (n := 1) hg (v := 2) (le_refl 2)
      obtain ⟨hLL, hLR, hRL, hRR⟩ := rootFlip_grandchildren_sq_odd hpq hodd hg
      have h2eq : (⟨2 ^ (2 - 1), pow_pos (by decide) _⟩ : ℕ+) = (2 : ℕ+) := rfl
      rw [h2eq, cycleEncard_autOp_one_some_two, cycleEncard_autOp_one_some_two,
        cycleEncard_autOp_one_some_two, cycleEncard_autOp_one_some_two, hLL, hLR, hRL, hRR] at hl6
      by_cases hcond : psiModTwo (by omega : 2 ≤ 3) p q g = 1 ∧ rootFlip g = 1
      · have hprod : rootFlip g * psiModTwo (by omega : 2 ≤ 3) p q g = 1 := by
          rw [hcond.1, hcond.2, mul_one]
        rw [ite_eq_left hcond]
        rw [hprod, ite_eq_left rfl, show (1 + 1 + 1 + 1 : ℕ∞) = 2 * 2 from rfl] at hl6
        exact enat_mul_left_cancel (by decide : 0 < 2) hl6
      · have hprod : rootFlip g * psiModTwo (by omega : 2 ≤ 3) p q g ≠ 1 := by
          intro h1
          apply hcond
          rcases zmod2_eq_zero_or_one_orbits (rootFlip g) with hf | hf
          · rw [hf, zero_mul] at h1; exact absurd h1 (by decide)
          · rw [hf, one_mul] at h1; exact ⟨h1, hf⟩
        rw [ite_eq_right hcond]
        rw [ite_eq_right hprod] at hl6
        exact enat_mul_left_cancel (by decide : 0 < 2) (by simpa using hl6)
    · exact absurd hodd (by decide)
    · have hodd_sub : Odd (k + 3) := by
        obtain ⟨t, ht⟩ := hodd
        exact ⟨t - 1, by omega⟩
      have hv : 2 ≤ (k + 6) / 2 := by omega
      have hl6 := lemma6_repaired hpq (n := k + 3) hg (v := (k + 6) / 2) hv
      have hv_sub : (⟨2 ^ ((k + 6) / 2 - 1), pow_pos (by decide) _⟩ : ℕ+) =
          (⟨2 ^ ((k + 4) / 2), pow_pos (by decide) _⟩ : ℕ+) := by
        apply PNat.eq
        change 2 ^ ((k + 6) / 2 - 1) = 2 ^ ((k + 4) / 2)
        congr 1
        omega
      rw [hv_sub] at hl6
      have hsqJ : g ^ 2 ∈ JGroup p q hpq (k + 5) := (JGroup p q hpq (k + 5)).pow_mem hg 2
      have hh1J : leftSub (g ^ 2) ∈ JGroup p q hpq (k + 4) := leftSub_mem_JGroup hsqJ
      have hh2J : rightSub (g ^ 2) ∈ JGroup p q hpq (k + 4) := rightSub_mem_JGroup hsqJ
      rw [ih k (by omega) hodd_sub (leftSub_mem_JGroup hh1J),
        ih k (by omega) hodd_sub (rightSub_mem_JGroup hh1J),
        ih k (by omega) hodd_sub (leftSub_mem_JGroup hh2J),
        ih k (by omega) hodd_sub (rightSub_mem_JGroup hh2J)] at hl6
      obtain ⟨hLL, hLR, hRL, hRR⟩ := rootFlip_grandchildren_sq_odd hpq hodd hg
      by_cases hcond : psiModTwo (by omega : 2 ≤ k + 5) p q g = 1 ∧ rootFlip g = 1
      · have hprod : rootFlip g * psiModTwo (by omega : 2 ≤ k + 5) p q g = 1 := by
          rw [hcond.1, hcond.2, mul_one]
        rw [hprod] at hLL hLR hRL hRR
        rw [hLL, hLR, hRL, hRR] at hl6
        simp only [and_true] at hl6
        have hsum1 : psiModTwo (by omega : 2 ≤ k + 3) p q (leftSub (leftSub (g ^ 2))) +
            psiModTwo (by omega : 2 ≤ k + 3) p q (rightSub (leftSub (g ^ 2))) = 1 :=
          (psiModTwo_odd_add_left_right hpq hodd_sub hh1J).trans hLL
        have hsum2 : psiModTwo (by omega : 2 ≤ k + 3) p q (leftSub (rightSub (g ^ 2))) +
            psiModTwo (by omega : 2 ≤ k + 3) p q (rightSub (rightSub (g ^ 2))) = 1 :=
          (psiModTwo_odd_add_left_right hpq hodd_sub hh2J).trans hRL
        have hpair1 := enat_ite_two_add_of_add_eq_one hsum1
        have hpair2 := enat_ite_two_add_of_add_eq_one hsum2
        have hrhs : (if psiModTwo (by omega : 2 ≤ k + 3) p q (leftSub (leftSub (g ^ 2))) = 1
              then (2 : ℕ∞) else 0) +
            (if psiModTwo (by omega : 2 ≤ k + 3) p q (rightSub (leftSub (g ^ 2))) = 1
              then 2 else 0) +
            (if psiModTwo (by omega : 2 ≤ k + 3) p q (leftSub (rightSub (g ^ 2))) = 1
              then 2 else 0) +
            (if psiModTwo (by omega : 2 ≤ k + 3) p q (rightSub (rightSub (g ^ 2))) = 1
              then 2 else 0) = 2 * 2 := by
          rw [hpair1, add_assoc, hpair2]
          rfl
        rw [hrhs] at hl6
        rw [ite_eq_left hcond]
        exact enat_mul_left_cancel (by decide : 0 < 2) hl6
      · have hprod0 : rootFlip g * psiModTwo (by omega : 2 ≤ k + 5) p q g = 0 := by
          rcases zmod2_eq_zero_or_one_orbits (rootFlip g) with hf | hf
          · rw [hf, zero_mul]
          · rcases zmod2_eq_zero_or_one_orbits (psiModTwo (by omega : 2 ≤ k + 5) p q g) with hψ | hψ
            · rw [hψ, mul_zero]
            · exact absurd ⟨hψ, hf⟩ hcond
        rw [hprod0] at hLL hLR hRL hRR
        rw [hLL, hLR, hRL, hRR] at hl6
        simp only [show (0 : ZMod 2) ≠ 1 by decide, and_false, ↓reduceIte, add_zero] at hl6
        rw [ite_eq_right hcond]
        exact enat_mul_left_cancel (by decide : 0 < 2) (by simpa using hl6)

/-- `psiVal` of `automatonTreeAut p q hp hq n s hs` equals `(s.sum : ZMod (2 ^ (n / 2)))` for every
`n ≥ 1` and positive-entry input sequence `s` when `Odd (p + q)`. -/
@[simp]
theorem psiVal_automatonTreeAut {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : Odd (p + q))
    {n : ℕ} (hn : 1 ≤ n) (s : List ℕ) (hs : ∀ a ∈ s, 0 < a) :
    psiVal p q n (automatonTreeAut p q hp hq n s hs) = (s.sum : ZMod (2 ^ (n / 2))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction s with
  | nil => simp
  | cons a t ih =>
    have ha : ∀ b ∈ [a], 0 < b := fun b hb ↦ (List.mem_singleton.mp hb) ▸ hs a List.mem_cons_self
    have ht : ∀ b ∈ t, 0 < b := fun b hb ↦ hs b (List.mem_cons_of_mem a hb)
    have hsplit : automatonTreeAut p q hp hq (m + 1) (a :: t) hs =
        automatonTreeAut p q hp hq (m + 1) [a] ha *
          automatonTreeAut p q hp hq (m + 1) t ht := by
      simpa using automatonTreeAut_append p q hp hq (m + 1) ha ht
    have hyJ := yElem_mem_JGroup hpq (Nat.succ_pos m)
    have hfJ := flipRoot_mem_JGroup hpq m
    have haJ := automatonTreeAut_mem_JGroup_of_pos hp hq hpq (m + 1) ha
    have htJ := automatonTreeAut_mem_JGroup_of_pos hp hq hpq (m + 1) ht
    rw [hsplit, psiVal_mul haJ htJ, ih ht, automatonTreeAut_singleton_eq hp hq m ha,
      psiVal_mul ((JGroup p q hpq (m + 1)).pow_mem hyJ a) hfJ, psiVal_pow hyJ a,
      psiVal_yElem hpq (Nat.succ_pos m), psiVal_flipRoot, mul_one, add_zero,
      List.sum_cons, Nat.cast_add]

/-- `psiModTwo` of `automatonTreeAut` equals `(s.sum : ZMod 2)` for `n ≥ 2` and `Odd (p + q)`. -/
@[simp]
theorem psiModTwo_automatonTreeAut {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : Odd (p + q))
    {n : ℕ} (hn : 2 ≤ n) (s : List ℕ) (hs : ∀ a ∈ s, 0 < a) :
    psiModTwo hn p q (automatonTreeAut p q hp hq n s hs) = (s.sum : ZMod 2) := by
  have hcast : psiModTwo hn p q (automatonTreeAut p q hp hq n s hs) =
      ZMod.castHom (pow_dvd_pow 2 (by omega : 1 ≤ n / 2)) (ZMod 2)
        (psiVal p q n (automatonTreeAut p q hp hq n s hs)) := rfl
  rw [hcast, psiVal_automatonTreeAut hp hq hpq (by omega) s hs, map_natCast]

/-- `rootFlip` of `automatonTreeAut` at depth `n + 1` equals `(s.length : ZMod 2)`. -/
@[simp]
theorem rootFlip_automatonTreeAut {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    (s : List ℕ) (hs : ∀ a ∈ s, 0 < a) :
    rootFlip (automatonTreeAut p q hp hq (n + 1) s hs) = (s.length : ZMod 2) := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have ha : ∀ b ∈ [a], 0 < b := fun b hb ↦ (List.mem_singleton.mp hb) ▸ hs a List.mem_cons_self
    have ht : ∀ b ∈ t, 0 < b := fun b hb ↦ hs b (List.mem_cons_of_mem a hb)
    have hsplit : automatonTreeAut p q hp hq (n + 1) (a :: t) hs =
        automatonTreeAut p q hp hq (n + 1) [a] ha *
          automatonTreeAut p q hp hq (n + 1) t ht := by
      simpa using automatonTreeAut_append p q hp hq (n + 1) ha ht
    rw [hsplit, rootFlip_mul, ih ht, automatonTreeAut_singleton_eq hp hq n ha, rootFlip_mul,
      yElem_pow, rootFlip_wreathMkOp, rootFlip_flipRoot, zero_add, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_comm]

/-- Theorem 3 (`kolakoski.tex` line 756): for odd `n ≥ 3`, `0 < p, q` with `Odd (p + q)`, and any
positive-entry input sequence `s`, `A_n^{p,q}(-, s)` has `2` orbits of maximal length
`2 ^ ⌈n / 2⌉ = 2 ^ ((n + 1) / 2)` if `|s|` is odd and `Σ(s)` is odd, and `0` otherwise. -/
theorem theorem3_automaton {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : Odd (p + q))
    {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (s : List ℕ) (hs : ∀ a ∈ s, 0 < a) :
    (automatonPerm p q hp hq n s hs).cycleEncard
        (some ⟨2 ^ ((n + 1) / 2), pow_pos (by decide) _⟩) =
      if Odd s.length ∧ Odd s.sum then 2 else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← permOfAutOp_automatonTreeAut, show (m + 3 + 1) / 2 = (m + 4) / 2 from rfl,
    theorem3_jGroup hpq hodd (automatonTreeAut_mem_JGroup_of_pos hp hq hpq (m + 3) hs),
    psiModTwo_automatonTreeAut hp hq hpq (by omega) s hs,
    rootFlip_automatonTreeAut hp hq (m + 2) s hs]
  have hiff : ((s.sum : ZMod 2) = 1 ∧ (s.length : ZMod 2) = 1) ↔ Odd s.length ∧ Odd s.sum := by
    rw [natCast_zmod2_eq_one_iff_odd, natCast_zmod2_eq_one_iff_odd, and_comm]
  by_cases h : Odd s.length ∧ Odd s.sum
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Biconditional phrasing of Theorem 3 (`kolakoski.tex` line 756): for odd `n ≥ 3` and
`Odd (p + q)`, `A_n^{p,q}(-, s)` has `2` orbits of length `2 ^ ⌈n / 2⌉` iff `|s|` and `Σ(s)` are
both odd, and `0` orbits of length `2 ^ ⌈n / 2⌉` otherwise. -/
theorem theorem3_automaton_iff {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : Odd (p + q))
    {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (s : List ℕ) (hs : ∀ a ∈ s, 0 < a) :
    ((automatonPerm p q hp hq n s hs).cycleEncard
        (some ⟨2 ^ ((n + 1) / 2), pow_pos (by decide) _⟩) = 2 ↔
      Odd s.length ∧ Odd s.sum) ∧
    ((automatonPerm p q hp hq n s hs).cycleEncard
        (some ⟨2 ^ ((n + 1) / 2), pow_pos (by decide) _⟩) = 0 ↔
      ¬ (Odd s.length ∧ Odd s.sum)) := by
  rw [theorem3_automaton hp hq hpq hodd hn s hs]
  by_cases h : Odd s.length ∧ Odd s.sum <;> simp [h]

/-- Partial resolution of Shen's conjecture (`kolakoski.tex` line 701): for every `m ≥ 1` and odd
`n`, `A_n^{1, 2m}(-, [1])` admits an orbit of maximal length `2 ^ ⌈n / 2⌉ = 2 ^ ((n + 1) / 2)`. -/
theorem shen_partial_exists_max_orbit {m n : ℕ} (hm : 1 ≤ m) (hodd : Odd n) :
    ∃ x : List.Vector (Fin 2) n,
      Function.minimalPeriod
        (automatonPerm 1 (2 * m) Nat.one_pos (by omega) n [1] (by simp)) x =
      2 ^ ((n + 1) / 2) := by
  obtain ⟨k, rfl⟩ := hodd
  rcases k with _ | k
  · exact ⟨List.Vector.replicate 1 0, shenOrbitConjecture_one hm⟩
  · let σ := automatonPerm 1 (2 * m) Nat.one_pos (by omega) (2 * (k + 1) + 1) [1] (by simp)
    let ℓ : ℕ+ := ⟨2 ^ ((2 * (k + 1) + 1 + 1) / 2), pow_pos (by decide) _⟩
    have hpq : Odd (1 + 2 * m) := ⟨m, by omega⟩
    have hc : σ.cycleEncard (some ℓ) = 2 := by
      have hthm := theorem3_automaton Nat.one_pos (by omega : 0 < 2 * m) hpq
        ⟨k + 1, rfl⟩ (by omega : 3 ≤ 2 * (k + 1) + 1) [1] (by simp)
      simpa [σ, ℓ] using hthm
    have hpos : 0 < (σ.orbitClassSet (some ℓ)).encard := by
      rw [← Equiv.Perm.cycleEncard_def, hc]
      decide
    obtain ⟨o, ho⟩ := Set.encard_pos.mp hpos
    obtain ⟨x, rfl⟩ := Equiv.Perm.mkOrbitQuotient_surjective σ o
    exact ⟨x, Equiv.Perm.orbitLength_mkOrbitQuotient_eq_some_iff.mp
      (Equiv.Perm.mem_orbitClassSet_iff.mp ho)⟩

end Theorem3

end Papers.arxiv_2605_14234

end
