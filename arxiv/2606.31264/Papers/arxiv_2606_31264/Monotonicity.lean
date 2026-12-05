module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurab Bardhan, Nipen Saikia, "Some new
   congruences and identities for $SOME(n)$, $DSOME(n)$, $\overline{SOME}(n)$ functions and
   analogues", arXiv:2606.31264, https://arxiv.org/abs/2606.31264. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31264.Defs

/-!
# Triangular Generating Function and Monotonicity of `SOME` and `\overline{SOME}`

Under standard Lean axioms, this module formalizes the triangular-number generating-function
factorization for $\mathrm{SOME}(n)$ together with the step-$2$ monotonicity, parity-subsequence
monotonicity, step-$1$ non-monotonicity witnesses, and parity-sum dominance inequalities for
$\mathrm{SOME}(n)$ and $\overline{\mathrm{SOME}}(n)$ from Gaurab Bardhan and Nipen Saikia, *"Some
new congruences and identities for $SOME(n)$, $DSOME(n)$, $\overline{SOME}(n)$ functions and
analogues"* (`arXiv:2606.31264`).

## Main declarations

- **Triangular generating-function factorization**:
  `expand_two_pentagonalSeries_mul_someSeries` and
  `someSeries_eq_expand_two_partitionSeries_sq_mul_triangularWeightedSeries`, proved by applying
  the formal Euler operator $D = X \frac{d}{dX}$ to Gauss's identity
  $(X; X)_\infty \psi(X) = (X^2; X^2)_\infty^2$.
- **Step-$2$ monotonicity and parity dominance for `some`**:
  `coeff_expand_two_partitionSeries_mul_triangularWeightedSeries`,
  `some_sub_some_sub_two_ge_sum_triangular`, `some_sub_two_le_some`, `some_two`, `some_three`,
  `not_forall_pos_not_some_le_succ`, `not_forall_pos_some_le_succ`, `exists_pos_some_succ_lt`,
  `monotone_some_even`, `monotone_some_odd`, `monotoneOn_some_two_mul_sub_one`, `some_odd_pos`,
  `some_nonneg`, and `sum_evenPartSum_le_sum_oddPartSum`.
- **Auxiliary series $U(X)$, step-$2$ monotonicity, and parity dominance for `overpartitionSome`**:
  `overpartitionAuxUSeries`, `overpartitionAuxUSeries_def`, `coeff_overpartitionAuxUSeries_zero`,
  `constantCoeff_overpartitionAuxUSeries`, `overpartitionSomeSeries_eq_overpartitionAuxUSeries_mul`,
  `overpartitionAuxUSeries_eq_two_mul_distinctsSeries_sq_mul_oddSomeInnerSeries`,
  `coeff_overpartitionAuxUSeries_nonneg`, `coeff_overpartitionAuxUSeries_le_sub`,
  `overpartitionSome_sub_two_le_overpartitionSome`, `overpartitionSome_two`,
  `overpartitionSome_three`, `not_forall_pos_not_overpartitionSome_le_succ`,
  `not_forall_pos_overpartitionSome_le_succ`, `exists_pos_overpartitionSome_succ_lt`,
  `monotone_overpartitionSome_even`, `monotone_overpartitionSome_odd`,
  `monotoneOn_overpartitionSome_two_mul_sub_one`, `overpartitionSome_odd_pos`,
  `overpartitionSome_nonneg`, and `sum_overpartitions_evenPartSum_le_oddPartSum`.

## Source correspondence

Source file: `Nsome.tex` (`arXiv:2606.31264`):
- Section 1 (`\label{Tr}`, lines 143–145): `expand_two_pentagonalSeries_mul_someSeries`,
  `someSeries_eq_expand_two_partitionSeries_sq_mul_triangularWeightedSeries`.
- Section 3 (`\label{th1}`, `\label{mt8e2}`–`\label{mt8e5}`, lines 620–690):
  `coeff_expand_two_partitionSeries_mul_triangularWeightedSeries`,
  `some_sub_some_sub_two_ge_sum_triangular`, `some_sub_two_le_some`.
- Section 3 (Corollaries 3.9–3.11, lines 693–710): `some_two`, `some_three`,
  `not_forall_pos_not_some_le_succ`, `not_forall_pos_some_le_succ`, `exists_pos_some_succ_lt`,
  `monotone_some_even`, `monotone_some_odd`, `monotoneOn_some_two_mul_sub_one`, `some_odd_pos`,
  `some_nonneg`, `sum_evenPartSum_le_sum_oddPartSum`.
- Section 3 (`\label{th2}`, `\label{mt9e1}`–`\label{mt9e7}`, lines 712–786):
  `overpartitionAuxUSeries`, `overpartitionSomeSeries_eq_overpartitionAuxUSeries_mul`,
  `overpartitionAuxUSeries_eq_two_mul_distinctsSeries_sq_mul_oddSomeInnerSeries`,
  `coeff_overpartitionAuxUSeries_nonneg`, `coeff_overpartitionAuxUSeries_le_sub`,
  `overpartitionSome_sub_two_le_overpartitionSome`.
- Section 3 (Corollaries 3.13–3.15, lines 788–795): `overpartitionSome_two`,
  `overpartitionSome_three`, `not_forall_pos_not_overpartitionSome_le_succ`,
  `not_forall_pos_overpartitionSome_le_succ`, `exists_pos_overpartitionSome_succ_lt`,
  `monotone_overpartitionSome_even`, `monotone_overpartitionSome_odd`,
  `monotoneOn_overpartitionSome_two_mul_sub_one`, `overpartitionSome_odd_pos`,
  `overpartitionSome_nonneg`, `sum_overpartitions_evenPartSum_le_oddPartSum`.

## Formalization Notes

- **Corollaries 3.9 and 3.13 (`Nsome.tex`, lines 693–694 and 788–789, `arXiv:2606.31264`)**:
  The source writes "For any integer $n$, $SOME(n+1)\ngeq SOME(n)$" and "For any integer $n$,
  $\overline{SOME}(n+1)\ngeq \overline{SOME}(n)$" to express that universal step-$1$ monotonicity
  fails (in contrast to the step-$2$ monotonicity proved in `\label{th1}` and `\label{th2}`).
  Read literally with the universal quantifier scoping outside $\ngeq$ (`∀ n ≥ 1, ¬ (f n ≤ f (n +
  1))`), both statements fail at $n = 2$, since $\mathrm{SOME}(2) = 0 \le 5 = \mathrm{SOME}(3)$
  (`not_forall_pos_not_some_le_succ`) and $\overline{\mathrm{SOME}}(2) = 0 \le 8 =
  \overline{\mathrm{SOME}}(3)$ (`not_forall_pos_not_overpartitionSome_le_succ`). We formalize both
  these counterexamples and the intended negation of universal step-$1$ monotonicity on positive
  integers (`not_forall_pos_some_le_succ`, `exists_pos_some_succ_lt`,
  `not_forall_pos_overpartitionSome_le_succ`, `exists_pos_overpartitionSome_succ_lt`), witnessed
  at $n = 1$ where $\mathrm{SOME}(2) = 0 < 1 = \mathrm{SOME}(1)$ and
  $\overline{\mathrm{SOME}}(2) = 0 < 2 = \overline{\mathrm{SOME}}(1)$.
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2606_31264

/-! ### Section 1: Formal Euler Operator and Triangular Generating Function -/

private noncomputable def qDeriv (f : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.X * d⁄dX f

private theorem qDeriv_def (f : ℤ⟦X⟧) : qDeriv f = PowerSeries.X * d⁄dX f := rfl

private theorem coeff_qDeriv (f : ℤ⟦X⟧) (n : ℕ) :
    (qDeriv f).coeff n = (n : ℤ) * f.coeff n := by
  rw [qDeriv_def, ← pow_one (PowerSeries.X : ℤ⟦X⟧), PowerSeries.coeff_X_pow_mul']
  rcases n with _ | m
  · simp
  · rw [ite_eq_left (by omega : 1 ≤ m + 1), Nat.add_sub_cancel, PowerSeries.coeff_derivative]
    push_cast; ring

private theorem qDeriv_one : qDeriv 1 = 0 := by
  ext n; rw [coeff_qDeriv, PowerSeries.coeff_one]; split_ifs with h <;> simp [h]

private theorem qDeriv_mul (f g : ℤ⟦X⟧) :
    qDeriv (f * g) = qDeriv f * g + f * qDeriv g := by
  rw [qDeriv_def, qDeriv_def, qDeriv_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

private theorem qDeriv_sq (f : ℤ⟦X⟧) : qDeriv (f ^ 2) = 2 * f * qDeriv f := by
  rw [sq, qDeriv_mul]; ring

private theorem qDeriv_expand_two (f : ℤ⟦X⟧) :
    qDeriv (PowerSeries.expand 2 (NeZero.ne 2) f) =
      2 * PowerSeries.expand 2 (NeZero.ne 2) (qDeriv f) := by
  ext n
  rw [coeff_qDeriv, show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul]
  by_cases h2 : 2 ∣ n
  · obtain ⟨k, rfl⟩ := h2
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, coeff_qDeriv]
    push_cast; ring
  · simp [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]

private theorem qDeriv_partitionSeries :
    qDeriv (Nat.Partition.partitionSeries ℤ) =
      Nat.Partition.partitionSeries ℤ * sigmaSeries := by
  rw [qDeriv_def, ← PowerSeries.weightedPartitionSeries_const_one ℤ,
    PowerSeries.derivative_weightedPartitionSeries ℤ (fun _ ↦ 1)]
  have hsig : (PowerSeries.X : ℤ⟦X⟧) *
      PowerSeries.mk (fun m ↦ (Combinatorics.weightedDivisorSum (fun _ ↦ 1) (m + 1) : ℤ)) =
      sigmaSeries := by
    ext n
    rw [← pow_one (PowerSeries.X : ℤ⟦X⟧), PowerSeries.coeff_X_pow_mul', coeff_sigmaSeries]
    rcases n with _ | m
    · simp
    · rw [ite_eq_left (by omega : 1 ≤ m + 1), Nat.add_sub_cancel, PowerSeries.coeff_mk]
      have h1 : Combinatorics.weightedDivisorSum (fun _ ↦ 1) (m + 1) =
          ArithmeticFunction.sigma 1 (m + 1) := by
        simpa using Combinatorics.weightedDivisorSum_pow_pred (d := 1) le_rfl (m + 1)
      simp [h1]
  calc (PowerSeries.X : ℤ⟦X⟧) *
          (PowerSeries.mk (fun m ↦ (Combinatorics.weightedDivisorSum (fun _ ↦ 1) (m + 1) : ℤ)) *
            PowerSeries.weightedPartitionSeries ℤ (fun _ ↦ 1))
      = PowerSeries.weightedPartitionSeries ℤ (fun _ ↦ 1) *
          (PowerSeries.X * PowerSeries.mk
            (fun m ↦ (Combinatorics.weightedDivisorSum (fun _ ↦ 1) (m + 1) : ℤ))) := by ring
    _ = PowerSeries.weightedPartitionSeries ℤ (fun _ ↦ 1) * sigmaSeries := by rw [hsig]

private theorem qDeriv_pentagonalSeries :
    qDeriv (PowerSeries.pentagonalSeries ℤ) =
      -PowerSeries.pentagonalSeries ℤ * sigmaSeries := by
  have hmul := congrArg qDeriv (Nat.Partition.partitionSeries_mul_pentagonalSeries ℤ)
  rw [qDeriv_mul, qDeriv_partitionSeries, qDeriv_one] at hmul
  have hcancel : sigmaSeries +
      Nat.Partition.partitionSeries ℤ * qDeriv (PowerSeries.pentagonalSeries ℤ) = 0 := by
    calc sigmaSeries + Nat.Partition.partitionSeries ℤ * qDeriv (PowerSeries.pentagonalSeries ℤ)
        = (Nat.Partition.partitionSeries ℤ * PowerSeries.pentagonalSeries ℤ) * sigmaSeries +
            Nat.Partition.partitionSeries ℤ * qDeriv (PowerSeries.pentagonalSeries ℤ) := by
              rw [Nat.Partition.partitionSeries_mul_pentagonalSeries, one_mul]
      _ = Nat.Partition.partitionSeries ℤ * sigmaSeries * PowerSeries.pentagonalSeries ℤ +
            Nat.Partition.partitionSeries ℤ * qDeriv (PowerSeries.pentagonalSeries ℤ) := by ring
      _ = 0 := hmul
  have heq : Nat.Partition.partitionSeries ℤ * qDeriv (PowerSeries.pentagonalSeries ℤ) =
      -sigmaSeries := eq_neg_of_add_eq_zero_right hcancel
  calc qDeriv (PowerSeries.pentagonalSeries ℤ)
      = (PowerSeries.pentagonalSeries ℤ * Nat.Partition.partitionSeries ℤ) *
          qDeriv (PowerSeries.pentagonalSeries ℤ) := by
            rw [Nat.Partition.pentagonalSeries_mul_partitionSeries, one_mul]
    _ = PowerSeries.pentagonalSeries ℤ *
          (Nat.Partition.partitionSeries ℤ * qDeriv (PowerSeries.pentagonalSeries ℤ)) := by ring
    _ = -PowerSeries.pentagonalSeries ℤ * sigmaSeries := by rw [heq]; ring

private theorem qDeriv_ramanujanPsi :
    qDeriv (PowerSeries.ramanujanPsi ℤ) = triangularWeightedSeries := by
  rw [qDeriv_def, ← triangularWeightedSeries_def]

private theorem pentagonalSeries_mul_triangularWeightedSeries :
    PowerSeries.pentagonalSeries ℤ * triangularWeightedSeries =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) ^ 2 *
        someInnerSeries := by
  set E : ℤ⟦X⟧ := PowerSeries.pentagonalSeries ℤ
  set E2 : ℤ⟦X⟧ := PowerSeries.expand 2 (NeZero.ne 2) E
  have hgauss := congrArg qDeriv (PowerSeries.pentagonalSeries_mul_ramanujanPsi (R := ℤ))
  rw [qDeriv_mul, qDeriv_pentagonalSeries, qDeriv_ramanujanPsi, qDeriv_sq, qDeriv_expand_two,
    qDeriv_pentagonalSeries] at hgauss
  have hexp : PowerSeries.expand 2 (NeZero.ne 2) (-E * sigmaSeries) =
      -E2 * PowerSeries.expand 2 (NeZero.ne 2) sigmaSeries := by
    rw [map_mul, map_neg]
  have hlhs : -E * sigmaSeries * PowerSeries.ramanujanPsi ℤ + E * triangularWeightedSeries =
      -E2 ^ 2 * sigmaSeries + E * triangularWeightedSeries := by
    calc -E * sigmaSeries * PowerSeries.ramanujanPsi ℤ + E * triangularWeightedSeries
        = -(E * PowerSeries.ramanujanPsi ℤ) * sigmaSeries + E * triangularWeightedSeries := by ring
      _ = -E2 ^ 2 * sigmaSeries + E * triangularWeightedSeries := by
            rw [PowerSeries.pentagonalSeries_mul_ramanujanPsi]
  rw [hlhs, hexp] at hgauss
  calc E * triangularWeightedSeries
      = (-E2 ^ 2 * sigmaSeries + E * triangularWeightedSeries) + E2 ^ 2 * sigmaSeries := by ring
    _ = 2 * E2 * (2 * (-E2 * PowerSeries.expand 2 (NeZero.ne 2) sigmaSeries)) +
          E2 ^ 2 * sigmaSeries := by rw [hgauss]
    _ = E2 ^ 2 * (sigmaSeries - 4 * PowerSeries.expand 2 (NeZero.ne 2) sigmaSeries) := by ring
    _ = E2 ^ 2 * someInnerSeries := by rw [← someInnerSeries_eq_sigmaSeries_sub]

private theorem expand_two_partitionSeries_mul_pentagonalSeries :
    PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℤ) *
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) = 1 := by
  rw [← map_mul, Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one]

/-- Denominator-cleared triangular generating-function identity
$(X^2; X^2)_\infty \sum_{n \ge 0} \mathrm{SOME}(n) X^n = P(X^2) \sum_{m \ge 0} T_m X^{T_m}$. -/
theorem expand_two_pentagonalSeries_mul_someSeries :
    PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) * someSeries =
      PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℤ) *
        triangularWeightedSeries := by
  set P : ℤ⟦X⟧ := Nat.Partition.partitionSeries ℤ
  set E : ℤ⟦X⟧ := PowerSeries.pentagonalSeries ℤ
  set P2 : ℤ⟦X⟧ := PowerSeries.expand 2 (NeZero.ne 2) P
  set E2 : ℤ⟦X⟧ := PowerSeries.expand 2 (NeZero.ne 2) E
  calc E2 * someSeries
      = E2 * (P * someInnerSeries) := by rw [someSeries_eq_partitionSeries_mul_someInnerSeries]
    _ = (P2 * E2) * E2 * (P * someInnerSeries) := by
          rw [expand_two_partitionSeries_mul_pentagonalSeries, one_mul]
    _ = P * P2 * (E2 ^ 2 * someInnerSeries) := by ring
    _ = P * P2 * (E * triangularWeightedSeries) := by
          rw [← pentagonalSeries_mul_triangularWeightedSeries]
    _ = (P * E) * (P2 * triangularWeightedSeries) := by ring
    _ = P2 * triangularWeightedSeries := by
          rw [Nat.Partition.partitionSeries_mul_pentagonalSeries, one_mul]

/-- **Andrews–Dastidar triangular generating function**:
$\sum_{n \ge 0} \mathrm{SOME}(n) X^n = P(X^2)^2 \sum_{m \ge 0} T_m X^{T_m}$, where
$T_m = m(m + 1) / 2$. -/
theorem someSeries_eq_expand_two_partitionSeries_sq_mul_triangularWeightedSeries :
    someSeries =
      PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℤ) ^ 2 *
        triangularWeightedSeries := by
  set P2 : ℤ⟦X⟧ := PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℤ)
  set E2 : ℤ⟦X⟧ := PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)
  calc someSeries
      = (P2 * E2) * someSeries := by
          rw [expand_two_partitionSeries_mul_pentagonalSeries, one_mul]
    _ = P2 * (E2 * someSeries) := by ring
    _ = P2 * (P2 * triangularWeightedSeries) := by
          rw [expand_two_pentagonalSeries_mul_someSeries]
    _ = P2 ^ 2 * triangularWeightedSeries := by ring

/-! ### Section 2: Partition Difference Series and Step-`2` Monotonicity of `SOME(n)` -/

private theorem coeff_one_sub_X_sq_mul (f : ℤ⟦X⟧) {n : ℕ} (hn : 2 ≤ n) :
    ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * f).coeff n = f.coeff n - f.coeff (n - 2) := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_left hn]

private theorem coeff_mul_nonneg {f g : ℤ⟦X⟧} (hf : ∀ k, 0 ≤ f.coeff k)
    (hg : ∀ k, 0 ≤ g.coeff k) (n : ℕ) :
    0 ≤ (f * g).coeff n := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun ij _ ↦ mul_nonneg (hf ij.1) (hg ij.2)

private noncomputable def partitionDiffSeries : ℤ⟦X⟧ :=
  (1 - PowerSeries.X) * Nat.Partition.partitionSeries ℤ - 1

private theorem partitionDiffSeries_def :
    partitionDiffSeries = (1 - PowerSeries.X) * Nat.Partition.partitionSeries ℤ - 1 := rfl

private theorem one_add_expand_two_partitionDiffSeries :
    (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) *
        PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℤ) =
      1 + PowerSeries.expand 2 (NeZero.ne 2) partitionDiffSeries := by
  rw [partitionDiffSeries_def, map_sub, map_mul, map_sub, map_one, PowerSeries.expand_X]
  ring

private theorem card_partition_mono : Monotone (fun k : ℕ ↦ Fintype.card (Nat.Partition k)) := by
  intro a b hab
  dsimp only
  rw [← Combinatorics.weightedPartitionCount_const_one a,
    ← Combinatorics.weightedPartitionCount_const_one b]
  exact Combinatorics.monotone_weightedPartitionCount_of_one_le (α := fun _ ↦ 1) le_rfl hab

private theorem coeff_partitionDiffSeries_nonneg (k : ℕ) :
    0 ≤ partitionDiffSeries.coeff k := by
  rw [partitionDiffSeries_def, sub_mul, one_mul, map_sub, map_sub,
    Nat.Partition.coeff_partitionSeries, ← pow_one (PowerSeries.X : ℤ⟦X⟧),
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  rcases k with _ | m
  · simp
  · rw [ite_eq_left (by omega : 1 ≤ m + 1), ite_eq_right (Nat.succ_ne_zero m),
      Nat.add_sub_cancel, Nat.Partition.coeff_partitionSeries, sub_zero, sub_nonneg]
    exact Int.ofNat_le.mpr (card_partition_mono (Nat.le_succ m))

private theorem coeff_expand_two_partitionDiffSeries_nonneg (k : ℕ) :
    0 ≤ (PowerSeries.expand 2 (NeZero.ne 2) partitionDiffSeries).coeff k := by
  rw [PowerSeries.coeff_expand]
  split_ifs with h2
  · exact coeff_partitionDiffSeries_nonneg (k / 2)
  · exact le_rfl

private theorem coeff_le_one_sub_X_sq_mul_of_eq_mul_expand_partitionSeries
    {F G : ℤ⟦X⟧}
    (hFG : F = G * PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℤ))
    (hG : ∀ k, 0 ≤ G.coeff k) (n : ℕ) :
    G.coeff n ≤ ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * F).coeff n := by
  have hid : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * F =
      G + G * PowerSeries.expand 2 (NeZero.ne 2) partitionDiffSeries := by
    rw [hFG]
    calc (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) *
            (G * PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℤ))
        = G * ((1 - PowerSeries.X ^ 2) *
            PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℤ)) := by ring
      _ = G * (1 + PowerSeries.expand 2 (NeZero.ne 2) partitionDiffSeries) := by
            rw [one_add_expand_two_partitionDiffSeries]
      _ = G + G * PowerSeries.expand 2 (NeZero.ne 2) partitionDiffSeries := by ring
  rw [hid, map_add]
  exact le_add_of_nonneg_right
    (coeff_mul_nonneg hG coeff_expand_two_partitionDiffSeries_nonneg n)

private theorem coeff_expand_two_partitionSeries_nonneg (k : ℕ) :
    0 ≤ (PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℤ)).coeff k := by
  rw [PowerSeries.coeff_expand]
  split_ifs with h2
  · rw [Nat.Partition.coeff_partitionSeries]; exact Nat.cast_nonneg _
  · exact le_rfl

private theorem coeff_triangularWeightedSeries_nonneg (k : ℕ) :
    0 ≤ triangularWeightedSeries.coeff k := by
  rw [coeff_triangularWeightedSeries, PowerSeries.coeff_ramanujanPsi]
  dsimp only
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg k) zero_le_one
  · rw [mul_zero]

private theorem two_mul_tri_eq (r : ℕ) : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self r))

private theorem le_tri_self (r : ℕ) : r ≤ r * (r + 1) / 2 := by
  have h := two_mul_tri_eq r
  rcases r with _ | m
  · simp
  · nlinarith

private theorem tri_injective : Function.Injective (fun r : ℕ ↦ r * (r + 1) / 2) := by
  refine (strictMono_nat_of_lt_succ fun r ↦ ?_).injective
  have h1 := two_mul_tri_eq r
  have h2 := two_mul_tri_eq (r + 1)
  nlinarith

/-- Coefficient expansion of $P(X^2) \sum_{r \ge 1} T_r X^{T_r}$ at degree `n` as a finite sum over
positive triangular indices $r$ with $T_r \le n$ and $n - T_r$ even. -/
theorem coeff_expand_two_partitionSeries_mul_triangularWeightedSeries (n : ℕ) :
    (PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℤ) *
        triangularWeightedSeries).coeff n =
      ∑ r ∈ (Finset.Icc 1 n).filter
          (fun r ↦ r * (r + 1) / 2 ≤ n ∧ Even (n - r * (r + 1) / 2)),
        ((r * (r + 1) / 2 : ℕ) : ℤ) *
          (Fintype.card (Nat.Partition ((n - r * (r + 1) / 2) / 2)) : ℤ) := by
  set P2 : ℤ⟦X⟧ := PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℤ)
  set S : Finset ℕ := (Finset.Icc 1 n).filter
    (fun r ↦ r * (r + 1) / 2 ≤ n ∧ Even (n - r * (r + 1) / 2))
  set tri : ℕ → ℕ := fun r ↦ r * (r + 1) / 2
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : S.image tri ⊆ Finset.range (n + 1) := by
    intro k hk
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
    have hle : tri r ≤ n := (Finset.mem_filter.mp hr).2.1
    exact Finset.mem_range.mpr (by omega)
  have hzero : ∀ k ∈ Finset.range (n + 1), k ∉ S.image tri →
      triangularWeightedSeries.coeff k * P2.coeff (n - k) = 0 := by
    intro k hk hnot
    rw [Finset.mem_range] at hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [coeff_triangularWeightedSeries]
    · by_cases hex : ∃ r : ℕ, tri r = k
      · obtain ⟨r, rfl⟩ := hex
        have htn : tri r ≤ n := Nat.lt_succ_iff.mp hk
        have hr1 : 1 ≤ r := by
          rcases r with _ | m
          · exfalso; exact hk0 (by simp [tri])
          · omega
        have hrn : r ≤ n := (le_tri_self r).trans htn
        have hnotS : r ∉ S := fun hrS ↦ hnot (Finset.mem_image_of_mem tri hrS)
        have hnev : ¬ Even (n - tri r) := fun hev ↦
          hnotS (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hrn⟩, ⟨htn, hev⟩⟩)
        have hndvd : ¬ (2 ∣ n - tri r) := fun hd ↦ hnev (even_iff_two_dvd.mpr hd)
        rw [PowerSeries.coeff_expand, ite_eq_right hndvd, mul_zero]
      · push Not at hex
        rw [coeff_triangularWeightedSeries_eq_zero hex, zero_mul]
  rw [← Finset.sum_subset hsub hzero,
    Finset.sum_image (fun a _ b _ h ↦ tri_injective h)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hdvd : 2 ∣ n - tri r := even_iff_two_dvd.mp (Finset.mem_filter.mp hr).2.2
  rw [coeff_triangularWeightedSeries_tri, PowerSeries.coeff_expand, ite_eq_left hdvd,
    Nat.Partition.coeff_partitionSeries]

/-- Triangular-partition lower bound on $\mathrm{SOME}(n) - \mathrm{SOME}(n - 2)$ for $n \ge 2$. -/
theorem some_sub_some_sub_two_ge_sum_triangular {n : ℕ} (hn : 2 ≤ n) :
    ∑ r ∈ (Finset.Icc 1 n).filter
        (fun r ↦ r * (r + 1) / 2 ≤ n ∧ Even (n - r * (r + 1) / 2)),
      ((r * (r + 1) / 2 : ℕ) : ℤ) *
        (Fintype.card (Nat.Partition ((n - r * (r + 1) / 2) / 2)) : ℤ) ≤
      some n - some (n - 2) := by
  set P2 : ℤ⟦X⟧ := PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℤ)
  have hfac : someSeries = (P2 * triangularWeightedSeries) * P2 := by
    rw [someSeries_eq_expand_two_partitionSeries_sq_mul_triangularWeightedSeries]; ring
  have hG : ∀ k, 0 ≤ (P2 * triangularWeightedSeries).coeff k :=
    coeff_mul_nonneg coeff_expand_two_partitionSeries_nonneg
      coeff_triangularWeightedSeries_nonneg
  have hle := coeff_le_one_sub_X_sq_mul_of_eq_mul_expand_partitionSeries hfac hG n
  rwa [coeff_expand_two_partitionSeries_mul_triangularWeightedSeries,
    coeff_one_sub_X_sq_mul someSeries hn, coeff_someSeries, coeff_someSeries] at hle

/-- **Step-$2$ monotonicity of $\mathrm{SOME}$**: for every integer $n \ge 2$,
$\mathrm{SOME}(n - 2) \le \mathrm{SOME}(n)$. -/
theorem some_sub_two_le_some {n : ℕ} (hn : 2 ≤ n) : some (n - 2) ≤ some n := by
  have hsum_nonneg : 0 ≤ ∑ r ∈ (Finset.Icc 1 n).filter
        (fun r ↦ r * (r + 1) / 2 ≤ n ∧ Even (n - r * (r + 1) / 2)),
      ((r * (r + 1) / 2 : ℕ) : ℤ) *
        (Fintype.card (Nat.Partition ((n - r * (r + 1) / 2) / 2)) : ℤ) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact sub_nonneg.mp (hsum_nonneg.trans (some_sub_some_sub_two_ge_sum_triangular hn))

/-! ### Section 3: Small Values, Step-`1` Witnesses, Parity Monotonicity & Dominance for `SOME` -/

/-- Exact evaluation $\mathrm{SOME}(2) = 0$. -/
@[simp] theorem some_two : some 2 = 0 := by
  have h := congrArg (PowerSeries.coeff 2) someSeries_eq_partitionSeries_mul_someInnerSeries
  rw [coeff_someSeries, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    at h
  simp_rw [Nat.Partition.coeff_partitionSeries, ← Combinatorics.weightedPartitionCount_const_one,
    ← Combinatorics.weightedPartitionCompute_eq, coeff_someInnerSeries] at h
  exact h.trans (by decide)

/-- Exact evaluation $\mathrm{SOME}(3) = 5$. -/
@[simp] theorem some_three : some 3 = 5 := by
  have h := congrArg (PowerSeries.coeff 3) someSeries_eq_partitionSeries_mul_someInnerSeries
  rw [coeff_someSeries, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    at h
  simp_rw [Nat.Partition.coeff_partitionSeries, ← Combinatorics.weightedPartitionCount_const_one,
    ← Combinatorics.weightedPartitionCompute_eq, coeff_someInnerSeries] at h
  exact h.trans (by decide)

/-- Counterexample to the literal universal reading $\forall n \ge 1,\ \neg (\mathrm{SOME}(n) \le
\mathrm{SOME}(n + 1))$: at $n = 2$, $\mathrm{SOME}(2) = 0 \le 5 = \mathrm{SOME}(3)$. -/
theorem not_forall_pos_not_some_le_succ : ¬ ∀ n : ℕ, 1 ≤ n → ¬ (some n ≤ some (n + 1)) := by
  intro h
  exact h 2 (by omega) (by rw [some_two, some_three]; decide)

/-- Failure of universal step-$1$ monotonicity of $\mathrm{SOME}$ on positive integers: it is not
the case that $\mathrm{SOME}(n) \le \mathrm{SOME}(n + 1)$ for all $n \ge 1$. -/
theorem not_forall_pos_some_le_succ : ¬ ∀ n : ℕ, 1 ≤ n → some n ≤ some (n + 1) := by
  intro h
  have h1 := h 1 le_rfl
  rw [some_one, some_two] at h1
  omega

/-- Explicit positive integer $n = 1$ satisfying $\mathrm{SOME}(n + 1) < \mathrm{SOME}(n)$. -/
theorem exists_pos_some_succ_lt : ∃ n : ℕ, 1 ≤ n ∧ some (n + 1) < some n :=
  ⟨1, le_rfl, by rw [some_two, some_one]; decide⟩

/-- Monotonicity of the even-index subsequence $n \mapsto \mathrm{SOME}(2n)$. -/
theorem monotone_some_even : Monotone (fun n : ℕ ↦ some (2 * n)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have h := some_sub_two_le_some (n := 2 * (n + 1)) (by omega)
  simpa only [show 2 * (n + 1) - 2 = 2 * n by omega] using h

/-- Monotonicity of the odd-index subsequence $n \mapsto \mathrm{SOME}(2n + 1)$. -/
theorem monotone_some_odd : Monotone (fun n : ℕ ↦ some (2 * n + 1)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have h := some_sub_two_le_some (n := 2 * (n + 1) + 1) (by omega)
  simpa only [show 2 * (n + 1) + 1 - 2 = 2 * n + 1 by omega] using h

/-- Monotonicity of $n \mapsto \mathrm{SOME}(2n - 1)$ on $\{n \in \mathbb{N} \mid 1 \le n\}$. -/
theorem monotoneOn_some_two_mul_sub_one :
    MonotoneOn (fun n : ℕ ↦ some (2 * n - 1)) (Set.Ici 1) := by
  intro a ha b hb hab
  dsimp only
  rw [Set.mem_Ici] at ha hb
  rw [show 2 * a - 1 = 2 * (a - 1) + 1 by omega,
    show 2 * b - 1 = 2 * (b - 1) + 1 by omega]
  exact monotone_some_odd (Nat.sub_le_sub_right hab 1)

/-- Strict positivity $\mathrm{SOME}(2k + 1) \ge 1$ for every $k \in \mathbb{N}$. -/
theorem some_odd_pos (k : ℕ) : 1 ≤ some (2 * k + 1) := by
  calc (1 : ℤ) = some (2 * 0 + 1) := by simp
    _ ≤ some (2 * k + 1) := monotone_some_odd (Nat.zero_le k)

/-- Nonnegativity $\mathrm{SOME}(n) \ge 0$ for all $n \in \mathbb{N}$. -/
theorem some_nonneg (n : ℕ) : 0 ≤ some n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · calc (0 : ℤ) = some (2 * 0) := by simp
      _ ≤ some (2 * k) := monotone_some_even (Nat.zero_le k)
  · exact zero_le_one.trans (some_odd_pos k)

/-- Across all ordinary partitions of $n$, the total sum of odd parts is greater than or equal to
the total sum of even parts. -/
theorem sum_evenPartSum_le_sum_oddPartSum (n : ℕ) :
    ∑ p : Nat.Partition n, evenPartSum p ≤ ∑ p : Nat.Partition n, oddPartSum p := by
  have h := some_nonneg n
  rw [some_eq_oddPartSum_sub_evenPartSum, sub_nonneg] at h
  exact Int.ofNat_le.mp h

/-! ### Section 4: Auxiliary Series `U(X)` and Step-`2` Monotonicity of `\overline{SOME}(n)` -/

/-- Auxiliary formal power series $U(X) = (\sum_{n \ge 0} \overline{\mathrm{SOME}}(n) X^n)
(X^2; X^2)_\infty \in \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def overpartitionAuxUSeries : ℤ⟦X⟧ :=
  overpartitionSomeSeries * PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)

/-- Definitional unfolding of `overpartitionAuxUSeries`. -/
theorem overpartitionAuxUSeries_def :
    overpartitionAuxUSeries =
      overpartitionSomeSeries *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) := by rfl

/-- Degree-zero coefficient $[X^0]\,U(X) = 0$. -/
@[simp] theorem coeff_overpartitionAuxUSeries_zero : overpartitionAuxUSeries.coeff 0 = 0 := by
  rw [overpartitionAuxUSeries_def, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    constantCoeff_overpartitionSomeSeries, zero_mul]

/-- Constant coefficient of `overpartitionAuxUSeries` equals `0`. -/
@[simp] theorem constantCoeff_overpartitionAuxUSeries :
    overpartitionAuxUSeries.constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_overpartitionAuxUSeries_zero]

/-- Generating-function relation $\sum_{n \ge 0} \overline{\mathrm{SOME}}(n) X^n =
U(X) \cdot P(X^2)$. -/
theorem overpartitionSomeSeries_eq_overpartitionAuxUSeries_mul :
    overpartitionSomeSeries =
      overpartitionAuxUSeries *
        PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries ℤ) := by
  rw [overpartitionAuxUSeries_def, mul_assoc, mul_comm
    (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)),
    expand_two_partitionSeries_mul_pentagonalSeries, mul_one]

/-- Product-sum factorization $U(X) = 2 (-X; X)_\infty^2 \sum_{m \ge 1} \frac{X^{2m - 1}}{(1 +
X^{2m - 1})^2}$. -/
theorem overpartitionAuxUSeries_eq_two_mul_distinctsSeries_sq_mul_oddSomeInnerSeries :
    overpartitionAuxUSeries =
      2 * Nat.Partition.distinctsSeries ℤ ^ 2 * oddSomeInnerSeries := by
  rw [overpartitionAuxUSeries_def,
    overpartitionSomeSeries_eq_two_mul_overpartitionSeries_mul_oddSomeInnerSeries,
    Nat.Partition.overpartitionSeries_eq_distinctsSeries_mul_partitionSeries,
    ← Nat.Partition.distinctsSeries_mul_pentagonalSeries]
  calc 2 * (Nat.Partition.distinctsSeries ℤ * Nat.Partition.partitionSeries ℤ) *
          oddSomeInnerSeries *
          (Nat.Partition.distinctsSeries ℤ * PowerSeries.pentagonalSeries ℤ)
      = 2 * Nat.Partition.distinctsSeries ℤ ^ 2 *
          (Nat.Partition.partitionSeries ℤ * PowerSeries.pentagonalSeries ℤ) *
          oddSomeInnerSeries := by ring
    _ = 2 * Nat.Partition.distinctsSeries ℤ ^ 2 * oddSomeInnerSeries := by
          rw [Nat.Partition.partitionSeries_mul_pentagonalSeries, mul_one]

private noncomputable def distinctsWithoutSeries (k : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun r ↦ (((Nat.Partition.distincts r).filter fun p ↦ k ∉ p.parts).card : ℤ)

private theorem coeff_distinctsWithoutSeries (k r : ℕ) :
    (distinctsWithoutSeries k).coeff r =
      (((Nat.Partition.distincts r).filter fun p ↦ k ∉ p.parts).card : ℤ) :=
  PowerSeries.coeff_mk r _

private theorem coeff_distinctsWithoutSeries_nonneg (k r : ℕ) :
    0 ≤ (distinctsWithoutSeries k).coeff r := by
  rw [coeff_distinctsWithoutSeries]; exact Nat.cast_nonneg _

private theorem one_add_X_pow_mul_distinctsWithoutSeries {k : ℕ} (hk : 1 ≤ k) :
    (1 + (PowerSeries.X : ℤ⟦X⟧) ^ k) * distinctsWithoutSeries k =
      Nat.Partition.distinctsSeries ℤ := by
  rw [add_mul, one_mul]; ext r
  rw [map_add, coeff_distinctsWithoutSeries, PowerSeries.coeff_X_pow_mul',
    Nat.Partition.coeff_distinctsSeries]
  by_cases hle : k ≤ r
  · rw [ite_eq_left hle, coeff_distinctsWithoutSeries, ← Nat.cast_add]
    congr 1
    rw [← Finset.card_filter_add_card_filter_not (s := Nat.Partition.distincts r)
      (p := fun p : Nat.Partition r ↦ k ∈ p.parts), add_comm]
    congr 1
    symm
    refine Finset.card_bij
      (fun p hp ↦ ⟨p.parts.erase k, fun {_} ha ↦ p.parts_pos (Multiset.mem_of_mem_erase ha), by
        have hs := congrArg Multiset.sum (Multiset.cons_erase (Finset.mem_filter.mp hp).2)
        simp only [Multiset.sum_cons, p.parts_sum] at hs; omega⟩)
      ?_ ?_ ?_
    · intro p hp
      obtain ⟨hd, hkp⟩ := Finset.mem_filter.mp hp
      have hnodup : p.parts.Nodup := by simpa [Nat.Partition.distincts] using hd
      have hnodup' : (k ::ₘ p.parts.erase k).Nodup := (Multiset.cons_erase hkp).symm ▸ hnodup
      obtain ⟨hnk, hnod_er⟩ := Multiset.nodup_cons.mp hnodup'
      simp [Nat.Partition.distincts, hnod_er, hnk]
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h1 := Multiset.cons_erase (Finset.mem_filter.mp hp₁).2
      have h2 := Multiset.cons_erase (Finset.mem_filter.mp hp₂).2
      have her : p₁.parts.erase k = p₂.parts.erase k := congrArg Nat.Partition.parts hEq
      exact Nat.Partition.ext (by rw [← h1, ← h2, her])
    · intro q hq
      obtain ⟨hqd, hnk⟩ := Finset.mem_filter.mp hq
      have hqn : q.parts.Nodup := by simpa [Nat.Partition.distincts] using hqd
      set p : Nat.Partition r := ⟨k ::ₘ q.parts,
        fun {_} ha ↦ (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ hk) q.parts_pos,
        by simp [q.parts_sum]; omega⟩
      exact ⟨p, by simp [p, Nat.Partition.distincts, Multiset.nodup_cons.mpr ⟨hnk, hqn⟩],
        Nat.Partition.ext (by simp [p])⟩
  · rw [ite_eq_right hle, add_zero]
    congr 2
    refine Finset.filter_eq_self.mpr fun p _ hkp ↦ hle ?_
    simpa [p.parts_sum] using Multiset.le_sum_of_mem hkp

private theorem distinctsSeries_sq_mul_invOneAddXPowSqTerm {k : ℕ} (hk : 1 ≤ k) :
    Nat.Partition.distinctsSeries ℤ ^ 2 * invOneAddXPowSqTerm k =
      PowerSeries.X ^ k * distinctsWithoutSeries k ^ 2 := by
  rw [← one_add_X_pow_mul_distinctsWithoutSeries hk]
  calc ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ k) * distinctsWithoutSeries k) ^ 2 * invOneAddXPowSqTerm k
      = distinctsWithoutSeries k ^ 2 *
          ((1 + PowerSeries.X ^ k) ^ 2 * invOneAddXPowSqTerm k) := by ring
    _ = PowerSeries.X ^ k * distinctsWithoutSeries k ^ 2 := by
          rw [one_add_X_pow_sq_mul_invOneAddXPowSqTerm (by omega : k ≠ 0)]; ring

private theorem coeff_oddSomeInnerSeries_eq_sum_range {j n : ℕ} (hjn : j ≤ n) :
    oddSomeInnerSeries.coeff j =
      (∑ m ∈ Finset.range n, invOneAddXPowSqTerm (2 * m + 1)).coeff j := by
  have hsum := hasSum_oddSomeInnerSeries
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff] at hsum
  have hvanish : ∀ m ∉ Finset.range n, (invOneAddXPowSqTerm (2 * m + 1)).coeff j = 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [coeff_invOneAddXPowSqTerm]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · have hnd : ¬ (2 * m + 1 ∣ j) :=
        Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0) (by omega)
      simp [hnd]
  rw [map_sum]
  exact (hsum j).unique (hasSum_sum_of_ne_finset_zero hvanish)

/-- Every coefficient of $U(X)$ is nonnegative: $[X^n]\,U(X) \ge 0$ for all $n \in \mathbb{N}$. -/
theorem coeff_overpartitionAuxUSeries_nonneg (n : ℕ) :
    0 ≤ overpartitionAuxUSeries.coeff n := by
  rw [overpartitionAuxUSeries_eq_two_mul_distinctsSeries_sq_mul_oddSomeInnerSeries]
  set F : ℤ⟦X⟧ := 2 * Nat.Partition.distinctsSeries ℤ ^ 2
  set S : ℤ⟦X⟧ := ∑ m ∈ Finset.range n, invOneAddXPowSqTerm (2 * m + 1)
  have htrunc : (F * oddSomeInnerSeries).coeff n = (F * S).coeff n := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij_le : ij.2 ≤ n := by have := Finset.mem_antidiagonal.mp hij; omega
    rw [coeff_oddSomeInnerSeries_eq_sum_range hij_le]
  rw [htrunc, Finset.mul_sum, map_sum]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  have hterm : F * invOneAddXPowSqTerm (2 * m + 1) =
      2 * (PowerSeries.X ^ (2 * m + 1) * distinctsWithoutSeries (2 * m + 1) ^ 2) := by
    calc 2 * Nat.Partition.distinctsSeries ℤ ^ 2 * invOneAddXPowSqTerm (2 * m + 1)
        = 2 * (Nat.Partition.distinctsSeries ℤ ^ 2 * invOneAddXPowSqTerm (2 * m + 1)) := by ring
      _ = 2 * (PowerSeries.X ^ (2 * m + 1) * distinctsWithoutSeries (2 * m + 1) ^ 2) := by
            rw [distinctsSeries_sq_mul_invOneAddXPowSqTerm (by omega : 1 ≤ 2 * m + 1)]
  rw [hterm, show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  refine mul_nonneg (by decide) ?_
  split_ifs with hle
  · rw [sq]
    exact coeff_mul_nonneg (coeff_distinctsWithoutSeries_nonneg (2 * m + 1))
      (coeff_distinctsWithoutSeries_nonneg (2 * m + 1)) _
  · exact le_rfl

/-- Lower bound $\overline{\mathrm{SOME}}(n) - \overline{\mathrm{SOME}}(n - 2) \ge [X^n]\,U(X)$
for every integer $n \ge 2$. -/
theorem coeff_overpartitionAuxUSeries_le_sub {n : ℕ} (hn : 2 ≤ n) :
    overpartitionAuxUSeries.coeff n ≤ overpartitionSome n - overpartitionSome (n - 2) := by
  have hle := coeff_le_one_sub_X_sq_mul_of_eq_mul_expand_partitionSeries
    overpartitionSomeSeries_eq_overpartitionAuxUSeries_mul coeff_overpartitionAuxUSeries_nonneg n
  rwa [coeff_one_sub_X_sq_mul overpartitionSomeSeries hn, coeff_overpartitionSomeSeries,
    coeff_overpartitionSomeSeries] at hle

/-- **Step-$2$ monotonicity of $\overline{\mathrm{SOME}}$**: for every integer $n \ge 2$,
$\overline{\mathrm{SOME}}(n - 2) \le \overline{\mathrm{SOME}}(n)$. -/
theorem overpartitionSome_sub_two_le_overpartitionSome {n : ℕ} (hn : 2 ≤ n) :
    overpartitionSome (n - 2) ≤ overpartitionSome n :=
  sub_nonneg.mp
    ((coeff_overpartitionAuxUSeries_nonneg n).trans (coeff_overpartitionAuxUSeries_le_sub hn))

/-! ### Section 5: Small Values, Step-`1` Witnesses & Parity Monotonicity for `\overline{SOME}` -/

/-- Exact evaluation $\overline{\mathrm{SOME}}(2) = 0$. -/
@[simp] theorem overpartitionSome_two : overpartitionSome 2 = 0 := by
  have h := congrArg (PowerSeries.coeff 2)
    overpartitionSomeSeries_eq_two_mul_overpartitionSeries_mul_oddSomeInnerSeries
  rw [coeff_overpartitionSomeSeries, mul_assoc,
    show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.Partition.coeff_overpartitionSeries, Nat.Partition.overpartitionCount_zero,
    Nat.Partition.overpartitionCount_one, Nat.Partition.overpartitionCount_two,
    coeff_oddSomeInnerSeries] at h
  exact h.trans (by decide)

/-- Exact evaluation $\overline{\mathrm{SOME}}(3) = 8$. -/
@[simp] theorem overpartitionSome_three : overpartitionSome 3 = 8 := by
  have h := congrArg (PowerSeries.coeff 3)
    overpartitionSomeSeries_eq_two_mul_overpartitionSeries_mul_oddSomeInnerSeries
  rw [coeff_overpartitionSomeSeries, mul_assoc,
    show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.Partition.coeff_overpartitionSeries, Nat.Partition.overpartitionCount_zero,
    Nat.Partition.overpartitionCount_one, Nat.Partition.overpartitionCount_two,
    Nat.Partition.overpartitionCount_three, coeff_oddSomeInnerSeries] at h
  exact h.trans (by decide)

/-- Counterexample to the literal universal reading $\forall n \ge 1,\ \neg
(\overline{\mathrm{SOME}}(n) \le \overline{\mathrm{SOME}}(n + 1))$: at $n = 2$,
$\overline{\mathrm{SOME}}(2) = 0 \le 8 = \overline{\mathrm{SOME}}(3)$. -/
theorem not_forall_pos_not_overpartitionSome_le_succ :
    ¬ ∀ n : ℕ, 1 ≤ n → ¬ (overpartitionSome n ≤ overpartitionSome (n + 1)) := by
  intro h
  exact h 2 (by omega) (by rw [overpartitionSome_two, overpartitionSome_three]; decide)

/-- Failure of universal step-$1$ monotonicity of $\overline{\mathrm{SOME}}$ on positive integers:
it is not the case that $\overline{\mathrm{SOME}}(n) \le \overline{\mathrm{SOME}}(n + 1)$ for all
$n \ge 1$. -/
theorem not_forall_pos_overpartitionSome_le_succ :
    ¬ ∀ n : ℕ, 1 ≤ n → overpartitionSome n ≤ overpartitionSome (n + 1) := by
  intro h
  have h1 := h 1 le_rfl
  rw [overpartitionSome_one, overpartitionSome_two] at h1
  omega

/-- Explicit positive integer $n = 1$ satisfying $\overline{\mathrm{SOME}}(n + 1) <
\overline{\mathrm{SOME}}(n)$. -/
theorem exists_pos_overpartitionSome_succ_lt :
    ∃ n : ℕ, 1 ≤ n ∧ overpartitionSome (n + 1) < overpartitionSome n :=
  ⟨1, le_rfl, by rw [overpartitionSome_two, overpartitionSome_one]; decide⟩

/-- Monotonicity of the even-index subsequence $n \mapsto \overline{\mathrm{SOME}}(2n)$. -/
theorem monotone_overpartitionSome_even :
    Monotone (fun n : ℕ ↦ overpartitionSome (2 * n)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have h := overpartitionSome_sub_two_le_overpartitionSome (n := 2 * (n + 1)) (by omega)
  simpa only [show 2 * (n + 1) - 2 = 2 * n by omega] using h

/-- Monotonicity of the odd-index subsequence $n \mapsto \overline{\mathrm{SOME}}(2n + 1)$. -/
theorem monotone_overpartitionSome_odd :
    Monotone (fun n : ℕ ↦ overpartitionSome (2 * n + 1)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have h := overpartitionSome_sub_two_le_overpartitionSome (n := 2 * (n + 1) + 1) (by omega)
  simpa only [show 2 * (n + 1) + 1 - 2 = 2 * n + 1 by omega] using h

/-- Monotonicity of $n \mapsto \overline{\mathrm{SOME}}(2n - 1)$ on
$\{n \in \mathbb{N} \mid 1 \le n\}$. -/
theorem monotoneOn_overpartitionSome_two_mul_sub_one :
    MonotoneOn (fun n : ℕ ↦ overpartitionSome (2 * n - 1)) (Set.Ici 1) := by
  intro a ha b hb hab
  dsimp only
  rw [Set.mem_Ici] at ha hb
  rw [show 2 * a - 1 = 2 * (a - 1) + 1 by omega,
    show 2 * b - 1 = 2 * (b - 1) + 1 by omega]
  exact monotone_overpartitionSome_odd (Nat.sub_le_sub_right hab 1)

/-- Lower bound $\overline{\mathrm{SOME}}(2k + 1) \ge 2$ for every $k \in \mathbb{N}$. -/
theorem overpartitionSome_odd_pos (k : ℕ) : 2 ≤ overpartitionSome (2 * k + 1) := by
  calc (2 : ℤ) = overpartitionSome (2 * 0 + 1) := by simp
    _ ≤ overpartitionSome (2 * k + 1) := monotone_overpartitionSome_odd (Nat.zero_le k)

/-- Nonnegativity $\overline{\mathrm{SOME}}(n) \ge 0$ for all $n \in \mathbb{N}$. -/
theorem overpartitionSome_nonneg (n : ℕ) : 0 ≤ overpartitionSome n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · calc (0 : ℤ) = overpartitionSome (2 * 0) := by simp
      _ ≤ overpartitionSome (2 * k) := monotone_overpartitionSome_even (Nat.zero_le k)
  · exact (by decide : (0 : ℤ) ≤ 2).trans (overpartitionSome_odd_pos k)

/-- Across all overpartitions of $n$, the total sum of odd parts is greater than or equal to the
total sum of even parts. -/
theorem sum_overpartitions_evenPartSum_le_oddPartSum (n : ℕ) :
    ∑ x ∈ Nat.Partition.overpartitions n, evenPartSum x.1 ≤
      ∑ x ∈ Nat.Partition.overpartitions n, oddPartSum x.1 := by
  have h := overpartitionSome_nonneg n
  rw [overpartitionSome_eq_oddPartSum_sub_evenPartSum, sub_nonneg] at h
  exact Int.ofNat_le.mp h

end Papers.arxiv_2606_31264
