module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Jiao, Miaomiao Ren, "The finite basis
   problem for matrix semirings $\mathbf{M}_n(S_7)$", arXiv:2607.09677,
   https://arxiv.org/abs/2607.09677v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09677.Defs
public import Papers.arxiv_2607_09677.MatrixS7NonfinitelyBased

/-!
# Multiplicative Reduct and $5$-Nilpotency of $\mathbf{M}'_n(S_7)$ (Section 5)

Formalizes all results of Section 5 of Jun Jiao and Miaomiao Ren,
*"The finite basis problem for matrix semirings $\mathbf{M}_n(S_7)$"* (`arXiv:2607.09677`),
under standard Lean axioms:

- the multiplicative zero element `[\infty]_n` in `\mathbf{M}'_n(S_7)` (`inftyMatMPrime`);
- Proposition 5.1 (`\label{pro26041302}`, `prop5_1`): propagation of `\infty` entries across
  rows of `AB` and columns of `BA`;
- Corollary 5.2 (`\label{coro26060350}`, `corollary5_2`): sufficient conditions for
  `AB = [\infty]_n` and `BA = [\infty]_n`;
- Corollary 5.3 (`\label{cor3.8}`, `corollary5_3`): characterization of multiplicative annihilators
  of `\mathbf{M}_n(S_7)`;
- Corollary 5.4 (`\label{lem3}`, `corollary5_4`): characterization of matrix pairs with an
  all-`a` row in both `AB` and `BA`;
- Proposition 5.5 (`\label{prop3.8}`, `prop5_5`): every row and column of `A^2` for
  `A \in \mathbf{M}'_n(S_7)` contains `\infty`;
- Corollary 5.6 (`corollary5_6`): classification of idempotents in `\mathbf{M}_n(S_7)` as
  `[1]_n` and `[\infty]_n`;
- Corollary 5.7 (`\label{cor3.9}`, `corollary5_7`): the multiplicative reduct of
  `\mathbf{M}'_n(S_7)` is a nil-semigroup of index `3` (`A^3 = [\infty]_n`, `A^2 \neq [\infty]_n`);
- Proposition 5.8 (`prop5_8`): the multiplicative reduct of `\mathbf{M}'_n(S_7)` is
  `5`-nilpotent (`ABCDE = [\infty]_n`) and not `4`-nilpotent (`ABCD \neq [\infty]_n`).
-/

public section

open scoped AddIdempMatrix

namespace Papers.arxiv_2607_09677

/-! ### Multiplicative Zero Element of $\mathbf{M}'_n(S_7)$ -/

section MPrimeZero

/-- The multiplicative zero element `[\infty]_n` of `\mathbf{M}'_n(S_7)` (`n ≠ 0`). -/
@[expose] def inftyMatMPrime (n : ℕ) [NeZero n] : MPrime n :=
  ⟨inftyMat n, fun h ↦ S7.noConfusion (congrFun (congrFun h 0) 0)⟩

/-- Definitional equality for `inftyMatMPrime`. -/
theorem inftyMatMPrime_def (n : ℕ) [NeZero n] :
    inftyMatMPrime n = ⟨inftyMat n, fun h ↦ S7.noConfusion (congrFun (congrFun h 0) 0)⟩ :=
  rfl

/-- Underlying matrix of `inftyMatMPrime n` is `inftyMat n`. -/
@[simp] theorem coe_inftyMatMPrime (n : ℕ) [NeZero n] :
    ((inftyMatMPrime n : MPrime n) : Matrix (Fin n) (Fin n) S7) = inftyMat n :=
  rfl

/-- `inftyMatMPrime n` is the right multiplicative zero of `\mathbf{M}'_n(S_7)`. -/
@[simp] theorem mul_inftyMatMPrime (n : ℕ) [NeZero n] (A : MPrime n) :
    A * inftyMatMPrime n = inftyMatMPrime n := by
  ext1
  rw [AddIdempSemiring.coe_substructure_mul, coe_inftyMatMPrime]
  exact mul_inftyMat n A.1

/-- `inftyMatMPrime n` is the left multiplicative zero of `\mathbf{M}'_n(S_7)`. -/
@[simp] theorem inftyMatMPrime_mul (n : ℕ) [NeZero n] (A : MPrime n) :
    inftyMatMPrime n * A = inftyMatMPrime n := by
  ext1
  rw [AddIdempSemiring.coe_substructure_mul, coe_inftyMatMPrime]
  exact inftyMat_mul n A.1

/-- `inftyMatMPrime n` is the right additive maximum of `\mathbf{M}'_n(S_7)`. -/
@[simp] theorem add_inftyMatMPrime (n : ℕ) [NeZero n] (A : MPrime n) :
    A + inftyMatMPrime n = inftyMatMPrime n := by
  ext1
  rw [AddIdempSemiring.coe_substructure_add, coe_inftyMatMPrime]
  exact add_inftyMat n A.1

/-- `inftyMatMPrime n` is the left additive maximum of `\mathbf{M}'_n(S_7)`. -/
@[simp] theorem inftyMatMPrime_add (n : ℕ) [NeZero n] (A : MPrime n) :
    inftyMatMPrime n + A = inftyMatMPrime n := by
  ext1
  rw [AddIdempSemiring.coe_substructure_add, coe_inftyMatMPrime]
  exact inftyMat_add n A.1

end MPrimeZero

/-! ### Propagation of $\infty$, Annihilators, and Constant Pairs (Propositions 5.1–5.4) -/

section AnnihilatorsAndConstantPairs

/-- **Proposition 5.1 (1)**: If `A i j = \infty`, then every entry in
row `i` of `A * B` is `\infty`. -/
theorem row_mul_eq_infty_of_apply_eq_infty {n : ℕ} [NeZero n]
    {A B : Matrix (Fin n) (Fin n) S7} {i j : Fin n} (hij : A i j = S7.infty) (s : Fin n) :
    (A * B) i s = S7.infty := by
  rw [AddIdempSemiring.matrix_mul_apply]
  refine AddIdempSemiring.natLE_antisymm
    ((AddIdempSemiring.finsetSum_natLE_iff Finset.univ_nonempty _).mpr fun _ _ ↦
      AddIdempSemiring.natLE_iff.mpr (S7.add_infty _)) ?_
  have hle := AddIdempSemiring.natLE_finsetSum Finset.univ_nonempty
    (fun k ↦ A i k * B k s) (Finset.mem_univ j)
  rwa [hij, S7.infty_mul] at hle

/-- **Proposition 5.1 (2)**: If `A i j = \infty`, then every entry in
column `j` of `B * A` is `\infty`. -/
theorem col_mul_eq_infty_of_apply_eq_infty {n : ℕ} [NeZero n]
    {A B : Matrix (Fin n) (Fin n) S7} {i j : Fin n} (hij : A i j = S7.infty) (s : Fin n) :
    (B * A) s j = S7.infty := by
  rw [AddIdempSemiring.matrix_mul_apply]
  refine AddIdempSemiring.natLE_antisymm
    ((AddIdempSemiring.finsetSum_natLE_iff Finset.univ_nonempty _).mpr fun _ _ ↦
      AddIdempSemiring.natLE_iff.mpr (S7.add_infty _)) ?_
  have hle := AddIdempSemiring.natLE_finsetSum Finset.univ_nonempty
    (fun k ↦ B s k * A k j) (Finset.mem_univ i)
  rwa [hij, S7.mul_infty] at hle

/-- **Proposition 5.1**: For `n ≥ 2`, if `A i j = \infty`, then for every
`B : Matrix (Fin n) (Fin n) S7` and `s : Fin n`, `(A * B) i s = \infty` and
`(B * A) s j = \infty`. -/
theorem prop5_1 {n : ℕ} [NeZero n] (_hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) S7} {i j : Fin n} (hij : A i j = S7.infty)
    (B : Matrix (Fin n) (Fin n) S7) (s : Fin n) :
    (A * B) i s = S7.infty ∧ (B * A) s j = S7.infty :=
  ⟨row_mul_eq_infty_of_apply_eq_infty hij s, col_mul_eq_infty_of_apply_eq_infty hij s⟩

/-- **Corollary 5.2 (1)**: If every row of `A` contains `\infty`, then
`A * B = [\infty]_n` for every `B`. -/
theorem mul_eq_inftyMat_of_forall_row_exists_infty {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) S7} (hrow : ∀ i : Fin n, ∃ j : Fin n, A i j = S7.infty)
    (B : Matrix (Fin n) (Fin n) S7) :
    A * B = inftyMat n := by
  ext i s
  obtain ⟨j, hij⟩ := hrow i
  exact row_mul_eq_infty_of_apply_eq_infty hij s

/-- **Corollary 5.2 (2)**: If every column of `A` contains `\infty`,
then `B * A = [\infty]_n` for every `B`. -/
theorem mul_eq_inftyMat_of_forall_col_exists_infty {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) S7} (hcol : ∀ j : Fin n, ∃ i : Fin n, A i j = S7.infty)
    (B : Matrix (Fin n) (Fin n) S7) :
    B * A = inftyMat n := by
  ext s j
  obtain ⟨i, hij⟩ := hcol j
  exact col_mul_eq_infty_of_apply_eq_infty hij s

/-- **Corollary 5.2**: For `n ≥ 2` and `A : Matrix (Fin n) (Fin n) S7`,
every row containing `\infty` implies `∀ B, A * B = [\infty]_n`, and every column containing
`\infty` implies `∀ B, B * A = [\infty]_n`. -/
theorem corollary5_2 {n : ℕ} [NeZero n] (_hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) S7) :
    ((∀ i : Fin n, ∃ j : Fin n, A i j = S7.infty) → ∀ B, A * B = inftyMat n) ∧
    ((∀ j : Fin n, ∃ i : Fin n, A i j = S7.infty) → ∀ B, B * A = inftyMat n) :=
  ⟨mul_eq_inftyMat_of_forall_row_exists_infty, mul_eq_inftyMat_of_forall_col_exists_infty⟩

/-- **Corollary 5.3**: For `n ≥ 2` and `A : Matrix (Fin n) (Fin n) S7`,
`A * B = [\infty]_n` and `B * A = [\infty]_n` for all `B` if and only if every row and column of
`A` contains an entry equal to `\infty`. -/
theorem corollary5_3 {n : ℕ} [NeZero n] (_hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) S7) :
    (∀ B : Matrix (Fin n) (Fin n) S7, A * B = inftyMat n ∧ B * A = inftyMat n) ↔
      (∀ i : Fin n, ∃ j : Fin n, A i j = S7.infty) ∧
      (∀ j : Fin n, ∃ i : Fin n, A i j = S7.infty) := by
  constructor
  · intro hann
    refine ⟨?_, ?_⟩
    · by_contra hrow
      push Not at hrow
      obtain ⟨i, hi⟩ := hrow
      let B : Matrix (Fin n) (Fin n) S7 :=
        Matrix.of fun k l ↦ if l = 0 then (if A i k = S7.a then S7.one else S7.a) else S7.infty
      have hABi0 : (A * B) i 0 = S7.a := by
        rw [AddIdempSemiring.matrix_mul_apply, S7.finsetSum_eq_a_iff Finset.univ_nonempty]
        intro k _
        have hne := hi k
        simp only [Matrix.of_apply, ↓reduceIte, B]
        cases hval : A i k <;> simp_all
      have hinf := congrFun (congrFun (hann B).1 i) 0
      simp only [hABi0, constMatS7_apply] at hinf
      cases hinf
    · by_contra hcol
      push Not at hcol
      obtain ⟨j, hj⟩ := hcol
      let B : Matrix (Fin n) (Fin n) S7 :=
        Matrix.of fun l k ↦ if l = 0 then (if A k j = S7.a then S7.one else S7.a) else S7.infty
      have hBA0j : (B * A) 0 j = S7.a := by
        rw [AddIdempSemiring.matrix_mul_apply, S7.finsetSum_eq_a_iff Finset.univ_nonempty]
        intro k _
        have hne := hj k
        simp only [Matrix.of_apply, ↓reduceIte, B]
        cases hval : A k j <;> simp_all
      have hinf := congrFun (congrFun (hann B).2 0) j
      simp only [hBA0j, constMatS7_apply] at hinf
      cases hinf
  · rintro ⟨hrow, hcol⟩ B
    exact ⟨mul_eq_inftyMat_of_forall_row_exists_infty hrow B,
      mul_eq_inftyMat_of_forall_col_exists_infty hcol B⟩

/-- **Corollary 5.4**: For `n ≥ 2` and `A, B : Matrix (Fin n) (Fin n) S7`, if
there exists `i` such that `(AB)_{ij} = (BA)_{ij} = a` for all `j`, then either `A = [1]_n` and
`B = [a]_n`, or `A = [a]_n` and `B = [1]_n`. -/
theorem corollary5_4 {n : ℕ} [NeZero n] (_hn : 2 ≤ n)
    {A B : Matrix (Fin n) (Fin n) S7}
    (h : ∃ i : Fin n, ∀ j : Fin n, (A * B) i j = S7.a ∧ (B * A) i j = S7.a) :
    (A = oneMat n ∧ B = aMat n) ∨ (A = aMat n ∧ B = oneMat n) := by
  obtain ⟨i, hi⟩ := h
  have hAB_entry : ∀ j k : Fin n, A i k * B k j = S7.a := by
    intro j k
    have hj := (matrix_mul_apply_eq_a_iff A B i j).mp (hi j).1 k
    rcases hj with ⟨h1, ha⟩ | ⟨ha, h1⟩ <;> simp [h1, ha]
  have hBA_entry : ∀ j k : Fin n, B i k * A k j = S7.a := by
    intro j k
    have hj := (matrix_mul_apply_eq_a_iff B A i j).mp (hi j).2 k
    rcases hj with ⟨h1, ha⟩ | ⟨ha, h1⟩ <;> simp [h1, ha]
  have hB_row : ∀ k j : Fin n, B k j = B k 0 := by
    intro k j
    have heq : A i k * B k j = A i k * B k 0 := (hAB_entry j k).trans (hAB_entry 0 k).symm
    exact S7.mul_left_cancel_of_ne_infty heq (by rw [hAB_entry j k]; decide)
  have hA_row : ∀ k j : Fin n, A k j = A k 0 := by
    intro k j
    have heq : B i k * A k j = B i k * A k 0 := (hBA_entry j k).trans (hBA_entry 0 k).symm
    exact S7.mul_left_cancel_of_ne_infty heq (by rw [hBA_entry j k]; decide)
  have hB_diag : ∀ l : Fin n, B l l = B i i := by
    intro l
    have heq : A i l * B l l = A i l * B i i := by
      rw [hAB_entry l l, S7.instCommSemigroup.mul_comm, hBA_entry l i]
    exact S7.mul_left_cancel_of_ne_infty heq (by rw [hAB_entry l l]; decide)
  have hA_diag : ∀ l : Fin n, A l l = A i i := by
    intro l
    have heq : B i l * A l l = B i l * A i i := by
      rw [hBA_entry l l, S7.instCommSemigroup.mul_comm, hAB_entry l i]
    exact S7.mul_left_cancel_of_ne_infty heq (by rw [hBA_entry l l]; decide)
  have hB_const : B = constMatS7 n (B i i) := by
    ext k j
    rw [constMatS7_apply, hB_row k j, ← hB_row k k, hB_diag k]
  have hA_const : A = constMatS7 n (A i i) := by
    ext k j
    rw [constMatS7_apply, hA_row k j, ← hA_row k k, hA_diag k]
  have hii : A i i * B i i = S7.a := hAB_entry i i
  rcases S7.mul_eq_a_iff.mp hii with ⟨hA1, hBa⟩ | ⟨hAa, hB1⟩
  · left
    exact ⟨by rw [hA_const, hA1], by rw [hB_const, hBa]⟩
  · right
    exact ⟨by rw [hA_const, hAa], by rw [hB_const, hB1]⟩

end AnnihilatorsAndConstantPairs

/-! ### Square, Idempotents, and Nilpotency Index of $\mathbf{M}'_n(S_7)$ (5.5–5.8) -/

section NilpotencyIndex

private lemma sq_diag_ne_a {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) S7) (i : Fin n) :
    (A * A) i i ≠ S7.a := by
  intro ha
  rcases (matrix_mul_apply_eq_a_iff A A i i).mp ha i with ⟨h1, ha'⟩ | ⟨ha', h1⟩
  · rw [h1] at ha'; cases ha'
  · rw [h1] at ha'; cases ha'

/-- **Proposition 5.5**: For `n ≥ 2` and `A : MPrime n`, every row and
column of `A^2` contains at least one entry equal to `\infty`. -/
theorem prop5_5 {n : ℕ} [NeZero n] (_hn : 2 ≤ n) (A : MPrime n) :
    (∀ i : Fin n, ∃ j : Fin n, (A.1 * A.1) i j = S7.infty) ∧
    (∀ j : Fin n, ∃ i : Fin n, (A.1 * A.1) i j = S7.infty) := by
  have hrow_or_col : ∀ i : Fin n,
      (∃ j : Fin n, (A.1 * A.1) i j = S7.infty) ∧
      (∃ j : Fin n, (A.1 * A.1) j i = S7.infty) := by
    intro i
    by_cases hdiag : (A.1 * A.1) i i = S7.infty
    · exact ⟨⟨i, hdiag⟩, ⟨i, hdiag⟩⟩
    · have hdiag_one : (A.1 * A.1) i i = S7.one := by
        have hna := sq_diag_ne_a A.1 i
        cases hval : (A.1 * A.1) i i <;> simp_all
      have hrc : ∀ k : Fin n, A.1 i k = S7.one ∧ A.1 k i = S7.one :=
        (matrix_mul_apply_eq_one_iff A.1 A.1 i i).mp hdiag_one
      refine ⟨?_, ?_⟩
      · by_contra hno_inf
        push Not at hno_inf
        have hrow1 : ∀ j : Fin n, (A.1 * A.1) i j = S7.one := by
          intro j
          have hle := AddIdempSemiring.natLE_finsetSum Finset.univ_nonempty
            (fun k ↦ A.1 i k * A.1 k j) (Finset.mem_univ i)
          rw [← AddIdempSemiring.matrix_mul_apply, (hrc i).1, (hrc j).1, S7.one_mul,
            AddIdempSemiring.natLE_iff] at hle
          have hni := hno_inf j
          cases hval : (A.1 * A.1) i j <;> simp_all
        exact A.2 (eq_oneMat_right_of_forall_col_exists_one
          (rfl : A.1 * A.1 = A.1 * A.1) fun j ↦ ⟨i, hrow1 j⟩)
      · by_contra hno_inf
        push Not at hno_inf
        have hcol1 : ∀ j : Fin n, (A.1 * A.1) j i = S7.one := by
          intro j
          have hle := AddIdempSemiring.natLE_finsetSum Finset.univ_nonempty
            (fun k ↦ A.1 j k * A.1 k i) (Finset.mem_univ i)
          rw [← AddIdempSemiring.matrix_mul_apply, (hrc j).2, (hrc i).2, S7.one_mul,
            AddIdempSemiring.natLE_iff] at hle
          have hni := hno_inf j
          cases hval : (A.1 * A.1) j i <;> simp_all
        exact A.2 (eq_oneMat_left_of_forall_row_exists_one
          (rfl : A.1 * A.1 = A.1 * A.1) fun j ↦ ⟨i, hcol1 j⟩)
  exact ⟨fun i ↦ (hrow_or_col i).1, fun j ↦ (hrow_or_col j).2⟩

/-- **Corollary 5.6**: For `n ≥ 2`, `[1]_n` and `[\infty]_n` are the only idempotent matrices in
`\mathbf{M}_n(S_7)`. -/
theorem corollary5_6 {n : ℕ} [NeZero n] (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) S7) :
    A * A = A ↔ A = oneMat n ∨ A = inftyMat n := by
  constructor
  · intro hidemp
    by_cases h1 : A = oneMat n
    · exact Or.inl h1
    · right
      have hrows := (prop5_5 hn ⟨A, h1⟩).1
      rw [hidemp] at hrows
      rw [← hidemp]
      exact mul_eq_inftyMat_of_forall_row_exists_infty hrows A
  · rintro (rfl | rfl)
    · ext i j
      simp [S7.finsetSum_eq_one_iff Finset.univ_nonempty]
    · exact mul_inftyMat n (inftyMat n)

/-- **Corollary 5.7**: For `n ≥ 2`, the multiplicative reduct of
`\mathbf{M}'_n(S_7)` is a nil-semigroup: `A^3 = [\infty]_n` for every `A \in \mathbf{M}'_n(S_7)`,
while `A^2 ≠ [\infty]_n` for some `A \in \mathbf{M}'_n(S_7)`. -/
theorem corollary5_7 {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (∀ A : MPrime n, A * A * A = inftyMatMPrime n) ∧
    (∃ A : MPrime n, A * A ≠ inftyMatMPrime n) := by
  refine ⟨fun A ↦ ?_, ?_⟩
  · ext1
    rw [AddIdempSemiring.coe_substructure_mul, AddIdempSemiring.coe_substructure_mul,
      coe_inftyMatMPrime]
    exact mul_eq_inftyMat_of_forall_row_exists_infty (prop5_5 hn A).1 A.1
  · let W : Matrix (Fin n) (Fin n) S7 :=
      Matrix.of fun i j ↦ if i.1 = n - 1 ∧ j.1 = n - 1 then S7.a else S7.one
    have hW_ne_one : W ≠ oneMat n := by
      intro h
      have hlast := congrFun (congrFun h ⟨n - 1, by omega⟩) ⟨n - 1, by omega⟩
      simp only [Matrix.of_apply, and_self, ↓reduceIte, constMatS7_apply, W] at hlast
      cases hlast
    refine ⟨⟨W, hW_ne_one⟩, fun hsq ↦ ?_⟩
    have h00_one : (W * W) 0 0 = S7.one := by
      rw [matrix_mul_apply_eq_one_iff]
      intro k
      simp only [Matrix.of_apply, Fin.val_zero, W]
      have h0 : ¬ (0 = n - 1 ∧ k.1 = n - 1) := by omega
      have h1 : ¬ (k.1 = n - 1 ∧ 0 = n - 1) := by omega
      simp [h0, h1]
    have h00 := congrFun (congrFun (congrArg Subtype.val hsq) 0) 0
    simp only [AddIdempSemiring.coe_substructure_mul, coe_inftyMatMPrime, h00_one,
      constMatS7_apply] at h00
    cases h00

private lemma five_prod_entry_eq_infty {n : ℕ} [NeZero n] (A B C D E : MPrime n) (i j : Fin n) :
    (A.1 * B.1 * C.1 * D.1 * E.1) i j = S7.infty := by
  have hABC_ne_one : ∀ k : Fin n, (A.1 * B.1 * C.1) i k ≠ S7.one := fun k h1 ↦
    B.2 (eq_oneMat_middle_of_mul_mul_apply_eq_one h1)
  have hne_one : (A.1 * B.1 * C.1 * D.1 * E.1) i j ≠ S7.one := by
    intro h1
    have h1' : ((A.1 * B.1) * C.1 * (D.1 * E.1)) i j = S7.one := by
      simpa only [mul_assoc] using h1
    exact C.2 (eq_oneMat_middle_of_mul_mul_apply_eq_one h1')
  have hne_a : (A.1 * B.1 * C.1 * D.1 * E.1) i j ≠ S7.a := by
    intro ha
    have ha' : ((A.1 * B.1 * C.1) * (D.1 * E.1)) i j = S7.a := by
      simpa only [mul_assoc] using ha
    have hDE : ∀ k : Fin n, (D.1 * E.1) k j = S7.one := by
      intro k
      rcases (matrix_mul_apply_eq_a_iff (A.1 * B.1 * C.1) (D.1 * E.1) i j).mp ha' k with
        ⟨h1, _⟩ | ⟨_, h1⟩
      · exact (hABC_ne_one k h1).elim
      · exact h1
    exact D.2 (eq_oneMat_left_of_forall_row_exists_one
      (rfl : D.1 * E.1 = D.1 * E.1) fun k ↦ ⟨j, hDE k⟩)
  cases hval : (A.1 * B.1 * C.1 * D.1 * E.1) i j <;> simp_all

/-- **Proposition 5.8**: For `n ≥ 2`, the multiplicative reduct of `\mathbf{M}'_n(S_7)` is
`5`-nilpotent (`ABCDE = [\infty]_n` for all `A, B, C, D, E \in \mathbf{M}'_n(S_7)`), but is not
`4`-nilpotent (`ABCD ≠ [\infty]_n` for some `A, B, C, D \in \mathbf{M}'_n(S_7)`). -/
theorem prop5_8 {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (∀ A B C D E : MPrime n, A * B * C * D * E = inftyMatMPrime n) ∧
    (∃ A B C D : MPrime n, A * B * C * D ≠ inftyMatMPrime n) := by
  refine ⟨fun A B C D E ↦ ?_, ?_⟩
  · ext1
    simp only [AddIdempSemiring.coe_substructure_mul, coe_inftyMatMPrime]
    exact Matrix.ext fun i j ↦ five_prod_entry_eq_infty A B C D E i j
  · let WA : Matrix (Fin n) (Fin n) S7 :=
      Matrix.of fun i _ ↦ if i = 0 then S7.one else S7.infty
    let WB : Matrix (Fin n) (Fin n) S7 :=
      Matrix.of fun _ j ↦ if j = 0 then S7.one else S7.a
    let WC : Matrix (Fin n) (Fin n) S7 :=
      Matrix.of fun i _ ↦ if i = 0 then S7.a else S7.one
    let idx1 : Fin n := ⟨1, hn⟩
    have hidx1 : idx1 ≠ 0 := fun h ↦ absurd (congrArg Fin.val h) (by simp [idx1])
    have hWA : WA ≠ oneMat n := fun h ↦ by
      have h10 := congrFun (congrFun h idx1) 0
      simp only [Matrix.of_apply, hidx1, ↓reduceIte, constMatS7_apply, WA] at h10
      cases h10
    have hWB : WB ≠ oneMat n := fun h ↦ by
      have h01 := congrFun (congrFun h 0) idx1
      simp only [Matrix.of_apply, hidx1, ↓reduceIte, constMatS7_apply, WB] at h01
      cases h01
    have hWC : WC ≠ oneMat n := fun h ↦ by
      have h00 := congrFun (congrFun h 0) 0
      simp only [Matrix.of_apply, ↓reduceIte, constMatS7_apply, WC] at h00
      cases h00
    refine ⟨⟨WA, hWA⟩, ⟨WB, hWB⟩, ⟨WC, hWC⟩, ⟨WB, hWB⟩, fun h4 ↦ ?_⟩
    have hAB0 : (WA * WB) 0 0 = S7.one := by
      rw [matrix_mul_apply_eq_one_iff]
      intro k
      simp [WA, WB]
    have hABpos : ∀ k : Fin n, k ≠ 0 → (WA * WB) 0 k = S7.a := by
      intro k hk
      rw [matrix_mul_apply_eq_a_iff]
      intro l
      left
      simp [WA, WB, hk]
    have hCD0 : (WC * WB) 0 0 = S7.a := by
      rw [matrix_mul_apply_eq_a_iff]
      intro l
      right
      simp [WC, WB]
    have hCDpos : ∀ k : Fin n, k ≠ 0 → (WC * WB) k 0 = S7.one := by
      intro k hk
      rw [matrix_mul_apply_eq_one_iff]
      intro l
      simp [WC, WB, hk]
    have hABCD00 : (WA * WB * WC * WB) 0 0 = S7.a := by
      have hassoc : WA * WB * WC * WB = (WA * WB) * (WC * WB) := by
        simp only [mul_assoc]
      rw [hassoc, matrix_mul_apply_eq_a_iff]
      intro k
      by_cases hk : k = 0
      · subst hk
        left
        exact ⟨hAB0, hCD0⟩
      · right
        exact ⟨hABpos k hk, hCDpos k hk⟩
    have h00 := congrFun (congrFun (congrArg Subtype.val h4) 0) 0
    simp only [AddIdempSemiring.coe_substructure_mul, coe_inftyMatMPrime, hABCD00,
      constMatS7_apply] at h00
    cases h00

end NilpotencyIndex

end Papers.arxiv_2607_09677
