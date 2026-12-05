module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Disorder transfer for the
   critical SK overlap law", arXiv:2609.14273, https://arxiv.org/abs/2609.14273. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14273.ReplicaDerivatives

/-!
# Multilinear Walsh Reduction and Unordered Edge Overlap Identities

Formalizes the algebraic and replica-independence ingredients of Section 3 of Pei
(`arXiv:2609.14273`): the multilinear reduction of $P_{r,4}(b)$ after substituting $b_\ell^2 =
1$, the unordered edge sum identity
$\sum_{i < j} \prod_{\ell \in B} (\sigma_i^\ell \sigma_j^\ell) = (N^2 R_B^2 - N)/2$, and the
replica-independence inequality
$\langle R_B^2 \rangle \le \langle R_{12}^2 \rangle$ for $|B| \in \{2, 4\}$.

## Main declarations

* `Papers.arxiv_2609_14273.exists_fourth_poly_coeffs`: multilinear Walsh decomposition of
  $P_{r,4}(b)$ over subsets $B \subseteq \{0, \ldots, r + 3\}$ with $|B| \in \{2, 4\}$,
  $\sum_B c_B = 0$, and $\sum_B |c_B| \le D_{r,4}$.
* `Papers.arxiv_2609_14273.sum_edge_prod_eq`: exact unordered edge sum identity.
* `Papers.arxiv_2609_14273.replicaExpect_subsetOverlapSq_le`: replica-independence bound
  $\langle R_B^2 \rangle_J \le \langle R_{12}^2 \rangle_J$ for $|B| \in \{2, 4\}$.

## Source correspondence

* `sk-note.tex`:
  - `\label{eq:coefficients}` (lines 313--325): `exists_fourth_poly_coeffs`.
  - `\label{eq:unordered}` (lines 326--338): `sum_edge_prod_eq`,
    `replicaExpect_subsetOverlapSq_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_14273

private def mlEval {M : ℕ} (c : Finset (Fin M) → ℝ) (x : Fin M → ℝ) : ℝ :=
  ∑ B : Finset (Fin M), c B * ∏ ℓ ∈ B, x ℓ

private def mlMul {M : ℕ} (c₁ c₂ : Finset (Fin M) → ℝ) (B : Finset (Fin M)) : ℝ :=
  ∑ S : Finset (Fin M), ∑ T : Finset (Fin M), if symmDiff S T = B then c₁ S * c₂ T else 0

private theorem prod_symmDiff_of_sq_eq_one {M : ℕ} {x : Fin M → ℝ} (hx : ∀ ℓ, x ℓ ^ 2 = 1)
    (S T : Finset (Fin M)) :
    (∏ ℓ ∈ S, x ℓ) * (∏ ℓ ∈ T, x ℓ) = ∏ ℓ ∈ symmDiff S T, x ℓ := by
  have hS : ∏ ℓ ∈ S, x ℓ = (∏ ℓ ∈ S \ T, x ℓ) * (∏ ℓ ∈ S ∩ T, x ℓ) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have hT : ∏ ℓ ∈ T, x ℓ = (∏ ℓ ∈ T \ S, x ℓ) * (∏ ℓ ∈ S ∩ T, x ℓ) := by
    rw [Finset.inter_comm S T, ← Finset.prod_union (Finset.disjoint_sdiff_inter T S),
      Finset.sdiff_union_inter]
  have hinter : (∏ ℓ ∈ S ∩ T, x ℓ) * (∏ ℓ ∈ S ∩ T, x ℓ) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun ℓ _ ↦ ?_
    rw [← sq, hx ℓ]
  have hdisj : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  rw [hS, hT, Finset.symmDiff_def, Finset.prod_union hdisj]
  calc ((∏ ℓ ∈ S \ T, x ℓ) * (∏ ℓ ∈ S ∩ T, x ℓ)) *
          ((∏ ℓ ∈ T \ S, x ℓ) * (∏ ℓ ∈ S ∩ T, x ℓ))
      = ((∏ ℓ ∈ S \ T, x ℓ) * (∏ ℓ ∈ T \ S, x ℓ)) *
          ((∏ ℓ ∈ S ∩ T, x ℓ) * (∏ ℓ ∈ S ∩ T, x ℓ)) := by ring
    _ = (∏ ℓ ∈ S \ T, x ℓ) * (∏ ℓ ∈ T \ S, x ℓ) := by rw [hinter, mul_one]

private theorem mlEval_mlMul {M : ℕ} (c₁ c₂ : Finset (Fin M) → ℝ) {x : Fin M → ℝ}
    (hx : ∀ ℓ, x ℓ ^ 2 = 1) :
    mlEval (mlMul c₁ c₂) x = mlEval c₁ x * mlEval c₂ x := by
  dsimp only [mlEval, mlMul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (M := ℝ) rfl fun S _ ↦ ?_
  rw [Finset.sum_comm]
  have hite : ∀ (T B : Finset (Fin M)),
      (if symmDiff S T = B then c₁ S * c₂ T else 0) * (∏ ℓ ∈ B, x ℓ) =
      if symmDiff S T = B then (c₁ S * c₂ T) * (∏ ℓ ∈ B, x ℓ) else 0 := fun T B ↦ by
    split_ifs <;> ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr (M := ℝ) rfl fun T _ ↦ ?_
  rw [Finset.sum_congr rfl fun B _ ↦ hite T B, Finset.sum_ite_eq,
    ← prod_symmDiff_of_sq_eq_one hx S]
  simp only [Finset.mem_univ, ite_true]
  ring

private theorem sum_abs_mlMul_le {M : ℕ} (c₁ c₂ : Finset (Fin M) → ℝ) :
    (∑ B : Finset (Fin M), |mlMul c₁ c₂ B|) ≤
      (∑ S : Finset (Fin M), |c₁ S|) * (∑ T : Finset (Fin M), |c₂ T|) := by
  calc ∑ B : Finset (Fin M), |mlMul c₁ c₂ B|
      ≤ ∑ B : Finset (Fin M), ∑ S : Finset (Fin M), ∑ T : Finset (Fin M),
          |if symmDiff S T = B then c₁ S * c₂ T else 0| := by
        refine Finset.sum_le_sum fun B _ ↦ ?_
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun S _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ S : Finset (Fin M), ∑ T : Finset (Fin M), ∑ B : Finset (Fin M),
          if symmDiff S T = B then |c₁ S * c₂ T| else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr (M := ℝ) rfl fun S _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr (M := ℝ) rfl fun T _ ↦ Finset.sum_congr (M := ℝ) rfl fun B _ ↦ ?_
        split_ifs <;> simp
    _ = (∑ S : Finset (Fin M), |c₁ S|) * (∑ T : Finset (Fin M), |c₂ T|) := by
        simp_rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ite_true, abs_mul]
        exact (Finset.sum_mul_sum _ _ _ _).symm

private noncomputable def linearFactorCoeffs (M r j : ℕ) (B : Finset (Fin M)) : ℝ :=
  (∑ ℓ ∈ Finset.range (r + j),
    if h : ℓ < M then if B = {⟨ℓ, h⟩} then (1 : ℝ) else 0 else 0) -
  (if h : r + j < M then if B = {⟨r + j, h⟩} then ((r + j : ℕ) : ℝ) else 0 else 0)

private theorem mlEval_linearFactorCoeffs {M r j : ℕ} (hj : r + j < M) (x : Fin M → ℝ) :
    mlEval (linearFactorCoeffs M r j) x =
      (∑ ℓ ∈ Finset.range (r + j), if hℓ : ℓ < M then x ⟨ℓ, hℓ⟩ else 0) -
        ((r + j : ℕ) : ℝ) * x ⟨r + j, hj⟩ := by
  dsimp only [mlEval, linearFactorCoeffs]
  simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℝ) rfl fun ℓ hℓ ↦ ?_
    have hℓM : ℓ < M := Nat.lt_trans (Finset.mem_range.mp hℓ) hj
    simp only [dite_eq_left hℓM]
    have hite : ∀ B : Finset (Fin M),
        (if B = {⟨ℓ, hℓM⟩} then (1 : ℝ) else 0) * (∏ m ∈ B, x m) =
        if B = {⟨ℓ, hℓM⟩} then ∏ m ∈ B, x m else 0 := fun B ↦ by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun B _ ↦ hite B, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, Finset.prod_singleton]
  · simp only [dite_eq_left hj]
    have hite : ∀ B : Finset (Fin M),
        (if B = {⟨r + j, hj⟩} then ((r + j : ℕ) : ℝ) else 0) * (∏ m ∈ B, x m) =
        if B = {⟨r + j, hj⟩} then ((r + j : ℕ) : ℝ) * ∏ m ∈ B, x m else 0 := fun B ↦ by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun B _ ↦ hite B, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, Finset.prod_singleton]

private theorem sum_abs_linearFactorCoeffs_le (M r j : ℕ) :
    (∑ B : Finset (Fin M), |linearFactorCoeffs M r j B|) ≤ 2 * ((r + j : ℕ) : ℝ) := by
  dsimp only [linearFactorCoeffs]
  have h1 : (∑ B : Finset (Fin M),
      |∑ ℓ ∈ Finset.range (r + j),
        if h : ℓ < M then if B = {⟨ℓ, h⟩} then (1 : ℝ) else 0 else 0|) ≤
      ((r + j : ℕ) : ℝ) := by
    calc ∑ B : Finset (Fin M),
            |∑ ℓ ∈ Finset.range (r + j),
              if h : ℓ < M then if B = {⟨ℓ, h⟩} then (1 : ℝ) else 0 else 0|
        ≤ ∑ B : Finset (Fin M), ∑ ℓ ∈ Finset.range (r + j),
            |if h : ℓ < M then if B = {⟨ℓ, h⟩} then (1 : ℝ) else 0 else 0| :=
          Finset.sum_le_sum fun B _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ℓ ∈ Finset.range (r + j), ∑ B : Finset (Fin M),
            if h : ℓ < M then if B = {⟨ℓ, h⟩} then (1 : ℝ) else 0 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr (M := ℝ) rfl fun ℓ _ ↦
            Finset.sum_congr (M := ℝ) rfl fun B _ ↦ ?_
          split_ifs <;> simp
      _ ≤ ∑ _ ∈ Finset.range (r + j), (1 : ℝ) := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          by_cases h : ℓ < M
          · simp [h]
          · simp [h]
      _ = ((r + j : ℕ) : ℝ) := by simp
  have h2 : (∑ B : Finset (Fin M),
      |if h : r + j < M then if B = {⟨r + j, h⟩} then ((r + j : ℕ) : ℝ) else 0 else 0|) ≤
      ((r + j : ℕ) : ℝ) := by
    by_cases h : r + j < M
    · have hrew : ∀ B : Finset (Fin M),
          |if h' : r + j < M then if B = {⟨r + j, h'⟩} then ((r + j : ℕ) : ℝ) else 0 else 0| =
          if B = {⟨r + j, h⟩} then ((r + j : ℕ) : ℝ) else 0 := fun B ↦ by
        simp only [dite_eq_left h]
        split_ifs
        · exact abs_of_nonneg (Nat.cast_nonneg _)
        · exact abs_zero
      rw [Finset.sum_congr rfl fun B _ ↦ hrew B, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      exact le_rfl
    · simp only [dite_eq_right h, abs_zero, Finset.sum_const_zero]
      exact Nat.cast_nonneg _
  calc ∑ B : Finset (Fin M),
          |(∑ ℓ ∈ Finset.range (r + j),
              if h : ℓ < M then if B = {⟨ℓ, h⟩} then (1 : ℝ) else 0 else 0) -
            (if h : r + j < M then if B = {⟨r + j, h⟩} then ((r + j : ℕ) : ℝ) else 0 else 0)|
      ≤ ∑ B : Finset (Fin M),
          (|∑ ℓ ∈ Finset.range (r + j),
              if h : ℓ < M then if B = {⟨ℓ, h⟩} then (1 : ℝ) else 0 else 0| +
            |if h : r + j < M then if B = {⟨r + j, h⟩} then ((r + j : ℕ) : ℝ) else 0 else 0|) :=
        Finset.sum_le_sum fun B _ ↦ abs_sub _ _
    _ = (∑ B : Finset (Fin M),
            |∑ ℓ ∈ Finset.range (r + j),
              if h : ℓ < M then if B = {⟨ℓ, h⟩} then (1 : ℝ) else 0 else 0|) +
          (∑ B : Finset (Fin M),
            |if h : r + j < M then if B = {⟨r + j, h⟩} then ((r + j : ℕ) : ℝ) else 0 else 0|) :=
        Finset.sum_add_distrib
    _ ≤ ((r + j : ℕ) : ℝ) + ((r + j : ℕ) : ℝ) := add_le_add h1 h2
    _ = 2 * ((r + j : ℕ) : ℝ) := by ring

private theorem card_eq_one_of_linearFactorCoeffs_ne_zero {M r j : ℕ} {B : Finset (Fin M)}
    (hB : linearFactorCoeffs M r j B ≠ 0) : B.card = 1 := by
  by_contra hcard
  apply hB
  dsimp only [linearFactorCoeffs]
  have h1 : ∀ ℓ ∈ Finset.range (r + j),
      (if h : ℓ < M then if B = {⟨ℓ, h⟩} then (1 : ℝ) else 0 else 0) = 0 := fun ℓ _ ↦ by
    split_ifs with h hsingleton
    · exfalso; apply hcard; rw [hsingleton, Finset.card_singleton]
    · rfl
    · rfl
  have h2 :
      (if h : r + j < M then if B = {⟨r + j, h⟩} then ((r + j : ℕ) : ℝ) else 0 else 0) = 0 := by
    split_ifs with h hsingleton
    · exfalso; apply hcard; rw [hsingleton, Finset.card_singleton]
    · rfl
    · rfl
  rw [Finset.sum_eq_zero h1, h2, sub_zero]

private noncomputable def polyCoeffs (M r : ℕ) : ℕ → Finset (Fin M) → ℝ
  | 0 => fun B ↦ if B = ∅ then 1 else 0
  | k + 1 => mlMul (polyCoeffs M r k) (linearFactorCoeffs M r k)

private theorem mlEval_polyCoeffs {M r : ℕ} (k : ℕ) (hk : r + k ≤ M) {x : Fin M → ℝ}
    (hx : ∀ ℓ, x ℓ ^ 2 = 1) :
    mlEval (polyCoeffs M r k) x =
      replicaDerivativePoly r k fun m ↦ if hm : m < M then x ⟨m, hm⟩ else 0 := by
  induction k with
  | zero =>
    dsimp only [mlEval, polyCoeffs]
    have hite : ∀ B : Finset (Fin M),
        (if B = ∅ then (1 : ℝ) else 0) * (∏ ℓ ∈ B, x ℓ) =
        if B = ∅ then ∏ ℓ ∈ B, x ℓ else 0 := fun B ↦ by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun B _ ↦ hite B, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, Finset.prod_empty, replicaDerivativePoly_zero]
  | succ k ih =>
    rw [polyCoeffs, mlEval_mlMul _ _ hx, ih (Nat.le_of_succ_le hk), replicaDerivativePoly_succ]
    congr 1
    have hlt : r + k < M := Nat.lt_of_succ_le hk
    rw [mlEval_linearFactorCoeffs hlt x]
    simp only [dite_eq_left hlt]

private theorem sum_abs_polyCoeffs_le (M r k : ℕ) :
    (∑ B : Finset (Fin M), |polyCoeffs M r k B|) ≤ replicaDerivativeBound r k := by
  induction k with
  | zero =>
    dsimp only [polyCoeffs]
    have hite : ∀ B : Finset (Fin M),
        |if B = ∅ then (1 : ℝ) else 0| = if B = ∅ then (1 : ℝ) else 0 := fun B ↦ by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun B _ ↦ hite B, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, replicaDerivativeBound_zero]
    exact le_rfl
  | succ k ih =>
    rw [polyCoeffs, replicaDerivativeBound_succ]
    calc ∑ B : Finset (Fin M), |mlMul (polyCoeffs M r k) (linearFactorCoeffs M r k) B|
        ≤ (∑ S : Finset (Fin M), |polyCoeffs M r k S|) *
            (∑ T : Finset (Fin M), |linearFactorCoeffs M r k T|) :=
          sum_abs_mlMul_le _ _
      _ ≤ replicaDerivativeBound r k * (2 * ((r + k : ℕ) : ℝ)) :=
          mul_le_mul ih (sum_abs_linearFactorCoeffs_le M r k)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (replicaDerivativeBound_nonneg r k)

private theorem card_polyCoeffs_spec {M r k : ℕ} {B : Finset (Fin M)}
    (hB : polyCoeffs M r k B ≠ 0) :
    B.card ≤ k ∧ B.card % 2 = k % 2 := by
  induction k generalizing B with
  | zero =>
    dsimp only [polyCoeffs] at hB
    have hB0 : B = ∅ := by
      by_contra hne
      simp [hne] at hB
    subst hB0
    simp
  | succ k ih =>
    rw [polyCoeffs, mlMul] at hB
    obtain ⟨S, _, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hB
    obtain ⟨T, _, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    by_cases hsymm : symmDiff S T = B
    · rw [ite_eq_left hsymm] at hT
      obtain ⟨hS0, hT0⟩ := mul_ne_zero_iff.mp hT
      obtain ⟨hScard, hSmod⟩ := ih hS0
      have hTcard : T.card = 1 := card_eq_one_of_linearFactorCoeffs_ne_zero hT0
      have hdisj : Disjoint (S \ T) (T \ S) :=
        Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
      have hcard_eq : B.card + 2 * (S ∩ T).card = S.card + T.card := by
        rw [← hsymm, Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj,
          ← Finset.card_sdiff_add_card_inter S T, ← Finset.card_sdiff_add_card_inter T S,
          Finset.inter_comm T S]
        omega
      omega
    · rw [ite_eq_right hsymm] at hT
      exact absurd rfl hT

/-- Multilinear Walsh expansion of $P_{r,4}(b)$ after reduction by
$b_\ell^2 = 1$: only subsets $B \subseteq \{0, \ldots, r + 3\}$ of cardinality $2$ or $4$ appear,
with $\sum_B c_B = 0$ and $\sum_B |c_B| \le D_{r,4}$. -/
theorem exists_fourth_poly_coeffs (r : ℕ) :
    ∃ c : Finset (Fin (r + 4)) → ℝ,
      (∀ (x : Fin (r + 4) → ℝ), (∀ ℓ, x ℓ ^ 2 = 1) →
        replicaDerivativePoly r 4 (fun m ↦ if hm : m < r + 4 then x ⟨m, hm⟩ else 0) =
          ∑ B ∈ Finset.univ.filter fun B : Finset (Fin (r + 4)) ↦ B.card = 2 ∨ B.card = 4,
            c B * ∏ ℓ ∈ B, x ℓ) ∧
      (∑ B ∈ Finset.univ.filter fun B : Finset (Fin (r + 4)) ↦ B.card = 2 ∨ B.card = 4, c B = 0) ∧
      (∑ B ∈ Finset.univ.filter fun B : Finset (Fin (r + 4)) ↦ B.card = 2 ∨ B.card = 4, |c B| ≤
        replicaDerivativeBound r 4) := by
  let c := polyCoeffs (r + 4) r 4
  have hc_support : ∀ B : Finset (Fin (r + 4)),
      c B ≠ 0 → B = ∅ ∨ B.card = 2 ∨ B.card = 4 := fun B hB ↦ by
    obtain ⟨hcard, hmod⟩ := card_polyCoeffs_spec hB
    have hcases : B.card = 0 ∨ B.card = 2 ∨ B.card = 4 := by omega
    rcases hcases with h0 | h2 | h4
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h4)
  have hc_empty : c ∅ = 0 := by
    have hderiv0 :
        replicaExpect 2 (r + 4) 0 (fun σ ↦
          (1 : ℝ) * replicaDerivativePoly r 4
            (fun m ↦ if hm : m < r + 4 then
              edgeSpinProd ⟨(0, 1), by decide⟩ (σ ⟨m, hm⟩) else 0)) = 0 := by
      have hid := iteratedDeriv_singleEdgeExpect 2 r 4 0 ⟨(0, 1), by decide⟩ (fun _ ↦ 1) 0
      have hconst : singleEdgeExpect 2 r 0 ⟨(0, 1), by decide⟩ (fun _ ↦ 1) = fun _ ↦ 1 := by
        ext y
        rw [singleEdgeExpect_def, replicaExpect_const]
      rw [hconst] at hid
      have hiter0 : iteratedDeriv 4 (fun _ : ℝ ↦ (1 : ℝ)) 0 = 0 := by
        simp [iteratedDeriv_succ]
      rw [hiter0] at hid
      have hne : ((Real.sqrt (2 : ℕ))⁻¹) ^ 4 ≠ 0 := by positivity
      exact (mul_eq_zero.mp hid.symm).resolve_left hne
    have hsum_eps : ∑ ε : Fin (r + 4) → Bool,
        replicaDerivativePoly r 4
          (fun m ↦ if hm : m < r + 4 then isingSpin (ε ⟨m, hm⟩) else 0) = 0 := by
      let eSpin : SpinConfig 2 ≃ Bool × Bool :=
        { toFun := fun τ ↦ (τ 0, xor (τ 0) (τ 1))
          invFun := fun p ↦ ![p.1, xor p.1 p.2]
          left_inv := fun τ ↦ by
            ext i; fin_cases i <;> cases h0 : τ 0 <;> cases h1 : τ 1 <;> simp [h0, h1]
          right_inv := fun p ↦ by
            rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl }
      have hedge_eq : ∀ τ : SpinConfig 2,
          edgeSpinProd ⟨(0, 1), by decide⟩ τ = -isingSpin (xor (τ 0) (τ 1)) := fun τ ↦ by
        rw [edgeSpinProd_def]
        cases h0 : τ 0 <;> cases h1 : τ 1 <;> simp
      let eRep : (Fin (r + 4) → SpinConfig 2) ≃
          (Fin (r + 4) → Bool) × (Fin (r + 4) → Bool) :=
        (Equiv.piCongrRight fun _ ↦ eSpin).trans (Equiv.arrowProdEquivProdArrow _ _ _)
      rw [replicaExpect_def] at hderiv0
      have hw0 : ∀ τ : SpinConfig 2, skGibbsWeight 2 0 τ = 1 / 4 := fun τ ↦ by
        rw [skGibbsWeight_def, skPartition_def]
        have hH : ∀ σ : SpinConfig 2, skHamiltonian 2 0 σ = 0 := fun σ ↦ by
          simp [skHamiltonian_def]
        simp only [hH, Real.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
          Fintype.card_bool, nsmul_eq_mul, mul_one]
        norm_num
      simp_rw [one_mul, hw0, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Finset.sum_mul] at hderiv0
      have hsum_sig : ∑ σ : Fin (r + 4) → SpinConfig 2,
          replicaDerivativePoly r 4
            (fun m ↦ if hm : m < r + 4 then
              edgeSpinProd ⟨(0, 1), by decide⟩ (σ ⟨m, hm⟩) else 0) = 0 :=
        (mul_eq_zero.mp hderiv0).resolve_right (by positivity)
      rw [← Equiv.sum_comp eRep.symm, Fintype.sum_prod_type] at hsum_sig
      have hfactor : ∀ (p : (Fin (r + 4) → Bool) × (Fin (r + 4) → Bool)),
          replicaDerivativePoly r 4
            (fun m ↦ if hm : m < r + 4 then
              edgeSpinProd ⟨(0, 1), by decide⟩ (eRep.symm p ⟨m, hm⟩) else 0) =
          replicaDerivativePoly r 4
            (fun m ↦ if hm : m < r + 4 then isingSpin (p.2 ⟨m, hm⟩) else 0) := fun p ↦ by
        have hneg : replicaDerivativePoly r 4
            (fun m ↦ if hm : m < r + 4 then -isingSpin (p.2 ⟨m, hm⟩) else 0) =
            (-1 : ℝ) ^ 4 * replicaDerivativePoly r 4
              (fun m ↦ if hm : m < r + 4 then isingSpin (p.2 ⟨m, hm⟩) else 0) := by
          have hpow4 : (-1 : ℝ) ^ 4 = ∏ _ ∈ Finset.range 4, (-1 : ℝ) := by simp
          rw [replicaDerivativePoly_def, replicaDerivativePoly_def, hpow4,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hj4 : r + j < r + 4 := by
            have := Finset.mem_range.mp hj; omega
          simp only [dite_eq_left hj4]
          have hsum_neg : (∑ ℓ ∈ Finset.range (r + j),
              if hm : ℓ < r + 4 then -isingSpin (p.2 ⟨ℓ, hm⟩) else 0) =
              -(∑ ℓ ∈ Finset.range (r + j),
                if hm : ℓ < r + 4 then isingSpin (p.2 ⟨ℓ, hm⟩) else 0) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
            have hℓ4 : ℓ < r + 4 := by
              have := Finset.mem_range.mp hℓ; omega
            simp [hℓ4]
          rw [hsum_neg]
          ring
        have hcongr : replicaDerivativePoly r 4
            (fun m ↦ if hm : m < r + 4 then
              edgeSpinProd ⟨(0, 1), by decide⟩ (eRep.symm p ⟨m, hm⟩) else 0) =
            replicaDerivativePoly r 4
              (fun m ↦ if hm : m < r + 4 then -isingSpin (p.2 ⟨m, hm⟩) else 0) := by
          refine replicaDerivativePoly_congr fun m hm ↦ ?_
          rcases p with ⟨x₁, x₂⟩
          simp only [dite_eq_left hm, hedge_eq, eRep, eSpin, Equiv.symm_trans_apply,
            Equiv.piCongrRight_symm_apply, Equiv.coe_fn_symm_mk]
          cases hval1 : x₁ ⟨m, hm⟩ <;> cases hval2 : x₂ ⟨m, hm⟩ <;> simp [hval1, hval2]
        rw [hcongr, hneg]
        norm_num
      simp_rw [hfactor] at hsum_sig
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_sig
      exact (mul_eq_zero.mp hsum_sig).resolve_left (by
        have hpos : 0 < Fintype.card (Fin (r + 4) → Bool) := Fintype.card_pos
        exact Nat.cast_ne_zero.mpr hpos.ne')
    have hwalsh0 : ∑ ε : Fin (r + 4) → Bool,
        mlEval c (fun ℓ ↦ isingSpin (ε ℓ)) =
        (Fintype.card (Fin (r + 4) → Bool) : ℝ) * c ∅ := by
      dsimp only [mlEval]
      rw [Finset.sum_comm]
      have horth : ∀ B : Finset (Fin (r + 4)),
          (∑ ε : Fin (r + 4) → Bool, c B * ∏ ℓ ∈ B, isingSpin (ε ℓ)) =
          if B = ∅ then (Fintype.card (Fin (r + 4) → Bool) : ℝ) * c ∅ else 0 := fun B ↦ by
        split_ifs with hB
        · subst hB
          simp [nsmul_eq_mul]
        · rw [← Finset.mul_sum]
          have hne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB
          obtain ⟨m₀, hm₀⟩ := hne
          let flip : (Fin (r + 4) → Bool) ≃ (Fin (r + 4) → Bool) :=
            { toFun := fun ε ↦ Function.update ε m₀ (!(ε m₀))
              invFun := fun ε ↦ Function.update ε m₀ (!(ε m₀))
              left_inv := fun ε ↦ by
                ext m; by_cases hm : m = m₀ <;> simp [hm]
              right_inv := fun ε ↦ by
                ext m; by_cases hm : m = m₀ <;> simp [hm] }
          have hsum_flip : ∑ ε : Fin (r + 4) → Bool, (∏ ℓ ∈ B, isingSpin (ε ℓ)) = 0 := by
            have hneg_sum : ∑ ε : Fin (r + 4) → Bool, (∏ ℓ ∈ B, isingSpin (ε ℓ)) =
                -(∑ ε : Fin (r + 4) → Bool, (∏ ℓ ∈ B, isingSpin (ε ℓ))) := by
              conv_lhs => rw [← Equiv.sum_comp flip]
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun ε _ ↦ ?_
              rw [← Finset.mul_prod_erase B _ hm₀, ← Finset.mul_prod_erase B _ hm₀]
              have hm0_val : isingSpin (flip ε m₀) = -isingSpin (ε m₀) := by
                change isingSpin (Function.update ε m₀ (!(ε m₀)) m₀) = -isingSpin (ε m₀)
                rw [Function.update_self]
                cases ε m₀ <;> simp
              have herase_val : ∏ ℓ ∈ B.erase m₀, isingSpin (flip ε ℓ) =
                  ∏ ℓ ∈ B.erase m₀, isingSpin (ε ℓ) := by
                refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
                have hne' : ℓ ≠ m₀ := Finset.ne_of_mem_erase hℓ
                simp [flip, Function.update_of_ne hne']
              rw [hm0_val, herase_val]
              ring
            linarith
          rw [hsum_flip, mul_zero]
      simp only [horth, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have heq_eval : ∀ ε : Fin (r + 4) → Bool,
        mlEval c (fun ℓ ↦ isingSpin (ε ℓ)) =
        replicaDerivativePoly r 4
          (fun m ↦ if hm : m < r + 4 then isingSpin (ε ⟨m, hm⟩) else 0) := fun ε ↦
      mlEval_polyCoeffs 4 le_rfl fun ℓ ↦ isingSpin_sq (ε ℓ)
    simp_rw [heq_eval] at hwalsh0
    rw [hsum_eps] at hwalsh0
    have hpos : (Fintype.card (Fin (r + 4) → Bool) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    exact (mul_eq_zero.mp hwalsh0.symm).resolve_left hpos
  let S24 : Finset (Finset (Fin (r + 4))) :=
    Finset.univ.filter fun B : Finset (Fin (r + 4)) ↦ B.card = 2 ∨ B.card = 4
  have hsub24 : S24 ⊆ Finset.univ := Finset.filter_subset _ _
  have hrestrict : ∀ f : Finset (Fin (r + 4)) → ℝ,
      (∀ B, c B = 0 → f B = 0) →
      ∑ B : Finset (Fin (r + 4)), f B = ∑ B ∈ S24, f B := fun f hf ↦ by
    rw [← Finset.sum_subset hsub24]
    intro B _ hBnot
    apply hf
    by_contra hcB
    rcases hc_support B hcB with rfl | h2 | h4
    · exact hcB hc_empty
    · exact hBnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h2⟩)
    · exact hBnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h4⟩)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro x hx
    rw [← mlEval_polyCoeffs 4 le_rfl hx, mlEval]
    exact hrestrict _ fun B hB ↦ by dsimp only [c] at hB; rw [hB, zero_mul]
  · have hsum_one : mlEval c (fun _ ↦ 1) = 0 := by
      rw [mlEval_polyCoeffs 4 le_rfl (fun _ ↦ by norm_num),
        replicaDerivativePoly_def, Finset.prod_range_succ']
      have h0 : (∑ ℓ ∈ Finset.range (r + 0),
          (if hm : ℓ < r + 4 then (1 : ℝ) else 0)) -
          ((r + 0 : ℕ) : ℝ) * (if hm : r + 0 < r + 4 then (1 : ℝ) else 0) = 0 := by
        have hlt0 : r + 0 < r + 4 := by omega
        simp only [dite_eq_left hlt0]
        have hsum_r : ∑ ℓ ∈ Finset.range (r + 0), (if hm : ℓ < r + 4 then (1 : ℝ) else 0) =
            (r : ℝ) := by
          have hrew : ∀ ℓ ∈ Finset.range (r + 0),
              (if hm : ℓ < r + 4 then (1 : ℝ) else 0) = (1 : ℝ) := fun ℓ hℓ ↦ by
            have hlt : ℓ < r + 4 := by have := Finset.mem_range.mp hℓ; omega
            simp [hlt]
          rw [Finset.sum_congr rfl hrew]
          simp
        rw [hsum_r]
        simp
      rw [h0, mul_zero]
    rw [← hrestrict c (fun _ hB ↦ hB)]
    simpa [mlEval] using hsum_one
  · calc ∑ B ∈ S24, |c B|
        ≤ ∑ B : Finset (Fin (r + 4)), |c B| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub24 fun _ _ _ ↦ abs_nonneg _
      _ ≤ replicaDerivativeBound r 4 := sum_abs_polyCoeffs_le (r + 4) r 4

/-- Unordered edge sum identity:
$\sum_{i < j} \prod_{\ell \in B} (\sigma_i^\ell \sigma_j^\ell) = (N^2 R_B^2 - N) / 2$. -/
theorem sum_edge_prod_eq {N M : ℕ} (B : Finset (Fin M)) (σ : Fin M → SpinConfig N) :
    (∑ e : Edge N, ∏ ℓ ∈ B, edgeSpinProd e (σ ℓ)) =
      ((∑ i : Fin N, ∏ ℓ ∈ B, isingSpin (σ ℓ i)) ^ 2 - (N : ℝ)) / 2 := by
  let y : Fin N → ℝ := fun i ↦ ∏ ℓ ∈ B, isingSpin (σ ℓ i)
  have hy_sq : ∀ i : Fin N, y i ^ 2 = 1 := fun i ↦ by
    dsimp only [y]
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun ℓ _ ↦ isingSpin_sq (σ ℓ i)
  have hprod_e : ∀ e : Edge N, (∏ ℓ ∈ B, edgeSpinProd e (σ ℓ)) = y e.1.1 * y e.1.2 := fun e ↦ by
    dsimp only [y]
    simp_rw [edgeSpinProd_def]
    exact Finset.prod_mul_distrib
  simp_rw [hprod_e]
  have hsq_expand : (∑ i : Fin N, y i) ^ 2 =
      (N : ℝ) + 2 * ∑ e : Edge N, y e.1.1 * y e.1.2 := by
    rw [sq, Fintype.sum_mul_sum]
    have hsplit : ∑ p : Fin N × Fin N, y p.1 * y p.2 =
        (∑ p ∈ Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2, y p.1 * y p.2) +
        (∑ p ∈ Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2, y p.1 * y p.2) +
        (∑ p ∈ Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1, y p.1 * y p.2) := by
      rw [add_assoc,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin N × Fin N ↦ p.1 = p.2)]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter fun p : Fin N × Fin N ↦ ¬p.1 = p.2)
        (fun p : Fin N × Fin N ↦ p.1 < p.2)]
      congr 1
      · refine Finset.sum_congr (M := ℝ) ?_ fun _ _ ↦ rfl
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_lt h, h⟩⟩
      · refine Finset.sum_congr (M := ℝ) ?_ fun _ _ ↦ rfl
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ (lt_or_gt_of_ne h.1).resolve_left h.2,
          fun hgt ↦ ⟨ne_of_gt hgt, not_lt_of_gt hgt⟩⟩
    have hdiag : (∑ p ∈ Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2, y p.1 * y p.2) =
        (N : ℝ) := by
      have hbij : (∑ p ∈ Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2, y p.1 * y p.2) =
          ∑ i : Fin N, y i * y i := by
        refine Finset.sum_nbij' (fun p ↦ p.1) (fun i ↦ (i, i)) ?_ ?_ ?_ ?_ ?_
        · intro p _; exact Finset.mem_univ _
        · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · intro p hp
          exact Prod.ext rfl (Finset.mem_filter.mp hp).2
        · intro i _; rfl
        · intro p hp
          have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
          rw [heq]
      rw [hbij]
      simp_rw [← sq, hy_sq]
      simp
    have hlt_eq : (∑ p ∈ Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2, y p.1 * y p.2) =
        ∑ e : Edge N, y e.1.1 * y e.1.2 := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2)
        (fun p ↦ by simp) (fun p ↦ y p.1 * y p.2)]
    have hgt_eq : (∑ p ∈ Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1, y p.1 * y p.2) =
        ∑ e : Edge N, y e.1.1 * y e.1.2 := by
      rw [← hlt_eq]
      refine Finset.sum_nbij' (fun p ↦ (p.2, p.1)) (fun p ↦ (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro p _; ext <;> rfl
      · intro p _; ext <;> rfl
      · intro p _; exact mul_comm _ _
    rw [← Fintype.sum_prod_type', hsplit, hdiag, hlt_eq, hgt_eq]
    ring
  linarith

/-- Replica-independence overlap bound: at fixed disorder $J$, for $|B| \in \{2, 4\}$,
$\langle R_B^2 \rangle_J \le \langle R_{12}^2 \rangle_J$. -/
theorem replicaExpect_subsetOverlapSq_le {N M : ℕ} (J : Coupling N)
    (B : Finset (Fin M)) (hB : B.card = 2 ∨ B.card = 4) :
    replicaExpect N M J
      (fun σ ↦ ((N : ℝ)⁻¹ * ∑ i : Fin N, ∏ ℓ ∈ B, isingSpin (σ ℓ i)) ^ 2) ≤
      twoReplicaOverlapSqExpect N J := by
  by_cases hN : N = 0
  · subst hN
    simp [twoReplicaOverlapSqExpect_def]
  have hsingle : ∀ (i j : Fin N),
      replicaExpect N M J (fun σ ↦
        (∏ ℓ ∈ B, isingSpin (σ ℓ i)) * (∏ ℓ ∈ B, isingSpin (σ ℓ j))) =
      (replicaExpect N 1 J fun τ ↦ isingSpin (τ 0 i) * isingSpin (τ 0 j)) ^ B.card := by
    intro i j
    rw [replicaExpect_def, replicaExpect_def]
    have hrew : ∀ σ : Fin M → SpinConfig N,
        ((∏ ℓ ∈ B, isingSpin (σ ℓ i)) * (∏ ℓ ∈ B, isingSpin (σ ℓ j))) *
          (∏ ℓ : Fin M, skGibbsWeight N J (σ ℓ)) =
        ∏ ℓ : Fin M,
          (if ℓ ∈ B then isingSpin (σ ℓ i) * isingSpin (σ ℓ j) else 1) *
            skGibbsWeight N J (σ ℓ) := fun σ ↦ by
      rw [Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_subset (Finset.subset_univ B)]
      · refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
        simp [hℓ]
      · intro ℓ _ hℓ
        simp [hℓ]
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun ℓ (τ : SpinConfig N) ↦
      (if ℓ ∈ B then isingSpin (τ i) * isingSpin (τ j) else 1) * skGibbsWeight N J τ)]
    have hfac : ∀ ℓ : Fin M,
        (∑ τ : SpinConfig N,
          (if ℓ ∈ B then isingSpin (τ i) * isingSpin (τ j) else 1) * skGibbsWeight N J τ) =
        if ℓ ∈ B then
          ∑ σ₁ : Fin 1 → SpinConfig N,
            (isingSpin (σ₁ 0 i) * isingSpin (σ₁ 0 j)) * ∏ m : Fin 1, skGibbsWeight N J (σ₁ m)
        else 1 := fun ℓ ↦ by
      by_cases hℓ : ℓ ∈ B
      · simp only [hℓ, ite_true]
        rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (SpinConfig N)).symm]
        simp
      · simp [hℓ, sum_skGibbsWeight]
    simp_rw [hfac, Finset.prod_ite]
    simp
  have h_lhs : replicaExpect N M J
      (fun σ ↦ ((N : ℝ)⁻¹ * ∑ i : Fin N, ∏ ℓ ∈ B, isingSpin (σ ℓ i)) ^ 2) =
      ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
        (replicaExpect N 1 J fun τ ↦ isingSpin (τ 0 i) * isingSpin (τ 0 j)) ^ B.card := by
    have hsq : ∀ σ : Fin M → SpinConfig N,
        ((N : ℝ)⁻¹ * ∑ i : Fin N, ∏ ℓ ∈ B, isingSpin (σ ℓ i)) ^ 2 =
        ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
          (∏ ℓ ∈ B, isingSpin (σ ℓ i)) * (∏ ℓ ∈ B, isingSpin (σ ℓ j)) := fun σ ↦ by
      rw [mul_pow, sq (∑ i : Fin N, _), Fintype.sum_mul_sum]
    simp_rw [hsq]
    rw [replicaExpect_smul]
    congr 1
    simp only [replicaExpect_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← replicaExpect_def, hsingle i j, replicaExpect_def]
  have h_rhs : twoReplicaOverlapSqExpect N J =
      ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
        (replicaExpect N 1 J fun τ ↦ isingSpin (τ 0 i) * isingSpin (τ 0 j)) ^ 2 := by
    rw [twoReplicaOverlapSqExpect_def]
    have hsq2 : ∀ σ : Fin 2 → SpinConfig N,
        pSpinOverlap (σ 0) (σ 1) ^ 2 =
        ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
          (isingSpin (σ 0 i) * isingSpin (σ 0 j)) *
            (isingSpin (σ 1 i) * isingSpin (σ 1 j)) := fun σ ↦ by
      rw [pSpinOverlap_def, siteOverlap_def, Finset.card_univ, Fintype.card_fin,
        mul_pow, sq (∑ i : Fin N, _), Fintype.sum_mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [Function.comp_apply]
        ring
    simp_rw [hsq2]
    rw [replicaExpect_smul]
    congr 1
    simp only [replicaExpect_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpair : (∑ σ : Fin 2 → SpinConfig N,
        ((isingSpin (σ 0 i) * isingSpin (σ 0 j)) *
          (isingSpin (σ 1 i) * isingSpin (σ 1 j))) *
          ∏ ℓ : Fin 2, skGibbsWeight N J (σ ℓ)) =
        (∑ σ₁ : Fin 1 → SpinConfig N,
          (isingSpin (σ₁ 0 i) * isingSpin (σ₁ 0 j)) *
            ∏ m : Fin 1, skGibbsWeight N J (σ₁ m)) ^ 2 := by
      rw [← Equiv.sum_comp (finTwoArrowEquiv (SpinConfig N)).symm, Fintype.sum_prod_type]
      simp only [finTwoArrowEquiv_symm_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, sq, Fintype.sum_mul_sum]
      rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (SpinConfig N)).symm]
      simp only [Equiv.funUnique_symm_apply]
      refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
      rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (SpinConfig N)).symm]
      simp only [Equiv.funUnique_symm_apply]
      refine Finset.sum_congr rfl fun τ₂ _ ↦ by
        simp only [Fin.prod_univ_one]
        change isingSpin (τ₁ i) * isingSpin (τ₁ j) * (isingSpin (τ₂ i) * isingSpin (τ₂ j)) *
            (skGibbsWeight N J τ₁ * skGibbsWeight N J τ₂) =
          isingSpin (τ₁ i) * isingSpin (τ₁ j) * skGibbsWeight N J τ₁ *
            (isingSpin (τ₂ i) * isingSpin (τ₂ j) * skGibbsWeight N J τ₂)
        ring
    exact hpair
  rw [h_lhs, h_rhs]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  set c : ℝ := replicaExpect N 1 J fun τ ↦ isingSpin (τ 0 i) * isingSpin (τ 0 j)
  have hc_le : |c| ≤ 1 := by
    calc |c| ≤ obsSupNorm (fun τ : Fin 1 → SpinConfig N ↦ isingSpin (τ 0 i) * isingSpin (τ 0 j)) :=
          abs_replicaExpect_le_obsSupNorm N 1 J _
      _ ≤ 1 := by
          rw [obsSupNorm_def]
          refine Finset.sup'_le _ _ fun τ _ ↦ ?_
          rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]
  have hc2 : c ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg c, sq_abs c]
  rcases hB with h2 | h4
  · rw [h2]
  · rw [h4]
    have h4eq : c ^ 4 = (c ^ 2) ^ 2 := by ring
    rw [h4eq]
    nlinarith [sq_nonneg c]

end Papers.arxiv_2609_14273
