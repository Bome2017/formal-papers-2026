module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin T. Luu, "Weyl orbit particles",
   arXiv:2606.23887, https://arxiv.org/abs/2606.23887, DOI:
   https://doi.org/10.1088/1751-8121/ae02cd. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23887.CarterWeylSpectrum
public import Papers.arxiv_2606_23887.TypeDCycleOrbits

/-!
# Type-$D_{2n}$ Reflection Length, Repaired Carter Roots, and Carter Matrix

This module proves that `1` is not an eigenvalue of `typeDSigma n hn` in $D_{2n}$ ($n \ge 2$) so
$l(\sigma) = 2n$, constructs the repaired `CarterRoots` decomposition `typeDCarterRoots` with
bipartition sign $c_\beta = (-1)^{n+1}$ (`decide (n % 2 = 1)`), computes all entries of the Carter
matrix $K$, and identifies its unique dotted edge $(\beta, \alpha_{n+1})$
(`JPA-Toda-mathematics-revised.tex:423-450`).

## Main declarations

* `Papers.arxiv_2606_23887.typeDRank_eq`,
  `Papers.arxiv_2606_23887.typeDSigma_eigenspace_one_eq_bot`,
  `Papers.arxiv_2606_23887.typeDSigma_weylReflectionLength`: proof that
  $1 \notin \mathrm{Spec}(\sigma)$ and $l(\sigma) = 2n$.
* `Papers.arxiv_2606_23887.typeDCarterIdx`,
  `Papers.arxiv_2606_23887.typeDCarterIsPlus`,
  `Papers.arxiv_2606_23887.typeDCarterRoots`: the repaired `CarterRoots` decomposition for
  `typeDSigma n hn` with `isPlus n = decide (n % 2 = 1)`.
* `Papers.arxiv_2606_23887.typeDCarterRoots_carterMatrix_apply`,
  `Papers.arxiv_2606_23887.typeDCarterRoots_isDottedCarterEdge`: explicit entries of $K$ and
  characterization of the unique dotted edge between $\beta$ and $\alpha_{n+1}$.

## Source correspondence

* `JPA-Toda-mathematics-revised.tex:423-450`: Carter diagram and Carter matrix $K$ of
  $D_{2n}(a_{n-1})$.

## Formalization Notes

* At `JPA-Toda-mathematics-revised.tex:434`, $c_\beta = +1$ is claimed for all $n \ge 2$; on even
  $n$ the required orthogonal bipartition sign is $c_\beta = -1$ (`decide (n % 2 = 1)` here).
-/

@[expose] public section

namespace Papers.arxiv_2606_23887

open Complex Matrix RootPairing Submodule TauCeti TauCeti.DynkinType
open scoped Matrix

private abbrev eVec {m : ℕ} (k : Fin m) : Fin m → ℤ := Pi.single k 1

/-! ### 1. Reflection Length $l(\sigma) = 2n$ and Repaired `CarterRoots` -/

section CarterDecomposition

theorem typeDRank_eq (n : ℕ) :
    Module.finrank ℂ (Fin (DynkinType.D (2 * n)).rank → ℂ) = 2 * n :=
  Module.finrank_fin_fun ℂ

/-- `1` is not an eigenvalue of `typeDSigma n hn`. -/
theorem typeDSigma_eigenspace_one_eq_bot (n : ℕ) (hn : 2 ≤ n) :
    Module.End.eigenspace ((typeDRootSystem n hn).weylGroupRootRep (typeDSigma n hn)) 1 = ⊥ := by
  rw [Module.End.eigenspace_def, one_smul, LinearMap.ker_eq_bot']
  intro v hv
  have hv1 : typeDSigma n hn • v = v := sub_eq_zero.mp hv
  have hpow : ∀ k : ℕ, (typeDSigma n hn ^ k) • v = v := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, one_smul]
    | succ k ih => rw [pow_succ', mul_smul, ih, hv1]
  have hn_eq := (hpow n).symm.trans (typeDSigma_pow_n_smul n hn v)
  have h2 : (2 : ℂ) • v = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hn_eq
  exact (smul_eq_zero_iff_right (by norm_num : (2 : ℂ) ≠ 0)).mp h2

/-- Full reflection length $l(\sigma) = 2n$ in $D_{2n}$. -/
theorem typeDSigma_weylReflectionLength (n : ℕ) (hn : 2 ≤ n) :
    weylReflectionLength (typeDRootSystem n hn) (typeDSigma n hn) = 2 * n := by
  have hk : LinearMap.ker ((typeDRootSystem n hn).weylGroupRootRep (typeDSigma n hn) - 1) = ⊥ := by
    have h := typeDSigma_eigenspace_one_eq_bot n hn
    rwa [Module.End.eigenspace_def, one_smul] at h
  have hrk :=
    ((typeDRootSystem n hn).weylGroupRootRep (typeDSigma n hn) - 1).finrank_range_add_finrank_ker
  rw [hk, finrank_bot, add_zero, typeDRank_eq] at hrk
  rw [weylReflectionLength_eq_finrank_range, hrk]

/-- The ordered `2 * n` Carter root indices `(\alpha_1, \dots, \alpha_n, \beta, \alpha_{n+1},
\dots, \alpha_{2n-1})` (`0`-based `Fin (2 * n)`). -/
noncomputable def typeDCarterIdx (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 * n)) :
    Fin (DynkinType.D (2 * n)).numRoots :=
  if _hi : i.val < n then typeDSimpleIdx n hn ⟨i.val, by omega⟩
  else if i.val = n then typeDBeta n hn
  else typeDSimpleIdx n hn ⟨i.val - 1, by omega⟩

/-- The repaired bipartition sign for `typeDCarterIdx`: `isPlus n = decide (n % 2 = 1)` gives
$c_\beta = (-1)^{n+1}$. -/
def typeDCarterIsPlus (n : ℕ) (i : Fin (2 * n)) : Bool :=
  if i.val < n then decide (i.val % 2 = 0)
  else if i.val = n then decide (n % 2 = 1)
  else decide (i.val % 2 = 1)

theorem typeDCarterIdx_def (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 * n)) :
    typeDCarterIdx n hn i =
      if _hi : i.val < n then typeDSimpleIdx n hn ⟨i.val, by omega⟩
      else if i.val = n then typeDBeta n hn
      else typeDSimpleIdx n hn ⟨i.val - 1, by omega⟩ :=
  rfl

theorem typeDCarterIdx_lt (n : ℕ) (hn : 2 ≤ n) {k : ℕ} (hk : k < n) :
    typeDCarterIdx n hn ⟨k, by omega⟩ = typeDSimpleIdx n hn ⟨k, by omega⟩ := by
  rw [typeDCarterIdx_def]
  simp only [hk, ↓reduceDIte]

theorem typeDCarterIdx_n (n : ℕ) (hn : 2 ≤ n) :
    typeDCarterIdx n hn ⟨n, by omega⟩ = typeDBeta n hn := by
  rw [typeDCarterIdx_def]
  simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]

theorem typeDCarterIdx_gt (n : ℕ) (hn : 2 ≤ n) {k : ℕ} (hk1 : n < k) (hk2 : k < 2 * n) :
    typeDCarterIdx n hn ⟨k, by omega⟩ = typeDSimpleIdx n hn ⟨k - 1, by omega⟩ := by
  rw [typeDCarterIdx_def]
  simp only [show ¬ k < n by omega, show k ≠ n by omega, ↓reduceDIte, ↓reduceIte]

theorem typeDCarterIsPlus_def (n : ℕ) (i : Fin (2 * n)) :
    typeDCarterIsPlus n i =
      if i.val < n then decide (i.val % 2 = 0)
      else if i.val = n then decide (n % 2 = 1)
      else decide (i.val % 2 = 1) :=
  rfl

private lemma typeDRootEquiv_typeDCarterIdx (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 * n)) :
    (typeDRootEquiv (2 * n) (by omega) (typeDCarterIdx n hn i)).1 =
      if _hi : i.val < n then
        eVec ⟨i.val, by omega⟩ - eVec ⟨i.val + 1, by omega⟩
      else if i.val = n then
        eVec ⟨n - 1, by omega⟩ + eVec ⟨n, by omega⟩
      else
        eVec ⟨i.val - 1, by omega⟩ - eVec ⟨i.val, by omega⟩ := by
  dsimp only [typeDCarterIdx]
  by_cases hi : i.val < n
  · simp only [hi, ↓reduceDIte]
    exact typeDSimpleIdx_vec_of_lt n hn (by omega)
  · simp only [hi, ↓reduceDIte]
    by_cases hn_eq : i.val = n
    · simp only [hn_eq, ↓reduceIte]; exact typeDRootEquiv_typeDBeta n hn
    · simp only [hn_eq, ↓reduceIte]
      have hvec := typeDSimpleIdx_vec_of_lt n hn (k := i.val - 1) (by omega)
      have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin (2 * n)) = ⟨i.val, i.isLt⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hvec, hidx]

private lemma dotProduct_eVec_sub (m : ℕ) (a b c d : Fin m) :
    (eVec a - eVec b) ⬝ᵥ (eVec c - eVec d) =
      (if a = c then (1 : ℤ) else 0) - (if a = d then 1 else 0) -
        ((if b = c then 1 else 0) - (if b = d then 1 else 0)) := by
  simp only [eVec, sub_dotProduct, dotProduct_sub, single_dotProduct, Pi.single_apply]
  ring

private lemma dotProduct_eVec_add_sub (m : ℕ) (a b c d : Fin m) :
    (eVec a + eVec b) ⬝ᵥ (eVec c - eVec d) =
      (if a = c then (1 : ℤ) else 0) - (if a = d then 1 else 0) +
        ((if b = c then 1 else 0) - (if b = d then 1 else 0)) := by
  simp only [eVec, add_dotProduct, dotProduct_sub, single_dotProduct, Pi.single_apply]
  ring

private lemma dotProduct_eVec_sub_add (m : ℕ) (a b c d : Fin m) :
    (eVec a - eVec b) ⬝ᵥ (eVec c + eVec d) =
      (if a = c then (1 : ℤ) else 0) + (if a = d then 1 else 0) -
        ((if b = c then 1 else 0) + (if b = d then 1 else 0)) := by
  simp only [eVec, sub_dotProduct, dotProduct_add, single_dotProduct, Pi.single_apply]
  ring

private lemma typeDCarterDotExpr_symm (n : ℕ) (i j : Fin (2 * n)) :
    (if j = i then (2 : ℤ)
      else if (j.val + 1 < n ∧ i.val = j.val + 1) ∨
          (i.val + 1 < n ∧ j.val = i.val + 1) then -1
      else if (j.val = n - 2 ∧ i.val = n) ∨ (i.val = n - 2 ∧ j.val = n) then -1
      else if (j.val = n - 1 ∧ i.val = n + 1) ∨ (i.val = n - 1 ∧ j.val = n + 1) then -1
      else if (j.val = n ∧ i.val = n + 1) ∨ (i.val = n ∧ j.val = n + 1) then 1
      else if (n + 1 ≤ j.val ∧ i.val = j.val + 1) ∨
              (n + 1 ≤ i.val ∧ j.val = i.val + 1) then -1
      else 0) =
    (if i = j then (2 : ℤ)
      else if (i.val + 1 < n ∧ j.val = i.val + 1) ∨
          (j.val + 1 < n ∧ i.val = j.val + 1) then -1
      else if (i.val = n - 2 ∧ j.val = n) ∨ (j.val = n - 2 ∧ i.val = n) then -1
      else if (i.val = n - 1 ∧ j.val = n + 1) ∨ (j.val = n - 1 ∧ i.val = n + 1) then -1
      else if (i.val = n ∧ j.val = n + 1) ∨ (j.val = n ∧ i.val = n + 1) then 1
      else if (n + 1 ≤ i.val ∧ j.val = i.val + 1) ∨
              (n + 1 ≤ j.val ∧ i.val = j.val + 1) then -1
      else 0) := by
  have e0 : (j = i) = (i = j) := propext eq_comm
  have e1 : ((j.val + 1 < n ∧ i.val = j.val + 1) ∨ (i.val + 1 < n ∧ j.val = i.val + 1)) =
      ((i.val + 1 < n ∧ j.val = i.val + 1) ∨ (j.val + 1 < n ∧ i.val = j.val + 1)) :=
    propext or_comm
  have e2 : ((j.val = n - 2 ∧ i.val = n) ∨ (i.val = n - 2 ∧ j.val = n)) =
      ((i.val = n - 2 ∧ j.val = n) ∨ (j.val = n - 2 ∧ i.val = n)) := propext or_comm
  have e3 : ((j.val = n - 1 ∧ i.val = n + 1) ∨ (i.val = n - 1 ∧ j.val = n + 1)) =
      ((i.val = n - 1 ∧ j.val = n + 1) ∨ (j.val = n - 1 ∧ i.val = n + 1)) := propext or_comm
  have e4 : ((j.val = n ∧ i.val = n + 1) ∨ (i.val = n ∧ j.val = n + 1)) =
      ((i.val = n ∧ j.val = n + 1) ∨ (j.val = n ∧ i.val = n + 1)) := propext or_comm
  have e5 : ((n + 1 ≤ j.val ∧ i.val = j.val + 1) ∨ (n + 1 ≤ i.val ∧ j.val = i.val + 1)) =
      ((n + 1 ≤ i.val ∧ j.val = i.val + 1) ∨ (n + 1 ≤ j.val ∧ i.val = j.val + 1)) :=
    propext or_comm
  simp only [e0, e1, e2, e3, e4, e5]

private lemma typeDCarterIdx_dotProduct_lt (n : ℕ) (hn : 2 ≤ n) {i j : Fin (2 * n)}
    (hij : i.val < j.val) :
    (typeDRootEquiv (2 * n) (by omega) (typeDCarterIdx n hn i)).1 ⬝ᵥ
        (typeDRootEquiv (2 * n) (by omega) (typeDCarterIdx n hn j)).1 =
      if i = j then 2
      else if (i.val + 1 < n ∧ j.val = i.val + 1) ∨ (j.val + 1 < n ∧ i.val = j.val + 1) then -1
      else if (i.val = n - 2 ∧ j.val = n) ∨ (j.val = n - 2 ∧ i.val = n) then -1
      else if (i.val = n - 1 ∧ j.val = n + 1) ∨ (j.val = n - 1 ∧ i.val = n + 1) then -1
      else if (i.val = n ∧ j.val = n + 1) ∨ (j.val = n ∧ i.val = n + 1) then 1
      else if (n + 1 ≤ i.val ∧ j.val = i.val + 1) ∨
              (n + 1 ≤ j.val ∧ i.val = j.val + 1) then -1
      else 0 := by
  have hne : i ≠ j := fun h ↦ absurd (congrArg Fin.val h) hij.ne
  rw [typeDRootEquiv_typeDCarterIdx, typeDRootEquiv_typeDCarterIdx]
  simp only [hne, ↓reduceIte]
  rcases lt_trichotomy i.val n with hi | hi | hi <;>
    rcases lt_trichotomy j.val n with hj | hj | hj
  · conv_lhs => simp only [hi, hj, ↓reduceDIte]
    rw [dotProduct_eVec_sub]
    have h2 : ¬ ((i.val = n - 2 ∧ j.val = n) ∨ (j.val = n - 2 ∧ i.val = n)) := by omega
    have h3 : ¬ ((i.val = n - 1 ∧ j.val = n + 1) ∨ (j.val = n - 1 ∧ i.val = n + 1)) := by omega
    have h4 : ¬ ((i.val = n ∧ j.val = n + 1) ∨ (j.val = n ∧ i.val = n + 1)) := by omega
    have h5 : ¬ ((n + 1 ≤ i.val ∧ j.val = i.val + 1) ∨
        (n + 1 ≤ j.val ∧ i.val = j.val + 1)) := by omega
    simp only [h2, h3, h4, h5, ↓reduceIte, Fin.ext_iff]
    split_ifs <;> omega
  · conv_lhs => simp only [hi, hj, lt_irrefl, ↓reduceDIte, ↓reduceIte]
    rw [dotProduct_eVec_sub_add]
    have h1 : ¬ ((i.val + 1 < n ∧ j.val = i.val + 1) ∨
        (j.val + 1 < n ∧ i.val = j.val + 1)) := by omega
    have h3 : ¬ ((i.val = n - 1 ∧ j.val = n + 1) ∨ (j.val = n - 1 ∧ i.val = n + 1)) := by omega
    have h4 : ¬ ((i.val = n ∧ j.val = n + 1) ∨ (j.val = n ∧ i.val = n + 1)) := by omega
    have h5 : ¬ ((n + 1 ≤ i.val ∧ j.val = i.val + 1) ∨
        (n + 1 ≤ j.val ∧ i.val = j.val + 1)) := by omega
    simp only [h1, h3, h4, h5, ↓reduceIte, Fin.ext_iff]
    split_ifs <;> omega
  · conv_lhs =>
      simp only [hi, show ¬ j.val < n by omega, show j.val ≠ n by omega, ↓reduceDIte, ↓reduceIte]
    rw [dotProduct_eVec_sub]
    have h1 : ¬ ((i.val + 1 < n ∧ j.val = i.val + 1) ∨
        (j.val + 1 < n ∧ i.val = j.val + 1)) := by omega
    have h2 : ¬ ((i.val = n - 2 ∧ j.val = n) ∨ (j.val = n - 2 ∧ i.val = n)) := by omega
    have h4 : ¬ ((i.val = n ∧ j.val = n + 1) ∨ (j.val = n ∧ i.val = n + 1)) := by omega
    have h5 : ¬ ((n + 1 ≤ i.val ∧ j.val = i.val + 1) ∨
        (n + 1 ≤ j.val ∧ i.val = j.val + 1)) := by omega
    simp only [h1, h2, h4, h5, ↓reduceIte, Fin.ext_iff]
    split_ifs <;> omega
  · omega
  · omega
  · conv_lhs =>
      simp only [hi, lt_irrefl, show ¬ j.val < n by omega, show j.val ≠ n by omega,
        ↓reduceDIte, ↓reduceIte]
    rw [dotProduct_eVec_add_sub]
    have h1 : ¬ ((i.val + 1 < n ∧ j.val = i.val + 1) ∨
        (j.val + 1 < n ∧ i.val = j.val + 1)) := by omega
    have h2 : ¬ ((i.val = n - 2 ∧ j.val = n) ∨ (j.val = n - 2 ∧ i.val = n)) := by omega
    have h3 : ¬ ((i.val = n - 1 ∧ j.val = n + 1) ∨ (j.val = n - 1 ∧ i.val = n + 1)) := by omega
    have h5 : ¬ ((n + 1 ≤ i.val ∧ j.val = i.val + 1) ∨
        (n + 1 ≤ j.val ∧ i.val = j.val + 1)) := by omega
    simp only [h1, h2, h3, h5, ↓reduceIte, Fin.ext_iff]
    split_ifs <;> omega
  · omega
  · omega
  · conv_lhs =>
      simp only [show ¬ i.val < n by omega, show ¬ j.val < n by omega,
        show i.val ≠ n by omega, show j.val ≠ n by omega, ↓reduceDIte, ↓reduceIte]
    rw [dotProduct_eVec_sub]
    have h1 : ¬ ((i.val + 1 < n ∧ j.val = i.val + 1) ∨
        (j.val + 1 < n ∧ i.val = j.val + 1)) := by omega
    have h2 : ¬ ((i.val = n - 2 ∧ j.val = n) ∨ (j.val = n - 2 ∧ i.val = n)) := by omega
    have h3 : ¬ ((i.val = n - 1 ∧ j.val = n + 1) ∨ (j.val = n - 1 ∧ i.val = n + 1)) := by omega
    have h4 : ¬ ((i.val = n ∧ j.val = n + 1) ∨ (j.val = n ∧ i.val = n + 1)) := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte, Fin.ext_iff]
    split_ifs <;> omega

private lemma typeDCarterIdx_dotProduct (n : ℕ) (hn : 2 ≤ n) (i j : Fin (2 * n)) :
    (typeDRootEquiv (2 * n) (by omega) (typeDCarterIdx n hn i)).1 ⬝ᵥ
        (typeDRootEquiv (2 * n) (by omega) (typeDCarterIdx n hn j)).1 =
      if i = j then 2
      else if (i.val + 1 < n ∧ j.val = i.val + 1) ∨ (j.val + 1 < n ∧ i.val = j.val + 1) then -1
      else if (i.val = n - 2 ∧ j.val = n) ∨ (j.val = n - 2 ∧ i.val = n) then -1
      else if (i.val = n - 1 ∧ j.val = n + 1) ∨ (j.val = n - 1 ∧ i.val = n + 1) then -1
      else if (i.val = n ∧ j.val = n + 1) ∨ (j.val = n ∧ i.val = n + 1) then 1
      else if (n + 1 ≤ i.val ∧ j.val = i.val + 1) ∨
              (n + 1 ≤ j.val ∧ i.val = j.val + 1) then -1
      else 0 := by
  rcases lt_trichotomy i.val j.val with hij | hij | hji
  · exact typeDCarterIdx_dotProduct_lt n hn hij
  · have heq : i = j := Fin.ext hij
    subst heq
    rw [typeDRootEquiv_typeDCarterIdx]
    simp only [↓reduceIte]
    by_cases hi1 : i.val < n
    · simp only [hi1, ↓reduceDIte]
      rw [dotProduct_eVec_sub]
      have hne : (⟨i.val, by omega⟩ : Fin (2 * n)) ≠ ⟨i.val + 1, by omega⟩ := by
        simp [Fin.ext_iff]
      simp [hne, hne.symm]
    · simp only [hi1, ↓reduceDIte]
      by_cases hin : i.val = n
      · simp only [hin, ↓reduceIte]
        have hne : (⟨n - 1, by omega⟩ : Fin (2 * n)) ≠ ⟨n, by omega⟩ := by
          simp [Fin.ext_iff]; omega
        simp [eVec, dotProduct_add, hne, hne.symm]
      · simp only [hin, ↓reduceIte]
        rw [dotProduct_eVec_sub]
        have hne : (⟨i.val - 1, by omega⟩ : Fin (2 * n)) ≠ ⟨i.val, by omega⟩ := by
          simp [Fin.ext_iff]; omega
        simp [hne, hne.symm]
  · rw [dotProduct_comm, typeDCarterIdx_dotProduct_lt n hn hji, typeDCarterDotExpr_symm]

private lemma typeDCarterIdx_ortho_of_eq (n : ℕ) (hn : 2 ≤ n) {i j : Fin (2 * n)}
    (hij : i ≠ j) (hs : typeDCarterIsPlus n i = typeDCarterIsPlus n j) :
    (typeDRootSystem n hn).pairing (typeDCarterIdx n hn i) (typeDCarterIdx n hn j) = 0 := by
  rw [typeDRootSystem_pairing_eq_dotProduct, typeDCarterIdx_dotProduct]
  rw [typeDCarterIsPlus_def, typeDCarterIsPlus_def] at hs
  have c1 : ¬ ((i.val + 1 < n ∧ j.val = i.val + 1) ∨
      (j.val + 1 < n ∧ i.val = j.val + 1)) := by
    intro h
    have hi : i.val < n := by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hj : j.val < n := by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    simp only [hi, hj, ↓reduceIte, decide_eq_decide] at hs
    omega
  have c2 : ¬ ((i.val = n - 2 ∧ j.val = n) ∨ (j.val = n - 2 ∧ i.val = n)) := by
    rintro (⟨hi, hj⟩ | ⟨hj, hi⟩) <;>
      · simp only [hi, hj, show n - 2 < n by omega, show ¬ n < n by omega, ↓reduceIte,
          decide_eq_decide] at hs
        omega
  have c3 : ¬ ((i.val = n - 1 ∧ j.val = n + 1) ∨ (j.val = n - 1 ∧ i.val = n + 1)) := by
    rintro (⟨hi, hj⟩ | ⟨hj, hi⟩) <;>
      · simp only [hi, hj, show n - 1 < n by omega, show ¬ n + 1 < n by omega,
          show n + 1 ≠ n by omega, ↓reduceIte, decide_eq_decide] at hs
        omega
  have c4 : ¬ ((i.val = n ∧ j.val = n + 1) ∨ (j.val = n ∧ i.val = n + 1)) := by
    rintro (⟨hi, hj⟩ | ⟨hj, hi⟩) <;>
      · simp only [hi, hj, show ¬ n < n by omega, show ¬ n + 1 < n by omega,
          show n + 1 ≠ n by omega, ↓reduceIte, decide_eq_decide] at hs
        omega
  have c5 : ¬ ((n + 1 ≤ i.val ∧ j.val = i.val + 1) ∨
      (n + 1 ≤ j.val ∧ i.val = j.val + 1)) := by
    intro h
    have hi1 : ¬ i.val < n := by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hi2 : i.val ≠ n := by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hj1 : ¬ j.val < n := by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hj2 : j.val ≠ n := by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    simp only [hi1, hi2, hj1, hj2, ↓reduceIte, decide_eq_decide] at hs
    omega
  simp only [hij, c1, c2, c3, c4, c5, ↓reduceIte, Int.cast_zero]

private lemma list_prod_insert_comm {G : Type*} [Monoid G] (l₁ l₂ : List G) (a : G)
    (hcomm : ∀ b ∈ l₂, Commute a b) :
    (l₁ ++ a :: l₂).prod = (l₁ ++ l₂).prod * a := by
  have hcomm_prod : Commute a l₂.prod := Commute.list_prod_right _ _ hcomm
  rw [List.prod_append, List.prod_cons, hcomm_prod.eq, ← mul_assoc, ← List.prod_append]

private lemma list_prod_insert_comm_left {G : Type*} [Monoid G] (l₁ l₂ : List G) (a : G)
    (hcomm : ∀ b ∈ l₁, Commute b a) :
    (l₁ ++ a :: l₂).prod = a * (l₁ ++ l₂).prod := by
  have hcomm_prod : Commute l₁.prod a := Commute.list_prod_left _ _ hcomm
  rw [List.prod_append, List.prod_cons, ← mul_assoc, hcomm_prod.eq, mul_assoc, ← List.prod_append]

private lemma list_pairwise_lt_eq_of_mem_iff {α : Type*} [LinearOrder α] :
    ∀ l₁ l₂ : List α, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by simpa using (h b).mpr (by simp)
  | a :: _, [], _, _, h => by simpa using (h a).mp (by simp)
  | a :: t₁, b :: t₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have ha : a ∈ b :: t₂ := (h a).mp (by simp)
    have hb : b ∈ a :: t₁ := (h b).mpr (by simp)
    have hab : a = b := by
      rcases List.mem_cons.mp ha with rfl | ha'
      · rfl
      · rcases List.mem_cons.mp hb with hba | hb'
        · exact hba.symm
        · exact absurd (lt_trans (h₂.1 a ha') (h₁.1 b hb')) (lt_irrefl b)
    subst hab
    congr 1
    refine list_pairwise_lt_eq_of_mem_iff t₁ t₂ h₁.2 h₂.2 fun x ↦ ?_
    constructor <;> intro hx
    · have hne : a ≠ x := (h₁.1 x hx).ne
      rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem a hx)) with rfl | hx'
      · exact absurd rfl hne
      · exact hx'
    · have hne : a ≠ x := (h₂.1 x hx).ne
      rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem a hx)) with rfl | hx'
      · exact absurd rfl hne
      · exact hx'

private lemma pairwise_lt_finRange (m : ℕ) : (List.finRange m).Pairwise (· < ·) := by
  have h : List.finRange m = List.ofFn (fun i : Fin m ↦ i) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [h]
  exact List.pairwise_ofFn.mpr fun _ _ hij ↦ hij

private lemma list_filter_finRange_eq_ofFn {m r : ℕ} (p : Fin m → Bool)
    (φ : Fin r → Fin m) (hmono : StrictMono φ)
    (hiff : ∀ i : Fin m, p i = true ↔ ∃ k : Fin r, φ k = i) :
    (List.finRange m).filter p = List.ofFn φ := by
  refine list_pairwise_lt_eq_of_mem_iff _ _
    ((pairwise_lt_finRange m).filter _)
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ hmono hij) fun x ↦ ?_
  simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_ofFn]
  exact hiff x

private lemma list_ofFn_split {r₁ r₂ : ℕ} {α : Type*} (f : Fin (r₁ + r₂) → α) :
    List.ofFn f =
      List.ofFn (fun k : Fin r₁ ↦ f (Fin.castAdd r₂ k)) ++
        List.ofFn (fun k : Fin r₂ ↦ f (Fin.natAdd r₁ k)) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
  split_ifs with hlt
  · simp [Fin.castAdd]
  · congr 1
    exact Fin.ext (by dsimp [Fin.natAdd]; omega)

private lemma filter_typeDCarter_eq (n : ℕ) (hn : 2 ≤ n) :
    (((List.finRange (2 * n)).filter fun i ↦ typeDCarterIsPlus n i).map
        fun i ↦ weylGroup.ofIdx (typeDRootSystem n hn) (typeDCarterIdx n hn i)).prod *
      (((List.finRange (2 * n)).filter fun i ↦ !typeDCarterIsPlus n i).map
        fun i ↦ weylGroup.ofIdx (typeDRootSystem n hn) (typeDCarterIdx n hn i)).prod =
      typeDSigma n hn := by
  let f : Fin (2 * n) → (typeDRootSystem n hn).weylGroup :=
    fun i ↦ weylGroup.ofIdx (typeDRootSystem n hn) (typeDCarterIdx n hn i)
  let gEven : Fin n → (typeDRootSystem n hn).weylGroup :=
    fun k ↦ weylGroup.ofIdx (typeDRootSystem n hn) (typeDSimpleIdx n hn ⟨2 * k.val, by omega⟩)
  let gOdd : Fin (n - 1) → (typeDRootSystem n hn).weylGroup :=
    fun k ↦ weylGroup.ofIdx (typeDRootSystem n hn) (typeDSimpleIdx n hn ⟨2 * k.val + 1, by omega⟩)
  let bRefl := weylGroup.ofIdx (typeDRootSystem n hn) (typeDBeta n hn)
  have hsplit : ∀ (p : Fin (2 * n) → Bool),
      ((List.finRange (2 * n)).filter p).map f =
        (((List.finRange (2 * n)).filter fun i ↦ decide (i.val < n) && p i).map f) ++
        (((List.finRange (2 * n)).filter fun i ↦ decide (i.val = n) && p i).map f) ++
        (((List.finRange (2 * n)).filter fun i ↦ decide (n < i.val) && p i).map f) := by
    intro p
    rw [← List.map_append, ← List.map_append]
    congr 1
    refine list_pairwise_lt_eq_of_mem_iff _ _ ((pairwise_lt_finRange (2 * n)).filter _) ?_ ?_
    · have hc1 : List.Pairwise (· < ·)
          ((List.finRange (2 * n)).filter fun i ↦ decide (i.val < n) && p i) :=
        (pairwise_lt_finRange (2 * n)).filter _
      have hc2 : List.Pairwise (· < ·)
          ((List.finRange (2 * n)).filter fun i ↦ decide (i.val = n) && p i) :=
        (pairwise_lt_finRange (2 * n)).filter _
      have hc3 : List.Pairwise (· < ·)
          ((List.finRange (2 * n)).filter fun i ↦ decide (n < i.val) && p i) :=
        (pairwise_lt_finRange (2 * n)).filter _
      refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hc1, hc2, fun a ha b hb ↦ ?_⟩,
        hc3, fun a ha b hb ↦ ?_⟩
      · simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
          decide_eq_true_eq] at ha hb
        exact Fin.lt_def.mpr (by omega)
      · simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
          decide_eq_true_eq] at ha hb
        rcases ha with ha | ha <;> exact Fin.lt_def.mpr (by omega)
    · intro x
      cases hpx : p x
      · simp [List.mem_append, hpx]
      · simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and, hpx,
          Bool.and_true, decide_eq_true_eq, true_iff]
        rcases lt_trichotomy x.val n with h | h | h <;> simp [h]
  have hfn_lt : ∀ {k : ℕ} (hk : k < n), f ⟨k, by omega⟩ =
      weylGroup.ofIdx (typeDRootSystem n hn) (typeDSimpleIdx n hn ⟨k, by omega⟩) :=
    fun hk ↦ by dsimp only [f]; rw [typeDCarterIdx_lt n hn hk]
  have hfn_gt : ∀ {k : ℕ} (hk1 : n < k) (hk2 : k < 2 * n), f ⟨k, hk2⟩ =
      weylGroup.ofIdx (typeDRootSystem n hn) (typeDSimpleIdx n hn ⟨k - 1, by omega⟩) :=
    fun hk1 hk2 ↦ by dsimp only [f]; rw [typeDCarterIdx_gt n hn hk1 hk2]
  have hfn_eq : f ⟨n, by omega⟩ = bRefl := by
    dsimp only [f, bRefl]; rw [typeDCarterIdx_n n hn]
  have heven_all :
      (((List.finRange (2 * n)).filter fun i ↦
          decide (i.val < n) && typeDCarterIsPlus n i).map f) ++
      (((List.finRange (2 * n)).filter fun i ↦
          decide (n < i.val) && typeDCarterIsPlus n i).map f) =
        List.ofFn gEven := by
    let φ₁ : Fin ((n + 1) / 2) → Fin (2 * n) := fun k ↦ ⟨2 * k.val, by omega⟩
    let φ₂ : Fin (n / 2) → Fin (2 * n) := fun k ↦ ⟨2 * ((n + 1) / 2 + k.val) + 1, by omega⟩
    have hf1 : (List.finRange (2 * n)).filter
        (fun i ↦ decide (i.val < n) && typeDCarterIsPlus n i) = List.ofFn φ₁ := by
      refine list_filter_finRange_eq_ofFn _ φ₁
        (fun _ _ h ↦ Fin.lt_def.mpr (by dsimp [φ₁]; omega)) ?_
      intro i
      simp only [Bool.and_eq_true, decide_eq_true_eq, typeDCarterIsPlus_def]
      constructor
      · rintro ⟨hlt, hp⟩
        simp only [hlt, ↓reduceIte, decide_eq_true_eq] at hp
        exact ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp [φ₁]; omega)⟩
      · rintro ⟨k, rfl⟩
        refine ⟨by dsimp [φ₁]; omega, ?_⟩
        have hk : (φ₁ k).val < n := by dsimp [φ₁]; omega
        simp only [hk, ↓reduceIte, decide_eq_true_eq]
        dsimp [φ₁]; omega
    have hf2 : (List.finRange (2 * n)).filter
        (fun i ↦ decide (n < i.val) && typeDCarterIsPlus n i) = List.ofFn φ₂ := by
      refine list_filter_finRange_eq_ofFn _ φ₂
        (fun _ _ h ↦ Fin.lt_def.mpr (by dsimp [φ₂]; omega)) ?_
      intro i
      simp only [Bool.and_eq_true, decide_eq_true_eq, typeDCarterIsPlus_def]
      constructor
      · rintro ⟨hgt, hp⟩
        have h1 : ¬ i.val < n := by omega
        have h2 : i.val ≠ n := by omega
        simp only [h1, h2, ↓reduceIte, decide_eq_true_eq] at hp
        exact ⟨⟨(i.val - 1) / 2 - (n + 1) / 2, by omega⟩, Fin.ext (by dsimp [φ₂]; omega)⟩
      · rintro ⟨k, rfl⟩
        refine ⟨by dsimp [φ₂]; omega, ?_⟩
        have h1 : ¬ (φ₂ k).val < n := by dsimp [φ₂]; omega
        have h2 : (φ₂ k).val ≠ n := by dsimp [φ₂]; omega
        simp only [h1, h2, ↓reduceIte, decide_eq_true_eq]
        dsimp [φ₂]; omega
    have hsplitn : (n + 1) / 2 + n / 2 = n := by omega
    rw [hf1, hf2, List.map_ofFn, List.map_ofFn]
    have hcast := list_ofFn_split (fun k : Fin ((n + 1) / 2 + n / 2) ↦ gEven (Fin.cast hsplitn k))
    have heq_ofFn : List.ofFn gEven =
        List.ofFn (fun k : Fin ((n + 1) / 2 + n / 2) ↦ gEven (Fin.cast hsplitn k)) := by
      refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hsplitn])
        fun idx h₁ h₂ ↦ ?_
      simp only [List.getElem_ofFn, Fin.cast_mk]
    rw [heq_ofFn, hcast]
    congr 1
    · refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn]) fun idx h₁ h₂ ↦ ?_
      rw [List.length_ofFn] at h₁
      simp only [List.getElem_ofFn, Function.comp_def, φ₁]
      rw [hfn_lt (by omega)]
      congr 1
    · refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn]) fun idx h₁ h₂ ↦ ?_
      rw [List.length_ofFn] at h₁
      simp only [List.getElem_ofFn, Function.comp_def, φ₂]
      rw [hfn_gt (by omega) (by omega)]
      congr 1
  have hodd_all :
      (((List.finRange (2 * n)).filter fun i ↦
          decide (i.val < n) && !typeDCarterIsPlus n i).map f) ++
      (((List.finRange (2 * n)).filter fun i ↦
          decide (n < i.val) && !typeDCarterIsPlus n i).map f) =
        List.ofFn gOdd := by
    let ψ₁ : Fin (n / 2) → Fin (2 * n) := fun k ↦ ⟨2 * k.val + 1, by omega⟩
    let ψ₂ : Fin (n - 1 - n / 2) → Fin (2 * n) := fun k ↦ ⟨2 * (n / 2 + k.val) + 2, by omega⟩
    have hf1 : (List.finRange (2 * n)).filter
        (fun i ↦ decide (i.val < n) && !typeDCarterIsPlus n i) = List.ofFn ψ₁ := by
      refine list_filter_finRange_eq_ofFn _ ψ₁
        (fun _ _ h ↦ Fin.lt_def.mpr (by dsimp [ψ₁]; omega)) ?_
      intro i
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', typeDCarterIsPlus_def]
      constructor
      · rintro ⟨hlt, hp⟩
        simp only [hlt, ↓reduceIte, decide_eq_false_iff_not] at hp
        exact ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp [ψ₁]; omega)⟩
      · rintro ⟨k, rfl⟩
        refine ⟨by dsimp [ψ₁]; omega, ?_⟩
        have hk : (ψ₁ k).val < n := by dsimp [ψ₁]; omega
        simp only [hk, ↓reduceIte, decide_eq_false_iff_not]
        dsimp [ψ₁]; omega
    have hf2 : (List.finRange (2 * n)).filter
        (fun i ↦ decide (n < i.val) && !typeDCarterIsPlus n i) = List.ofFn ψ₂ := by
      refine list_filter_finRange_eq_ofFn _ ψ₂
        (fun _ _ h ↦ Fin.lt_def.mpr (by dsimp [ψ₂]; omega)) ?_
      intro i
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', typeDCarterIsPlus_def]
      constructor
      · rintro ⟨hgt, hp⟩
        have h1 : ¬ i.val < n := by omega
        have h2 : i.val ≠ n := by omega
        simp only [h1, h2, ↓reduceIte, decide_eq_false_iff_not] at hp
        exact ⟨⟨(i.val - 2) / 2 - n / 2, by omega⟩, Fin.ext (by dsimp [ψ₂]; omega)⟩
      · rintro ⟨k, rfl⟩
        refine ⟨by dsimp [ψ₂]; omega, ?_⟩
        have h1 : ¬ (ψ₂ k).val < n := by dsimp [ψ₂]; omega
        have h2 : (ψ₂ k).val ≠ n := by dsimp [ψ₂]; omega
        simp only [h1, h2, ↓reduceIte, decide_eq_false_iff_not]
        dsimp [ψ₂]; omega
    have hsplitn : n / 2 + (n - 1 - n / 2) = n - 1 := by omega
    rw [hf1, hf2, List.map_ofFn, List.map_ofFn]
    have hcast :=
      list_ofFn_split (fun k : Fin (n / 2 + (n - 1 - n / 2)) ↦ gOdd (Fin.cast hsplitn k))
    have heq_ofFn : List.ofFn gOdd =
        List.ofFn (fun k : Fin (n / 2 + (n - 1 - n / 2)) ↦ gOdd (Fin.cast hsplitn k)) := by
      refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hsplitn])
        fun idx h₁ h₂ ↦ ?_
      simp only [List.getElem_ofFn, Fin.cast_mk]
    rw [heq_ofFn, hcast]
    congr 1
    · refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn]) fun idx h₁ h₂ ↦ ?_
      rw [List.length_ofFn] at h₁
      simp only [List.getElem_ofFn, Function.comp_def, ψ₁]
      rw [hfn_lt (by omega)]
      congr 1
    · refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn]) fun idx h₁ h₂ ↦ ?_
      rw [List.length_ofFn] at h₁
      simp only [List.getElem_ofFn, Function.comp_def, ψ₂]
      rw [hfn_gt (by omega) (by omega)]
      congr 1
  rw [hsplit (typeDCarterIsPlus n), hsplit (fun i ↦ !typeDCarterIsPlus n i)]
  by_cases hn_odd : n % 2 = 1
  · have hmid_pos : (List.finRange (2 * n)).filter
        (fun i ↦ decide (i.val = n) && typeDCarterIsPlus n i) = [⟨n, by omega⟩] := by
      refine list_filter_finRange_eq_ofFn _ (fun _ : Fin 1 ↦ ⟨n, by omega⟩)
        (fun a b h ↦ by omega) fun i ↦ ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq, typeDCarterIsPlus_def]
      constructor
      · rintro ⟨hi, _⟩; exact ⟨0, Fin.ext hi.symm⟩
      · rintro ⟨_, rfl⟩
        refine ⟨rfl, ?_⟩
        simp [hn_odd]
    have hmid_neg : (List.finRange (2 * n)).filter
        (fun i ↦ decide (i.val = n) && !typeDCarterIsPlus n i) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i _ h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', typeDCarterIsPlus_def] at h
      obtain ⟨hi, hp⟩ := h
      simp [hi, hn_odd] at hp
    rw [hmid_pos, hmid_neg, List.map_singleton, List.map_nil, List.append_nil, hfn_eq]
    have hcomm : ∀ b ∈ ((List.finRange (2 * n)).filter
        (fun i ↦ decide (n < i.val) && typeDCarterIsPlus n i)).map f, Commute bRefl b := by
      intro b hb
      rw [List.mem_map] at hb
      obtain ⟨i, hi, rfl⟩ := hb
      simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq, typeDCarterIsPlus_def] at hi
      rcases hi with ⟨hi_gt, hi_p⟩
      have h1 : ¬ i.val < n := by omega
      have h2 : i.val ≠ n := by omega
      simp only [h1, h2, ↓reduceIte, decide_eq_true_eq] at hi_p
      rw [hfn_gt hi_gt i.isLt]
      have h2k : i.val - 1 = 2 * ((i.val - 1) / 2) := by omega
      rw [show (⟨i.val - 1, by omega⟩ : Fin (2 * n)) =
          ⟨2 * (⟨(i.val - 1) / 2, by omega⟩ : Fin n).val, by omega⟩ from
        Fin.ext (by dsimp; omega)]
      exact weylGroup.commute_ofIdx_of_isOrthogonal (P := typeDRootSystem n hn)
        (isOrthogonal_typeDBeta_even_of_odd n hn (Nat.odd_iff.mpr hn_odd)
          ⟨(i.val - 1) / 2, by omega⟩)
    rw [List.append_assoc, List.singleton_append, list_prod_insert_comm _ _ _ hcomm,
      heven_all, hodd_all, typeDSigma_def, typeDSigmaPlus_def, typeDSigmaMinus_def]
  · have hn_even : Even n := Nat.even_iff.mpr (by omega)
    have hmid_pos : (List.finRange (2 * n)).filter
        (fun i ↦ decide (i.val = n) && typeDCarterIsPlus n i) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i _ h
      simp only [Bool.and_eq_true, decide_eq_true_eq, typeDCarterIsPlus_def] at h
      obtain ⟨hi, hp⟩ := h
      simp [hi, hn_odd] at hp
    have hmid_neg : (List.finRange (2 * n)).filter
        (fun i ↦ decide (i.val = n) && !typeDCarterIsPlus n i) = [⟨n, by omega⟩] := by
      refine list_filter_finRange_eq_ofFn _ (fun _ : Fin 1 ↦ ⟨n, by omega⟩)
        (fun a b h ↦ by omega) fun i ↦ ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', typeDCarterIsPlus_def]
      constructor
      · rintro ⟨hi, _⟩; exact ⟨0, Fin.ext hi.symm⟩
      · rintro ⟨_, rfl⟩
        refine ⟨rfl, ?_⟩
        simp [hn_odd]
    rw [hmid_pos, hmid_neg, List.map_nil, List.append_nil, List.map_singleton, hfn_eq, heven_all]
    have hcomm : ∀ b ∈ ((List.finRange (2 * n)).filter
        (fun i ↦ decide (i.val < n) && !typeDCarterIsPlus n i)).map f, Commute b bRefl := by
      intro b hb
      rw [List.mem_map] at hb
      obtain ⟨i, hi, rfl⟩ := hb
      simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq, Bool.not_eq_true', typeDCarterIsPlus_def] at hi
      rcases hi with ⟨hi_lt, hi_p⟩
      simp only [hi_lt, ↓reduceIte, decide_eq_false_iff_not] at hi_p
      rw [hfn_lt hi_lt]
      have h2k : i.val = 2 * (i.val / 2) + 1 := by omega
      rw [show (⟨i.val, by omega⟩ : Fin (2 * n)) =
          ⟨2 * (⟨i.val / 2, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ from
        Fin.ext (by dsimp; omega)]
      exact (weylGroup.commute_ofIdx_of_isOrthogonal (P := typeDRootSystem n hn)
        (isOrthogonal_typeDBeta_odd_of_even n hn hn_even ⟨i.val / 2, by omega⟩)).symm
    rw [List.append_assoc, List.singleton_append, list_prod_insert_comm_left _ _ _ hcomm,
      hodd_all, ← mul_assoc, typeDSigma_def, typeDSigmaPlus_def, typeDSigmaMinus_def]

/-- The repaired `CarterRoots` decomposition for `typeDSigma n hn` in $D_{2n}$ ($n \ge 2$), with
$c_\beta = (-1)^{n+1}$ (`JPA-Toda-mathematics-revised.tex:434`). -/
noncomputable def typeDCarterRoots (n : ℕ) (hn : 2 ≤ n) :
    CarterRoots (typeDRootSystem n hn) (typeDSigma n hn) where
  idx j := typeDCarterIdx n hn (Fin.cast (typeDRank_eq n) j)
  isPlus j := typeDCarterIsPlus n (Fin.cast (typeDRank_eq n) j)
  ortho_of_eq {i j} hij hs := by
    exact typeDCarterIdx_ortho_of_eq n hn (fun h ↦ hij ((Fin.cast_injective _) h)) hs
  prod_eq := by
    have hcast : ∀ p : Fin (2 * n) → Bool,
        ((List.finRange (Module.finrank ℂ (Fin (DynkinType.D (2 * n)).rank → ℂ))).filter
            fun i ↦ p (Fin.cast (typeDRank_eq n) i)).map
          (fun i ↦ weylGroup.ofIdx (typeDRootSystem n hn)
            (typeDCarterIdx n hn (Fin.cast (typeDRank_eq n) i))) =
        ((List.finRange (2 * n)).filter p).map
          (fun i ↦ weylGroup.ofIdx (typeDRootSystem n hn) (typeDCarterIdx n hn i)) := by
      intro p
      have hr : (List.finRange (Module.finrank ℂ (Fin (DynkinType.D (2 * n)).rank → ℂ))).map
          (Fin.cast (typeDRank_eq n)) = List.finRange (2 * n) :=
        List.ext_getElem
          (by rw [List.length_map, List.length_finRange, List.length_finRange, typeDRank_eq])
          fun i h₁ h₂ ↦ Fin.ext (by simp only [List.getElem_map, List.getElem_finRange]; rfl)
      rw [← hr, List.filter_map, List.map_map]
      rfl
    rw [hcast (typeDCarterIsPlus n), hcast (fun i ↦ !typeDCarterIsPlus n i)]
    exact filter_typeDCarter_eq n hn

@[simp] theorem typeDCarterRoots_idx (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 * n)) :
    (typeDCarterRoots n hn).idx (Fin.cast (typeDRank_eq n).symm i) = typeDCarterIdx n hn i := by
  dsimp only [typeDCarterRoots]
  rw [Fin.cast_cast, Fin.cast_eq_self]

@[simp] theorem typeDCarterRoots_isPlus (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 * n)) :
    (typeDCarterRoots n hn).isPlus (Fin.cast (typeDRank_eq n).symm i) =
      typeDCarterIsPlus n i := by
  dsimp only [typeDCarterRoots]
  rw [Fin.cast_cast, Fin.cast_eq_self]

/-- Explicit entries of the Carter matrix $K$ of `typeDCarterRoots n hn`
(`JPA-Toda-mathematics-revised.tex:441-450`), with $K_{n,n+1} = K_{n+1,n} = +1$ (dotted edge) and
all other off-diagonal adjacent edges $-1$. -/
theorem typeDCarterRoots_carterMatrix_apply (n : ℕ) (hn : 2 ≤ n) (i j : Fin (2 * n)) :
    (typeDCarterRoots n hn).carterMatrix (Fin.cast (typeDRank_eq n).symm i)
        (Fin.cast (typeDRank_eq n).symm j) =
      if i = j then (2 : ℂ)
      else if (i.val + 1 < n ∧ j.val = i.val + 1) ∨ (j.val + 1 < n ∧ i.val = j.val + 1) then -1
      else if (i.val = n - 2 ∧ j.val = n) ∨ (j.val = n - 2 ∧ i.val = n) then -1
      else if (i.val = n - 1 ∧ j.val = n + 1) ∨ (j.val = n - 1 ∧ i.val = n + 1) then -1
      else if (i.val = n ∧ j.val = n + 1) ∨ (j.val = n ∧ i.val = n + 1) then 1
      else if (n + 1 ≤ i.val ∧ j.val = i.val + 1) ∨
              (n + 1 ≤ j.val ∧ i.val = j.val + 1) then -1
      else 0 := by
  rw [CarterRoots.carterMatrix_apply, typeDCarterRoots_idx, typeDCarterRoots_idx,
    typeDRootSystem_pairing_eq_dotProduct, typeDCarterIdx_dotProduct]
  split_ifs <;> simp

/-- The unique dotted edge in the Carter diagram of `typeDCarterRoots n hn` connects
$\beta$ (`n`) and $\alpha_{n+1}$ (`n + 1`) (`JPA-Toda-mathematics-revised.tex:428-432`). -/
theorem typeDCarterRoots_isDottedCarterEdge (n : ℕ) (hn : 2 ≤ n) (i j : Fin (2 * n)) :
    (typeDCarterRoots n hn).isDottedCarterEdge (Fin.cast (typeDRank_eq n).symm i)
        (Fin.cast (typeDRank_eq n).symm j) ↔
      (i.val = n ∧ j.val = n + 1) ∨ (j.val = n ∧ i.val = n + 1) := by
  rw [CarterRoots.isDottedCarterEdge_def, typeDCarterRoots_idx, typeDCarterRoots_idx]
  have hpi : (typeDRootSystem n hn).pairingIn ℤ (typeDCarterIdx n hn i) (typeDCarterIdx n hn j) =
      (typeDRootEquiv (2 * n) (by omega) (typeDCarterIdx n hn i)).1 ⬝ᵥ
        (typeDRootEquiv (2 * n) (by omega) (typeDCarterIdx n hn j)).1 := by
    have h1 := (typeDRootSystem n hn).algebraMap_pairingIn ℤ
      (typeDCarterIdx n hn i) (typeDCarterIdx n hn j)
    rw [typeDRootSystem_pairing_eq_dotProduct] at h1
    simp only [eq_intCast] at h1
    exact Int.cast_injective h1
  rw [hpi, typeDCarterIdx_dotProduct, (Fin.cast_injective _).ne_iff]
  split_ifs with h0 h1 h2 h3 h4 h5
  · subst h0; exact ⟨by rintro ⟨_, _⟩; omega, by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega⟩
  · exact ⟨by rintro ⟨_, _⟩; omega, by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega⟩
  · exact ⟨by rintro ⟨_, _⟩; omega, by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega⟩
  · exact ⟨by rintro ⟨_, _⟩; omega, by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega⟩
  · simp only [Int.reduceLT, and_true, ne_eq, h4, iff_true]; rintro rfl; omega
  · exact ⟨by rintro ⟨_, _⟩; omega, by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega⟩
  · exact ⟨by rintro ⟨_, _⟩; omega, by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega⟩

end CarterDecomposition

end Papers.arxiv_2606_23887
