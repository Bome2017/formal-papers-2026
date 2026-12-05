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

public import Papers.arxiv_2606_23887.TypeDCycleDecomp

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement

/-!
# Type-$D_{2n}$ Orbit Representatives and Orbit Count $4n - 2$

This module constructs the $4n - 2$ explicit $\langle \sigma \rangle$-orbit representatives
$\alpha_1, \dots, \alpha_{2n-1}, \beta, \eta_i, \nu_i$ of Lemma `\ref{orbit-lemma}`
(`JPA-Toda-mathematics-revised.tex:356-417`) for $D_{2n}(a_{n-1})$ ($n \ge 2$), proves that they
lie in pairwise distinct cyclic orbits, and concludes that the quotient of the $2(2n)(2n - 1)$ roots
by $\langle \sigma \rangle$ has cardinality $4n - 2$.

## Main declarations

* `Papers.arxiv_2606_23887.typeDEta`: the root $\eta_i = \sum_{t=n-i}^{n} \alpha_t$ for
  $1 \le i \le n - 1$, together with its simple-root sum expansion `typeDEta_root_eq_sum`.
* `Papers.arxiv_2606_23887.typeDNu`: the root $\nu_i = \sum_{t=n-i}^{n} \alpha_t + \alpha_{n+1}$
  for $i = 0$ and $2 \le i \le n - 1$, with simple-root expansion `typeDNu_root_eq_sum`.
* `Papers.arxiv_2606_23887.typeDOrbitRep`: indexed family `Fin (4 * n - 2)` of the $4n - 2$
  explicit orbit representatives.
* `Papers.arxiv_2606_23887.typeDOrbitRep_injective_orbits`,
  `Papers.arxiv_2606_23887.natCard_quotient_typeDSigma`,
  `Papers.arxiv_2606_23887.typeDOrbitRep_card_quotient`,
  `Papers.arxiv_2606_23887.typeDOrbitRep_orbit_cover`,
  `Papers.arxiv_2606_23887.typeDOrbitRepEquivQuotient`: distinctness, orbit count $4n - 2$,
  covering uniqueness, and canonical quotient equivalence under standard Lean axioms.

## Source correspondence

* `\label{orbit-lemma}` (`JPA-Toda-mathematics-revised.tex:356-369,386-417`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_23887

open TauCeti TauCeti.DynkinType RootPairing

private abbrev eVec {m : ℕ} (k : Fin m) : Fin m → ℤ := Pi.single k 1

/-! ### 1. Orbit Representatives $\eta_i$, $\nu_i$, and `typeDOrbitRep` -/

section OrbitRepresentatives

/-- The orbit representative `\eta_i = \sum_{t=n-i}^{n} \alpha_t = e_{n-i} - e_{n+1}` (`1`-based)
for `1 ≤ i ≤ n - 1` (`e_{n-1-i} - e_n` in `0`-based coordinates). -/
noncomputable def typeDEta (n : ℕ) (hn : 2 ≤ n) (i : ℕ) (hi1 : 1 ≤ i) (_hi2 : i ≤ n - 1) :
    Fin (DynkinType.D (2 * n)).numRoots :=
  (typeDRootEquiv (2 * n) (by omega)).symm
    ⟨(Pi.single ⟨n - 1 - i, by omega⟩ (1 : ℤ) : Fin (2 * n) → ℤ) -
        (Pi.single ⟨n, by omega⟩ (1 : ℤ) : Fin (2 * n) → ℤ), by
      have hne : (⟨n - 1 - i, by omega⟩ : Fin (2 * n)) ≠ ⟨n, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      simp [hne, hne.symm]⟩

@[simp] theorem typeDRootEquiv_typeDEta (n : ℕ) (hn : 2 ≤ n) (i : ℕ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) :
    (typeDRootEquiv (2 * n) (by omega) (typeDEta n hn i hi1 hi2)).1 =
      (Pi.single ⟨n - 1 - i, by omega⟩ (1 : ℤ) : Fin (2 * n) → ℤ) -
        (Pi.single ⟨n, by omega⟩ (1 : ℤ) : Fin (2 * n) → ℤ) := by
  rw [typeDEta, Equiv.apply_symm_apply]

/-- Sum expansion `\eta_i = \sum_{t=n-1-i}^{n-1} \alpha_t` in `typeDRootSystem n hn` (`0`-based
indices). -/
theorem typeDEta_root_eq_sum (n : ℕ) (hn : 2 ≤ n) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) :
    (typeDRootSystem n hn).root (typeDEta n hn i hi1 hi2) =
      ∑ t ∈ Finset.Icc (⟨n - 1 - i, by omega⟩ : Fin (2 * n)) ⟨n - 1, by omega⟩,
        (typeDRootSystem n hn).root (typeDSimpleIdx n hn t) := by
  have hIcc : Finset.Icc (⟨n - 1 - i, by omega⟩ : Fin (2 * n)) ⟨n - 1, by omega⟩ =
      Finset.Ico (⟨n - 1 - i, by omega⟩ : Fin (2 * n)) ⟨n, by omega⟩ := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico, Fin.le_def, Fin.lt_def]; omega
  have hvec : (typeDRootEquiv (2 * n) (by omega) (typeDEta n hn i hi1 hi2)).1 =
      ∑ t ∈ Finset.Icc (⟨n - 1 - i, by omega⟩ : Fin (2 * n)) ⟨n - 1, by omega⟩,
        (typeDRootEquiv (2 * n) (by omega) (typeDSimpleIdx n hn t)).1 := by
    simp_rw [typeDRootEquiv_typeDSimpleIdx]
    rw [hIcc, typeDRootEquiv_typeDEta, sum_Ico_typeDSimpleRoot n hn (by omega) (by omega)]
  refine typeDRootSystem_root_eq_of_dotProduct_eq n hn fun j ↦ ?_
  rw [hvec, sum_dotProduct]
  let j' : Fin (DynkinType.D (2 * n)).rank := j
  change _ =
    (∑ t ∈ Finset.Icc (⟨n - 1 - i, by omega⟩ : Fin (2 * n)) ⟨n - 1, by omega⟩,
      (typeDRootSystem n hn).root (typeDSimpleIdx n hn t)) j'
  simp only [Int.cast_sum, Finset.sum_apply]
  simp_rw [← typeDRootSystem_root_apply n hn _ j]
  rfl

/-- The orbit representative `\nu_i = \sum_{t=n-i}^{n} \alpha_t + \alpha_{n+1} = e_{n-i} - e_{n+2}`
(`1`-based) for `i = 0` or `2 ≤ i ≤ n - 1` (`e_{n-1-i} - e_{n+1}` in `0`-based coordinates). -/
noncomputable def typeDNu (n : ℕ) (hn : 2 ≤ n) (i : ℕ) (hi : i = 0 ∨ (2 ≤ i ∧ i ≤ n - 1)) :
    Fin (DynkinType.D (2 * n)).numRoots :=
  (typeDRootEquiv (2 * n) (by omega)).symm
    ⟨(Pi.single ⟨n - 1 - i, by rcases hi with rfl | ⟨_, _⟩ <;> omega⟩ (1 : ℤ) : Fin (2 * n) → ℤ) -
        (Pi.single ⟨n + 1, by omega⟩ (1 : ℤ) : Fin (2 * n) → ℤ), by
      have hne : (⟨n - 1 - i, by omega⟩ : Fin (2 * n)) ≠ ⟨n + 1, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      simp [hne, hne.symm]⟩

@[simp] theorem typeDRootEquiv_typeDNu (n : ℕ) (hn : 2 ≤ n) (i : ℕ)
    (hi : i = 0 ∨ (2 ≤ i ∧ i ≤ n - 1)) :
    (typeDRootEquiv (2 * n) (by omega) (typeDNu n hn i hi)).1 =
      (Pi.single ⟨n - 1 - i, by omega⟩ (1 : ℤ) : Fin (2 * n) → ℤ) -
        (Pi.single ⟨n + 1, by omega⟩ (1 : ℤ) : Fin (2 * n) → ℤ) := by
  rw [typeDNu, Equiv.apply_symm_apply]

/-- Sum expansion `\nu_i = (\sum_{t=n-1-i}^{n-1} \alpha_t) + \alpha_n` in `typeDRootSystem n hn`
(`0`-based indices). -/
theorem typeDNu_root_eq_sum (n : ℕ) (hn : 2 ≤ n) (i : ℕ) (hi : i = 0 ∨ (2 ≤ i ∧ i ≤ n - 1)) :
    (typeDRootSystem n hn).root (typeDNu n hn i hi) =
      (∑ t ∈ Finset.Icc (⟨n - 1 - i, by omega⟩ : Fin (2 * n)) ⟨n - 1, by omega⟩,
        (typeDRootSystem n hn).root (typeDSimpleIdx n hn t)) +
        (typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨n, by omega⟩) := by
  have hIcc : Finset.Icc (⟨n - 1 - i, by omega⟩ : Fin (2 * n)) ⟨n - 1, by omega⟩ =
      Finset.Ico (⟨n - 1 - i, by omega⟩ : Fin (2 * n)) ⟨n, by omega⟩ := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico, Fin.le_def, Fin.lt_def]; omega
  have hvec : (typeDRootEquiv (2 * n) (by omega) (typeDNu n hn i hi)).1 =
      (∑ t ∈ Finset.Icc (⟨n - 1 - i, by omega⟩ : Fin (2 * n)) ⟨n - 1, by omega⟩,
        (typeDRootEquiv (2 * n) (by omega) (typeDSimpleIdx n hn t)).1) +
        (typeDRootEquiv (2 * n) (by omega) (typeDSimpleIdx n hn ⟨n, by omega⟩)).1 := by
    simp_rw [typeDRootEquiv_typeDSimpleIdx]
    rw [hIcc, typeDRootEquiv_typeDNu, sum_Ico_typeDSimpleRoot n hn (by omega) (by omega),
      typeDSimpleRoot_of_add_one_lt (by omega) (i := ⟨n, by omega⟩) (by simp; omega)]
    change (eVec ⟨n - 1 - i, by omega⟩ - eVec ⟨n + 1, by omega⟩) =
      (eVec ⟨n - 1 - i, by omega⟩ - eVec ⟨n, by omega⟩) +
        (eVec ⟨n, by omega⟩ - eVec ⟨n + 1, by omega⟩)
    abel
  refine typeDRootSystem_root_eq_of_dotProduct_eq n hn fun j ↦ ?_
  rw [hvec, add_dotProduct, sum_dotProduct]
  let j' : Fin (DynkinType.D (2 * n)).rank := j
  change _ =
    ((∑ t ∈ Finset.Icc (⟨n - 1 - i, by omega⟩ : Fin (2 * n)) ⟨n - 1, by omega⟩,
      (typeDRootSystem n hn).root (typeDSimpleIdx n hn t)) +
      (typeDRootSystem n hn).root (typeDSimpleIdx n hn ⟨n, by omega⟩)) j'
  simp only [Int.cast_add, Int.cast_sum, Pi.add_apply, Finset.sum_apply]
  simp_rw [← typeDRootSystem_root_apply n hn _ j]
  rfl

/-- The `4 * n - 2` explicit orbit representatives from Lemma `\ref{orbit-lemma}`:
* `0 .. 2*n - 2`: `\alpha_1 .. \alpha_{2n-1}` (`typeDSimpleIdx` for `0 .. 2*n - 2`)
* `2*n - 1`: `\beta`
* `2*n .. 3*n - 2`: `\eta_i` for `1 ≤ i ≤ n - 1`
* `3*n - 1 .. 4*n - 3`: `\nu_0` and `\nu_i` for `2 ≤ i ≤ n - 1`. -/
noncomputable def typeDOrbitRep (n : ℕ) (hn : 2 ≤ n) :
    Fin (4 * n - 2) → Fin (DynkinType.D (2 * n)).numRoots := fun j ↦
  if h1 : j.val < 2 * n - 1 then typeDSimpleIdx n hn ⟨j.val, by omega⟩
  else if h2 : j.val = 2 * n - 1 then typeDBeta n hn
  else if h3 : j.val < 3 * n - 1 then
    typeDEta n hn (j.val - 2 * n + 1) (by omega) (by omega)
  else if h4 : j.val = 3 * n - 1 then
    typeDNu n hn 0 (Or.inl rfl)
  else
    typeDNu n hn (j.val - 3 * n + 2) (Or.inr ⟨by omega, by omega⟩)

@[simp] theorem typeDOrbitRep_simple (n : ℕ) (hn : 2 ≤ n) {j : Fin (4 * n - 2)}
    (hj : j.val < 2 * n - 1) :
    typeDOrbitRep n hn j = typeDSimpleIdx n hn ⟨j.val, by omega⟩ := by
  dsimp only [typeDOrbitRep]; simp only [hj, ↓reduceDIte]

@[simp] theorem typeDOrbitRep_beta (n : ℕ) (hn : 2 ≤ n) {j : Fin (4 * n - 2)}
    (hj : j.val = 2 * n - 1) :
    typeDOrbitRep n hn j = typeDBeta n hn := by
  dsimp only [typeDOrbitRep]
  simp only [hj, lt_irrefl, ↓reduceDIte]

@[simp] theorem typeDOrbitRep_eta (n : ℕ) (hn : 2 ≤ n) {j : Fin (4 * n - 2)}
    (hj1 : 2 * n ≤ j.val) (hj2 : j.val < 3 * n - 1) :
    typeDOrbitRep n hn j = typeDEta n hn (j.val - 2 * n + 1) (by omega) (by omega) := by
  dsimp only [typeDOrbitRep]
  simp only [show ¬ j.val < 2 * n - 1 by omega, show j.val ≠ 2 * n - 1 by omega, hj2, ↓reduceDIte]

@[simp] theorem typeDOrbitRep_nu0 (n : ℕ) (hn : 2 ≤ n) {j : Fin (4 * n - 2)}
    (hj : j.val = 3 * n - 1) :
    typeDOrbitRep n hn j = typeDNu n hn 0 (Or.inl rfl) := by
  dsimp only [typeDOrbitRep]
  have h1 : ¬ 3 * n - 1 < 2 * n - 1 := by omega
  have h2 : 3 * n - 1 ≠ 2 * n - 1 := by omega
  have h3 : ¬ 3 * n - 1 < 3 * n - 1 := lt_irrefl _
  simp only [hj, h1, h2, h3, ↓reduceDIte]

@[simp] theorem typeDOrbitRep_nu (n : ℕ) (hn : 2 ≤ n) {j : Fin (4 * n - 2)}
    (hj : 3 * n ≤ j.val) :
    typeDOrbitRep n hn j =
      typeDNu n hn (j.val - 3 * n + 2) (Or.inr ⟨by omega, by omega⟩) := by
  dsimp only [typeDOrbitRep]
  simp only [show ¬ j.val < 2 * n - 1 by omega, show j.val ≠ 2 * n - 1 by omega,
    show ¬ j.val < 3 * n - 1 by omega, show j.val ≠ 3 * n - 1 by omega, ↓reduceDIte]

end OrbitRepresentatives

/-! ### 2. Distinctness and Orbit Count $4n - 2$ -/

section OrbitDistinctness

private lemma zmod_pm_n_natAbs {n x : ℕ} (hn : 2 ≤ n) (hx1 : 1 ≤ x) (hx2 : x ≤ n - 1)
    {z : ZMod (2 * n)}
    (hz : z = (n : ZMod (2 * n)) + (x : ZMod (2 * n)) ∨
          z = (n : ZMod (2 * n)) - (x : ZMod (2 * n))) :
    Int.natAbs ((z.val : ℤ) - (n : ℤ)) = x := by
  have : NeZero (2 * n) := ⟨by omega⟩
  rcases hz with rfl | rfl
  · rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
  · have hle : x ≤ n := by omega
    rw [← Nat.cast_sub hle, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega

private lemma typeDCycle1_u_diff (n : ℕ) (hn : 2 ≤ n) {i : ℕ} (hi : i + 1 < n) :
    ((((typeDCycle1Equiv n hn).symm ⟨i + 1, hi⟩).val : ZMod (2 * n)) -
        (((typeDCycle1Equiv n hn).symm ⟨i, by omega⟩).val : ZMod (2 * n))) =
      if i % 2 = 0 then ((i + 1 : ℕ) : ZMod (2 * n)) else -((i + 1 : ℕ) : ZMod (2 * n)) := by
  rw [typeDCycle1Equiv_symm_val, typeDCycle1Equiv_symm_val]
  dsimp only
  by_cases hip : i % 2 = 0
  · have hi1 : (i + 1) % 2 ≠ 0 := by omega
    simp only [hip, hi1, ↓reduceIte]
    have hle : (n - 1) / 2 - i / 2 ≤ (n - 1) / 2 + (i + 1 + 1) / 2 := by omega
    have hdiff : (n - 1) / 2 + (i + 1 + 1) / 2 - ((n - 1) / 2 - i / 2) = i + 1 := by omega
    rw [← Nat.cast_sub hle, hdiff]
  · have hi1 : (i + 1) % 2 = 0 := by omega
    simp only [hip, hi1, ↓reduceIte]
    have hle : (n - 1) / 2 - (i + 1) / 2 ≤ (n - 1) / 2 + (i + 1) / 2 := by omega
    have hdiff : (n - 1) / 2 + (i + 1) / 2 - ((n - 1) / 2 - (i + 1) / 2) = i + 1 := by omega
    rw [← neg_sub, ← Nat.cast_sub hle, hdiff]

private lemma typeDCycle2_u_diff (n : ℕ) (hn : 2 ≤ n) {r : ℕ} (hr : r + 1 < n) :
    ((((typeDCycle2Equiv n hn).symm ⟨r + 1, hr⟩).val : ZMod (2 * n)) -
        (((typeDCycle2Equiv n hn).symm ⟨r, by omega⟩).val : ZMod (2 * n))) =
      if (n + r) % 2 = 0 then -((n - 1 - r : ℕ) : ZMod (2 * n))
      else ((n - 1 - r : ℕ) : ZMod (2 * n)) := by
  rw [typeDCycle2Equiv_symm_val, typeDCycle2Equiv_symm_val]
  dsimp only
  by_cases hnr : (n + r) % 2 = 0
  · have hnr1 : (n + (r + 1)) % 2 ≠ 0 := by omega
    simp only [hnr, hnr1, ↓reduceIte]
    have hle : (r + 1) / 2 ≤ n - 1 - r / 2 := by omega
    have hdiff : n - 1 - r / 2 - (r + 1) / 2 = n - 1 - r := by omega
    rw [← neg_sub, ← Nat.cast_sub hle, hdiff]
  · have hnr1 : (n + (r + 1)) % 2 = 0 := by omega
    simp only [hnr, hnr1, ↓reduceIte]
    have hle : r / 2 ≤ n - 1 - (r + 1) / 2 := by omega
    have hdiff : n - 1 - (r + 1) / 2 - r / 2 = n - 1 - r := by omega
    rw [← Nat.cast_sub hle, hdiff]

private lemma conj_zpow_diff_invariant (n : ℕ) (hn : 2 ≤ n) (e : Fin n ≃ Fin n)
    (k : ℤ) {a₁ b₁ a₂ b₂ : Fin n} (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂)
    (h : (conjSignedPerm e (stdSignedCycle n) ^ k) • (eVec a₁ - eVec b₁) =
      eVec a₂ - eVec b₂) :
    ((((e.symm b₂).val : ZMod (2 * n)) - ((e.symm a₂).val : ZMod (2 * n)) : ZMod (2 * n)) + n =
      ((e.symm b₁).val : ZMod (2 * n)) - ((e.symm a₁).val : ZMod (2 * n)) + n) ∨
    ((((e.symm b₂).val : ZMod (2 * n)) - ((e.symm a₂).val : ZMod (2 * n)) : ZMod (2 * n)) + n =
      -(((e.symm b₁).val : ZMod (2 * n)) - ((e.symm a₁).val : ZMod (2 * n)) + n)) := by
  set w := conjSignedPerm e (stdSignedCycle n) ^ k
  have h1 : w • eVec a₁ - w • eVec b₁ = eVec a₂ - eVec b₂ := by
    rw [← signedPerm_smul_sub]; exact h
  rw [signedPerm_smul_single, signedPerm_smul_single] at h1
  have hp_ne : w.perm a₁ ≠ w.perm b₁ := fun heq ↦ hab₁ (w.perm.injective heq)
  have hval := congrFun h1 a₂
  simp only [eVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne hab₂, sub_zero] at hval
  by_cases hca : w.perm a₁ = a₂
  · have hsa : w.sign a₁ = false := by
      have hne_ab : a₂ ≠ w.perm b₁ := by rw [← hca]; exact hp_ne
      rw [hca, Pi.single_eq_same, mul_one, Pi.single_eq_of_ne hne_ab, mul_zero, sub_zero] at hval
      cases hs : w.sign a₁ <;> simp [hs] at hval ⊢
    have hwa : w • eVec a₁ = eVec a₂ := by rw [signedPerm_smul_single, hca, hsa]; simp
    have hwb : w • eVec b₁ = eVec b₂ := by
      have hs' := h1
      rw [← signedPerm_smul_single, ← signedPerm_smul_single, hwa] at hs'
      exact sub_right_inj.mp hs'
    have hsb : w.sign b₁ = false ∧ w.perm b₁ = b₂ := by
      rw [signedPerm_smul_single] at hwb
      have hv := congrFun hwb (w.perm b₁)
      simp only [eVec, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hv
      have hpb : w.perm b₁ = b₂ := by
        by_contra hne; rw [Pi.single_eq_of_ne hne] at hv
        exact absurd hv
          (by exact (by decide : ∀ c : Bool, (if c = true then (-1 : ℤ) else 1) ≠ 0) _)
      rw [hpb, Pi.single_eq_same] at hv
      exact ⟨by cases hs : w.sign b₁ <;> simp [hs] at hv ⊢, hpb⟩
    have ha := (conj_stdSignedCycle_zpow_iff n hn e k a₁ a₂ false false).mp
      ⟨hca, (Bool.false_xor _).trans hsa⟩
    have hb := (conj_stdSignedCycle_zpow_iff n hn e k b₁ b₂ false false).mp
      ⟨hsb.2, (Bool.false_xor _).trans hsb.1⟩
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at ha hb
    left
    linear_combination -(ha.symm.trans hb)
  · have hcb : w.perm b₁ = a₂ := by
      rw [Pi.single_eq_of_ne (Ne.symm hca), mul_zero, zero_sub] at hval
      by_contra hne; rw [Pi.single_eq_of_ne (Ne.symm hne), mul_zero, neg_zero] at hval
      norm_num at hval
    have hsb : w.sign b₁ = true := by
      rw [Pi.single_eq_of_ne (Ne.symm hca), mul_zero, zero_sub, hcb, Pi.single_eq_same,
        mul_one] at hval
      cases hs : w.sign b₁ <;> simp [hs] at hval ⊢
    have hwb : w • eVec b₁ = -eVec a₂ := by rw [signedPerm_smul_single, hcb, hsb]; simp
    have hwa : w • eVec a₁ = -eVec b₂ := by
      have hs' := h1
      rw [← signedPerm_smul_single, ← signedPerm_smul_single, hwb, sub_neg_eq_add] at hs'
      ext i
      have hi := congrFun hs' i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢
      linarith
    have hsa : w.sign a₁ = true ∧ w.perm a₁ = b₂ := by
      rw [signedPerm_smul_single] at hwa
      have hv := congrFun hwa (w.perm a₁)
      simp only [eVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hv
      have hpa : w.perm a₁ = b₂ := by
        by_contra hne; rw [Pi.single_eq_of_ne hne, neg_zero] at hv
        exact absurd hv
          (by exact (by decide : ∀ c : Bool, (if c = true then (-1 : ℤ) else 1) ≠ 0) _)
      rw [hpa, Pi.single_eq_same] at hv
      exact ⟨by cases hs : w.sign a₁ <;> simp [hs] at hv ⊢, hpa⟩
    have ha := (conj_stdSignedCycle_zpow_iff n hn e k a₁ b₂ false true).mp
      ⟨hsa.2, (Bool.false_xor _).trans hsa.1⟩
    have hb := (conj_stdSignedCycle_zpow_iff n hn e k b₁ a₂ false true).mp
      ⟨hcb, (Bool.false_xor _).trans hsb⟩
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_add] at ha hb
    right
    have hn2 : (2 : ZMod (2 * n)) * (n : ZMod (2 * n)) = 0 := by
      norm_cast; exact ZMod.natCast_self (2 * n)
    linear_combination (ha.symm.trans hb) + hn2

private lemma mixed_invariant_eq (n : ℕ) (hn : 2 ≤ n) (k : ℤ)
    {a₁ b₁ a₂ b₂ : Fin n} {s₁ s₂ : Bool}
    (h : ((typeDCycle1 n hn * typeDCycle2 n hn) ^ k) •
        (eVec (leftIdx n a₁) + (if s₁ then (-1 : ℤ) else 1) • eVec (rightIdx n b₁)) =
      eVec (leftIdx n a₂) + (if s₂ then (-1 : ℤ) else 1) • eVec (rightIdx n b₂)) :
    ((((typeDCycle2Equiv n hn).symm b₁).val + if s₁ then n else 0 : ℕ) : ZMod (2 * n)) -
        (((typeDCycle1Equiv n hn).symm a₁).val : ZMod (2 * n)) =
      ((((typeDCycle2Equiv n hn).symm b₂).val + if s₂ then n else 0 : ℕ) : ZMod (2 * n)) -
        (((typeDCycle1Equiv n hn).symm a₂).val : ZMod (2 * n)) := by
  rw [typeDCycle1_mul_typeDCycle2_zpow] at h
  set w₁ := conjSignedPerm (typeDCycle1Equiv n hn) (stdSignedCycle n) ^ k
  set w₂ := conjSignedPerm (typeDCycle2Equiv n hn) (stdSignedCycle n) ^ k
  have hL : w₁ • eVec a₁ = eVec a₂ := by
    ext i
    have hi := congrFun h (leftIdx n i)
    rw [pairEmbed_smul_leftIdx_apply] at hi
    have hfun : (fun t ↦ (eVec (leftIdx n a₁) +
        (if s₁ then (-1 : ℤ) else 1) • eVec (rightIdx n b₁)) (leftIdx n t)) = eVec a₁ := by
      ext t
      have hne : leftIdx n t ≠ rightIdx n b₁ := leftIdx_ne_rightIdx t b₁
      simp only [eVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne,
        mul_zero, add_zero]
      simp [Pi.single_apply, Fin.ext_iff]
    have hrhs : (eVec (leftIdx n a₂) +
        (if s₂ then (-1 : ℤ) else 1) • eVec (rightIdx n b₂)) (leftIdx n i) = eVec a₂ i := by
      have hne : leftIdx n i ≠ rightIdx n b₂ := leftIdx_ne_rightIdx i b₂
      simp only [eVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne,
        mul_zero, add_zero]
      simp [Pi.single_apply, Fin.ext_iff]
    rw [hfun, hrhs] at hi
    exact hi
  have hR : w₂ • ((if s₁ then (-1 : ℤ) else 1) • eVec b₁) =
      (if s₂ then (-1 : ℤ) else 1) • eVec b₂ := by
    ext i
    have hi := congrFun h (rightIdx n i)
    rw [pairEmbed_smul_rightIdx_apply] at hi
    have hfun : (fun t ↦ (eVec (leftIdx n a₁) +
        (if s₁ then (-1 : ℤ) else 1) • eVec (rightIdx n b₁)) (rightIdx n t)) =
        (if s₁ then (-1 : ℤ) else 1) • eVec b₁ := by
      ext t
      have hne : rightIdx n t ≠ leftIdx n a₁ := (leftIdx_ne_rightIdx a₁ t).symm
      simp only [eVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne, zero_add]
      congr 1; simp [Pi.single_apply, Fin.ext_iff, Nat.add_left_cancel_iff]
    have hrhs : (eVec (leftIdx n a₂) +
        (if s₂ then (-1 : ℤ) else 1) • eVec (rightIdx n b₂)) (rightIdx n i) =
        ((if s₂ then (-1 : ℤ) else 1) • eVec b₂) i := by
      have hne : rightIdx n i ≠ leftIdx n a₂ := (leftIdx_ne_rightIdx a₂ i).symm
      simp only [eVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne, zero_add]
      congr 1; simp [Pi.single_apply, Fin.ext_iff, Nat.add_left_cancel_iff]
    rw [hfun, hrhs] at hi
    exact hi
  rw [signedPerm_smul_single] at hL
  rw [signedPerm_smul_zsmul, signedPerm_smul_single, smul_smul] at hR
  have hl_eq : w₁.perm a₁ = a₂ ∧ w₁.sign a₁ = false := by
    have hv := congrFun hL (w₁.perm a₁)
    simp only [eVec, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hv
    have hp : w₁.perm a₁ = a₂ := by
      by_contra hne; rw [Pi.single_eq_of_ne hne] at hv
      exact absurd hv
        (by exact (by decide : ∀ c : Bool, (if c = true then (-1 : ℤ) else 1) ≠ 0) _)
    rw [hp, Pi.single_eq_same] at hv
    exact ⟨hp, by cases hs : w₁.sign a₁ <;> simp [hs] at hv ⊢⟩
  have hr_eq : w₂.perm b₁ = b₂ ∧ xor s₁ (w₂.sign b₁) = s₂ := by
    have hv := congrFun hR (w₂.perm b₁)
    simp only [eVec, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hv
    have hp : w₂.perm b₁ = b₂ := by
      by_contra hne; rw [Pi.single_eq_of_ne hne, mul_zero] at hv
      exact absurd hv
        (by exact (by decide : ∀ c d : Bool,
          (if c = true then (-1 : ℤ) else 1) * (if d = true then (-1 : ℤ) else 1) ≠ 0) _ _)
    rw [hp, Pi.single_eq_same] at hv
    exact ⟨hp, by cases hsb : w₂.sign b₁ <;> cases s₁ <;> cases s₂ <;>
      simp [hsb] at hv ⊢⟩
  have hk1 := (conj_stdSignedCycle_zpow_iff n hn (typeDCycle1Equiv n hn) k a₁ a₂ false false).mp
    ⟨hl_eq.1, (Bool.false_xor _).trans hl_eq.2⟩
  have hk2 := (conj_stdSignedCycle_zpow_iff n hn (typeDCycle2Equiv n hn) k b₁ b₂ s₁ s₂).mp hr_eq
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hk1
  linear_combination hk2 - hk1

private def mixedData (n : ℕ) (hn : 2 ≤ n) (j : Fin (4 * n - 2)) : Fin n × Fin n × Bool :=
  if j.val = n - 1 then (⟨n - 1, by omega⟩, ⟨0, by omega⟩, true)
  else if j.val = 2 * n - 1 then (⟨n - 1, by omega⟩, ⟨0, by omega⟩, false)
  else if j.val < 3 * n - 1 then
    (⟨n - 1 - (j.val - 2 * n + 1), by omega⟩, ⟨0, by omega⟩, true)
  else if j.val = 3 * n - 1 then (⟨n - 1, by omega⟩, ⟨1, by omega⟩, true)
  else (⟨n - 1 - (j.val - 3 * n + 2), by omega⟩, ⟨1, by omega⟩, true)

private def mixedInvNat (n : ℕ) (hn : 2 ≤ n) (j : Fin (4 * n - 2)) : ℕ :=
  let u := ((typeDCycle1Equiv n hn).symm (mixedData n hn j).1).val
  if j.val = n - 1 then n
  else if j.val = 2 * n - 1 then 0
  else if j.val < 3 * n - 1 then if n % 2 = 0 then 2 * n - 1 - u else n - u
  else if j.val = 3 * n - 1 then if n % 2 = 0 then 1 else 2 * n - 1
  else if n % 2 = 0 then n - u else 2 * n - 1 - u

private lemma mixedInvNat_lt (n : ℕ) (hn : 2 ≤ n) (j : Fin (4 * n - 2)) :
    mixedInvNat n hn j < 2 * n := by
  dsimp only [mixedInvNat]
  have := ((typeDCycle1Equiv n hn).symm (mixedData n hn j).1).isLt
  split_ifs <;> omega

private lemma mixedInvNat_zmod_eq (n : ℕ) (hn : 2 ≤ n) (j : Fin (4 * n - 2))
    (hjm : j.val = n - 1 ∨ 2 * n - 1 ≤ j.val) :
    (mixedInvNat n hn j : ZMod (2 * n)) =
      ((((typeDCycle2Equiv n hn).symm (mixedData n hn j).2.1).val +
          if (mixedData n hn j).2.2 then n else 0 : ℕ) : ZMod (2 * n)) -
        (((typeDCycle1Equiv n hn).symm (mixedData n hn j).1).val : ZMod (2 * n)) := by
  have hu1_last : ((typeDCycle1Equiv n hn).symm ⟨n - 1, by omega⟩).val =
      if n % 2 = 0 then n - 1 else 0 := by
    rw [typeDCycle1Equiv_symm_val]; dsimp only; split_ifs <;> omega
  have hu2_0 : ((typeDCycle2Equiv n hn).symm ⟨0, by omega⟩).val =
      if n % 2 = 0 then n - 1 else 0 := by
    rw [typeDCycle2Equiv_symm_val]; dsimp only; split_ifs <;> omega
  have hu2_1 : ((typeDCycle2Equiv n hn).symm ⟨1, by omega⟩).val =
      if n % 2 = 0 then 0 else n - 1 := by
    rw [typeDCycle2Equiv_symm_val]; dsimp only; split_ifs <;> omega
  by_cases h1 : j.val = n - 1
  · simp only [mixedInvNat, mixedData, h1, ↓reduceIte, hu2_0, hu1_last]
    by_cases hp : n % 2 = 0
    · simp only [hp, ↓reduceIte, Nat.cast_add]; ring
    · simp only [hp, ↓reduceIte, zero_add, Nat.cast_zero, sub_zero]
  · have hge : 2 * n - 1 ≤ j.val := by rcases hjm with h | h <;> [exact absurd h h1; exact h]
    by_cases h2 : j.val = 2 * n - 1
    · have h21 : 2 * n - 1 ≠ n - 1 := by omega
      simp only [mixedInvNat, mixedData, h2, h21, ↓reduceIte, hu2_0, hu1_last,
        Bool.false_eq_true, add_zero, Nat.cast_zero, sub_self]
    · by_cases h3 : j.val < 3 * n - 1
      · simp only [mixedInvNat, mixedData, h1, h2, h3, ↓reduceIte, hu2_0]
        by_cases hp : n % 2 = 0
        · have hle : ((typeDCycle1Equiv n hn).symm
              ⟨n - 1 - (j.val - 2 * n + 1), by omega⟩).val ≤ 2 * n - 1 :=
            le_trans (Fin.isLt _).le (by omega)
          simp only [hp, ↓reduceIte]
          rw [Nat.cast_sub hle, show n - 1 + n = 2 * n - 1 by omega]
        · have hle : ((typeDCycle1Equiv n hn).symm
              ⟨n - 1 - (j.val - 2 * n + 1), by omega⟩).val ≤ n := (Fin.isLt _).le
          simp only [hp, ↓reduceIte, zero_add]
          rw [Nat.cast_sub hle]
      · by_cases h4 : j.val = 3 * n - 1
        · have h41 : 3 * n - 1 ≠ n - 1 := by omega
          have h42 : 3 * n - 1 ≠ 2 * n - 1 := by omega
          have h43 : ¬ 3 * n - 1 < 3 * n - 1 := lt_irrefl _
          simp only [mixedInvNat, mixedData, h4, h41, h42, h43, ↓reduceIte, hu2_1, hu1_last]
          by_cases hp : n % 2 = 0
          · simp only [hp, ↓reduceIte, zero_add]
            rw [eq_sub_iff_add_eq, ← Nat.cast_add, show 1 + (n - 1) = n by omega]
          · simp only [hp, ↓reduceIte, Nat.cast_zero, sub_zero]
            rw [show n - 1 + n = 2 * n - 1 by omega]
        · simp only [mixedInvNat, mixedData, h1, h2, h3, h4, ↓reduceIte, hu2_1]
          by_cases hp : n % 2 = 0
          · have hle : ((typeDCycle1Equiv n hn).symm
                ⟨n - 1 - (j.val - 3 * n + 2), by omega⟩).val ≤ n := (Fin.isLt _).le
            simp only [hp, ↓reduceIte, zero_add]
            rw [Nat.cast_sub hle]
          · have hle : ((typeDCycle1Equiv n hn).symm
                ⟨n - 1 - (j.val - 3 * n + 2), by omega⟩).val ≤ 2 * n - 1 :=
              le_trans (Fin.isLt _).le (by omega)
            simp only [hp, ↓reduceIte]
            rw [Nat.cast_sub hle, show n - 1 + n = 2 * n - 1 by omega]

private lemma eq_of_mixedInvNat_eq {n : ℕ} (hn : 2 ≤ n) {j₁ j₂ : Fin (4 * n - 2)}
    (hj₁ : j₁.val = n - 1 ∨ 2 * n - 1 ≤ j₁.val)
    (hj₂ : j₂.val = n - 1 ∨ 2 * n - 1 ≤ j₂.val)
    (heq : mixedInvNat n hn j₁ = mixedInvNat n hn j₂) : j₁ = j₂ := by
  let u1 : Fin n → ℕ := fun a ↦ ((typeDCycle1Equiv n hn).symm a).val
  have hu1_inj : Function.Injective u1 := fun a b h ↦
    (typeDCycle1Equiv n hn).symm.injective (Fin.ext h)
  have hu1_last : u1 ⟨n - 1, by omega⟩ = if n % 2 = 0 then n - 1 else 0 := by
    dsimp only [u1]; rw [typeDCycle1Equiv_symm_val]; dsimp only; split_ifs <;> omega
  have hu1_prev : u1 ⟨n - 2, by omega⟩ = if n % 2 = 0 then 0 else n - 1 := by
    dsimp only [u1]; rw [typeDCycle1Equiv_symm_val]; dsimp only; split_ifs <;> omega
  let tag : Fin (4 * n - 2) → ℕ := fun j ↦
    if j.val = n - 1 then 0 else if j.val = 2 * n - 1 then 1
    else if j.val < 3 * n - 1 then 2 else if j.val = 3 * n - 1 then 3 else 4
  let invToTag : ℕ → ℕ := fun v ↦
    if v = n then 0 else if v = 0 then 1
    else if v = (if n % 2 = 0 then 1 else 2 * n - 1) then 3
    else if (if n % 2 = 0 then n + 1 ≤ v else v ≤ n - 1) then 2 else 4
  have htag : ∀ j : Fin (4 * n - 2), (j.val = n - 1 ∨ 2 * n - 1 ≤ j.val) →
      invToTag (mixedInvNat n hn j) = tag j := fun j hjm ↦ by
    have hu_lt := ((typeDCycle1Equiv n hn).symm (mixedData n hn j).1).isLt
    by_cases h1 : j.val = n - 1
    · dsimp only [invToTag, mixedInvNat, tag]
      simp only [h1, ↓reduceIte]
    · have hge : 2 * n - 1 ≤ j.val := by rcases hjm with h | h <;> [exact absurd h h1; exact h]
      by_cases h2 : j.val = 2 * n - 1
      · have h21 : 2 * n - 1 ≠ n - 1 := by omega
        have hm : mixedInvNat n hn j = 0 := by
          dsimp only [mixedInvNat]; simp only [h2, h21, ↓reduceIte]
        have ht : tag j = 1 := by
          dsimp only [tag]; simp only [h2, h21, ↓reduceIte]
        rw [hm, ht]
        dsimp only [invToTag]
        simp only [show (0 : ℕ) ≠ n by omega, ↓reduceIte]
      · by_cases h3 : j.val < 3 * n - 1
        · have hne : (mixedData n hn j).1 ≠ ⟨n - 1, by omega⟩ := by
            simp [mixedData, h1, h2, h3, Fin.ext_iff]; omega
          have hne_u : u1 (mixedData n hn j).1 ≠ u1 ⟨n - 1, by omega⟩ :=
            fun h ↦ hne (hu1_inj h)
          change ((typeDCycle1Equiv n hn).symm (mixedData n hn j).1).val ≠
            u1 ⟨n - 1, by omega⟩ at hne_u
          rw [hu1_last] at hne_u
          dsimp only [invToTag, mixedInvNat, tag]
          by_cases hp : n % 2 = 0
          · simp only [h1, h2, h3, hp, ↓reduceIte] at hne_u ⊢
            split_ifs <;> omega
          · simp only [h1, h2, h3, hp, ↓reduceIte] at hne_u ⊢
            split_ifs <;> omega
        · by_cases h4 : j.val = 3 * n - 1
          · have h41 : 3 * n - 1 ≠ n - 1 := by omega
            have h42 : 3 * n - 1 ≠ 2 * n - 1 := by omega
            have h43 : ¬ 3 * n - 1 < 3 * n - 1 := lt_irrefl _
            have hm : mixedInvNat n hn j = if n % 2 = 0 then 1 else 2 * n - 1 := by
              dsimp only [mixedInvNat]; simp only [h4, h41, h42, h43, ↓reduceIte]
            have ht : tag j = 3 := by
              dsimp only [tag]; simp only [h4, h41, h42, h43, ↓reduceIte]
            rw [hm, ht]
            dsimp only [invToTag]
            by_cases hp : n % 2 = 0
            · simp only [hp, ↓reduceIte, show (1 : ℕ) ≠ n by omega, show (1 : ℕ) ≠ 0 by omega]
            · simp only [hp, ↓reduceIte, show 2 * n - 1 ≠ n by omega,
                show 2 * n - 1 ≠ 0 by omega]
          · have hne1 : (mixedData n hn j).1 ≠ ⟨n - 1, by omega⟩ := by
              simp [mixedData, h1, h2, h3, h4, Fin.ext_iff]; omega
            have hne2 : (mixedData n hn j).1 ≠ ⟨n - 2, by omega⟩ := by
              simp [mixedData, h1, h2, h3, h4, Fin.ext_iff]; omega
            have hne_u1 : u1 (mixedData n hn j).1 ≠ u1 ⟨n - 1, by omega⟩ :=
              fun h ↦ hne1 (hu1_inj h)
            have hne_u2 : u1 (mixedData n hn j).1 ≠ u1 ⟨n - 2, by omega⟩ :=
              fun h ↦ hne2 (hu1_inj h)
            change ((typeDCycle1Equiv n hn).symm (mixedData n hn j).1).val ≠
              u1 ⟨n - 1, by omega⟩ at hne_u1
            change ((typeDCycle1Equiv n hn).symm (mixedData n hn j).1).val ≠
              u1 ⟨n - 2, by omega⟩ at hne_u2
            rw [hu1_last] at hne_u1
            rw [hu1_prev] at hne_u2
            dsimp only [invToTag, mixedInvNat, tag]
            by_cases hp : n % 2 = 0
            · simp only [h1, h2, h3, h4, hp, ↓reduceIte] at hne_u1 hne_u2 ⊢
              split_ifs <;> omega
            · simp only [h1, h2, h3, h4, hp, ↓reduceIte] at hne_u1 hne_u2 ⊢
              split_ifs <;> omega
  have hteq : tag j₁ = tag j₂ := by
    rw [← htag j₁ hj₁, ← htag j₂ hj₂, heq]
  have h1_lt : ((typeDCycle1Equiv n hn).symm (mixedData n hn j₁).1).val < n := Fin.isLt _
  have h2_lt : ((typeDCycle1Equiv n hn).symm (mixedData n hn j₂).1).val < n := Fin.isLt _
  by_cases a1 : j₁.val = n - 1
  · have b1 : j₂.val = n - 1 := by
      by_contra hne
      dsimp only [tag] at hteq
      simp only [a1, hne, ↓reduceIte] at hteq
      split_ifs at hteq
    exact Fin.ext (a1.trans b1.symm)
  · by_cases a2 : j₁.val = 2 * n - 1
    · have a21 : 2 * n - 1 ≠ n - 1 := by omega
      have b2 : j₂.val = 2 * n - 1 := by
        by_contra hne
        dsimp only [tag] at hteq
        simp only [a2, a21, hne, ↓reduceIte] at hteq
        split_ifs at hteq <;> exact absurd hteq (by decide)
      exact Fin.ext (a2.trans b2.symm)
    · by_cases a3 : j₁.val < 3 * n - 1
      · have b_tag : ¬ j₂.val = n - 1 ∧ ¬ j₂.val = 2 * n - 1 ∧ j₂.val < 3 * n - 1 := by
          dsimp only [tag] at hteq
          simp only [a1, a2, a3, ↓reduceIte] at hteq
          split_ifs at hteq with b1 b2 b3 <;>
            first | exact absurd hteq (by decide) | exact ⟨b1, b2, b3⟩
        have hueq : u1 (mixedData n hn j₁).1 = u1 (mixedData n hn j₂).1 := by
          dsimp only [u1]
          dsimp only [mixedInvNat] at heq
          simp only [a1, a2, a3, b_tag.1, b_tag.2.1, b_tag.2.2, ↓reduceIte] at heq
          by_cases hp : n % 2 = 0 <;> simp only [hp, ↓reduceIte] at heq <;> omega
        have hmeq := congrArg (fun a : Fin n ↦ a.val) (hu1_inj hueq)
        dsimp only [mixedData] at hmeq
        simp only [a1, a2, a3, b_tag.1, b_tag.2.1, b_tag.2.2, ↓reduceIte] at hmeq
        have hj1_ge : 2 * n ≤ j₁.val := by rcases hj₁ with h | h <;> [exact absurd h a1; omega]
        have hj2_ge : 2 * n ≤ j₂.val := by
          rcases hj₂ with h | h <;> [exact absurd h b_tag.1; omega]
        exact Fin.ext (by omega)
      · by_cases a4 : j₁.val = 3 * n - 1
        · have a41 : 3 * n - 1 ≠ n - 1 := by omega
          have a42 : 3 * n - 1 ≠ 2 * n - 1 := by omega
          have a43 : ¬ 3 * n - 1 < 3 * n - 1 := lt_irrefl _
          have b4 : j₂.val = 3 * n - 1 := by
            by_contra hne
            dsimp only [tag] at hteq
            simp only [a4, a41, a42, a43, hne, ↓reduceIte] at hteq
            split_ifs at hteq <;> exact absurd hteq (by decide)
          exact Fin.ext (a4.trans b4.symm)
        · have b_tag : ¬ j₂.val = n - 1 ∧ ¬ j₂.val = 2 * n - 1 ∧
              ¬ j₂.val < 3 * n - 1 ∧ ¬ j₂.val = 3 * n - 1 := by
            dsimp only [tag] at hteq
            simp only [a1, a2, a3, a4, ↓reduceIte] at hteq
            split_ifs at hteq with b1 b2 b3 b4 <;>
              first | exact absurd hteq (by decide) | exact ⟨b1, b2, b3, b4⟩
          have hueq : u1 (mixedData n hn j₁).1 = u1 (mixedData n hn j₂).1 := by
            dsimp only [u1]
            dsimp only [mixedInvNat] at heq
            simp only [a1, a2, a3, a4, b_tag.1, b_tag.2.1, b_tag.2.2.1, b_tag.2.2.2,
              ↓reduceIte] at heq
            by_cases hp : n % 2 = 0 <;> simp only [hp, ↓reduceIte] at heq <;> omega
          have hmeq := congrArg (fun a : Fin n ↦ a.val) (hu1_inj hueq)
          dsimp only [mixedData] at hmeq
          simp only [a1, a2, a3, a4, b_tag.1, b_tag.2.1, b_tag.2.2.1, b_tag.2.2.2,
            ↓reduceIte] at hmeq
          exact Fin.ext (by omega)

private lemma typeDOrbitRep_klass_eq {n : ℕ} (hn : 2 ≤ n) {j₁ j₂ : Fin (4 * n - 2)}
    (h : (Quotient.mk'' (typeDOrbitRep n hn j₁) :
      Quotient (MulAction.orbitRel (Subgroup.zpowers (typeDSigma n hn))
        (Fin (DynkinType.D (2 * n)).numRoots))) = Quotient.mk'' (typeDOrbitRep n hn j₂)) :
    j₁ = j₂ := by
  obtain ⟨⟨g, hg⟩, hsmul⟩ := (Quotient.exact h :
    MulAction.orbitRel (Subgroup.zpowers (typeDSigma n hn)) _ _ _)
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have hk_vec : ((typeDCycle1 n hn * typeDCycle2 n hn) ^ k) •
      (typeDRootEquiv (2 * n) (by omega) (typeDOrbitRep n hn j₂)).1 =
      (typeDRootEquiv (2 * n) (by omega) (typeDOrbitRep n hn j₁)).1 := by
    have hs : (typeDRootSystem n hn).weylGroupToPerm (typeDSigma n hn ^ k) (typeDOrbitRep n hn j₂) =
        typeDOrbitRep n hn j₁ := hsmul
    rw [map_zpow, weylGroupToPerm_typeDSigma_eq, ← map_zpow] at hs
    have he := congrArg (typeDRootEquiv (2 * n) (by omega)) hs
    rw [typeDRootEquiv_signedPermToRootPerm] at he
    exact congrArg Subtype.val he
  let hasLt : (Fin (2 * n) → ℤ) → Prop := fun v ↦ ∃ i : Fin n, v (leftIdx n i) ≠ 0
  let hasGe : (Fin (2 * n) → ℤ) → Prop := fun v ↦ ∃ i : Fin n, v (rightIdx n i) ≠ 0
  have hperm_part : ∀ (w : SignedPerm n) (u : Fin n → ℤ), (∃ i, (w • u) i ≠ 0) ↔ ∃ i, u i ≠ 0 :=
    fun w u ↦ ⟨fun ⟨i, hi⟩ ↦ by rw [signedPerm_smul_apply] at hi; exact ⟨w.perm⁻¹ i,
      right_ne_zero_of_mul hi⟩, fun ⟨i, hi⟩ ↦ ⟨w.perm i, by
        rw [signedPerm_smul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        exact mul_ne_zero (by split_ifs <;> omega) hi⟩⟩
  have hlt_iff : hasLt (typeDRootEquiv (2 * n) (by omega) (typeDOrbitRep n hn j₂)).1 ↔
      hasLt (typeDRootEquiv (2 * n) (by omega) (typeDOrbitRep n hn j₁)).1 := by
    dsimp only [hasLt]
    rw [← hk_vec, typeDCycle1_mul_typeDCycle2_zpow]
    simp_rw [pairEmbed_smul_leftIdx_apply]
    exact (hperm_part _ _).symm
  have hge_iff : hasGe (typeDRootEquiv (2 * n) (by omega) (typeDOrbitRep n hn j₂)).1 ↔
      hasGe (typeDRootEquiv (2 * n) (by omega) (typeDOrbitRep n hn j₁)).1 := by
    dsimp only [hasGe]
    rw [← hk_vec, typeDCycle1_mul_typeDCycle2_zpow]
    simp_rw [pairEmbed_smul_rightIdx_apply]
    exact (hperm_part _ _).symm
  have hblock : ∀ j : Fin (4 * n - 2),
      (j.val < n - 1 →
        hasLt (typeDRootEquiv (2 * n) (by omega) (typeDOrbitRep n hn j)).1 ∧
        ¬ hasGe (typeDRootEquiv (2 * n) (by omega) (typeDOrbitRep n hn j)).1) ∧
      (n ≤ j.val ∧ j.val < 2 * n - 1 →
        ¬ hasLt (typeDRootEquiv (2 * n) (by omega) (typeDOrbitRep n hn j)).1 ∧
        hasGe (typeDRootEquiv (2 * n) (by omega) (typeDOrbitRep n hn j)).1) ∧
      (j.val = n - 1 ∨ 2 * n - 1 ≤ j.val →
        hasLt (typeDRootEquiv (2 * n) (by omega) (typeDOrbitRep n hn j)).1 ∧
        hasGe (typeDRootEquiv (2 * n) (by omega) (typeDOrbitRep n hn j)).1) := fun j ↦ by
    refine ⟨?_, ?_, ?_⟩
    · intro hj
      rw [typeDOrbitRep_simple n hn (by omega), typeDSimpleIdx_vec_of_lt n hn (by omega)]
      refine ⟨⟨⟨j.val, by omega⟩, by simp [Pi.single_apply, Fin.ext_iff]⟩, ?_⟩
      rintro ⟨i, hi_nz⟩
      simp [Pi.single_apply, Fin.ext_iff] at hi_nz
      omega
    · intro hj
      rw [typeDOrbitRep_simple n hn hj.2, typeDSimpleIdx_vec_of_lt n hn (by omega)]
      refine ⟨?_, ⟨⟨j.val - n, by omega⟩, by simp [Pi.single_apply, Fin.ext_iff]; omega⟩⟩
      rintro ⟨i, hi_nz⟩
      simp [Pi.single_apply, Fin.ext_iff] at hi_nz
      omega
    · rintro (hj | hj)
      · rw [typeDOrbitRep_simple n hn (by omega), typeDSimpleIdx_vec_of_lt n hn (by omega)]
        exact ⟨⟨⟨j.val, by omega⟩, by simp [Pi.single_apply, Fin.ext_iff]⟩,
          ⟨⟨0, by omega⟩, by simp [Pi.single_apply, Fin.ext_iff]; omega⟩⟩
      · by_cases h2 : j.val = 2 * n - 1
        · rw [typeDOrbitRep_beta n hn h2, typeDRootEquiv_typeDBeta]
          exact ⟨⟨⟨n - 1, by omega⟩, by simp [Pi.single_apply, Fin.ext_iff]; omega⟩,
            ⟨⟨0, by omega⟩, by simp [Pi.single_apply, Fin.ext_iff]; omega⟩⟩
        · by_cases h3 : j.val < 3 * n - 1
          · rw [typeDOrbitRep_eta n hn (by omega) h3, typeDRootEquiv_typeDEta]
            exact ⟨⟨⟨n - 1 - (j.val - 2 * n + 1), by omega⟩,
                by simp [Pi.single_apply, Fin.ext_iff]; omega⟩,
              ⟨⟨0, by omega⟩, by simp [Pi.single_apply, Fin.ext_iff]; omega⟩⟩
          · by_cases h4 : j.val = 3 * n - 1
            · rw [typeDOrbitRep_nu0 n hn h4, typeDRootEquiv_typeDNu]
              exact ⟨⟨⟨n - 1 - 0, by omega⟩, by simp [Pi.single_apply, Fin.ext_iff]⟩,
                ⟨⟨1, by omega⟩, by simp [Pi.single_apply, Fin.ext_iff]⟩⟩
            · rw [typeDOrbitRep_nu n hn (by omega), typeDRootEquiv_typeDNu]
              exact ⟨⟨⟨n - 1 - (j.val - 3 * n + 2), by omega⟩,
                  by simp [Pi.single_apply, Fin.ext_iff]; omega⟩,
                ⟨⟨1, by omega⟩, by simp [Pi.single_apply, Fin.ext_iff]; omega⟩⟩
  by_cases hj1_a1 : j₁.val < n - 1
  · have hj2_a1 : j₂.val < n - 1 := by
      have h1 := (hblock j₁).1 hj1_a1
      by_contra hnot
      by_cases hj2_a3 : n ≤ j₂.val ∧ j₂.val < 2 * n - 1
      · exact ((hblock j₂).2.1 hj2_a3).1 (hlt_iff.mpr h1.1)
      · exact h1.2 (hge_iff.mp ((hblock j₂).2.2 (by omega)).2)
    have hrestrict : (conjSignedPerm (typeDCycle1Equiv n hn) (stdSignedCycle n) ^ k) •
        (eVec (⟨j₂.val, by omega⟩ : Fin n) - eVec (⟨j₂.val + 1, by omega⟩ : Fin n)) =
        eVec (⟨j₁.val, by omega⟩ : Fin n) - eVec (⟨j₁.val + 1, by omega⟩ : Fin n) := by
      have hs : ∀ (j : Fin (4 * n - 2)) (hj : j.val < n - 1),
          (typeDRootEquiv (2 * n) (by omega) (typeDOrbitRep n hn j)).1 =
            eVec (leftIdx n ⟨j.val, by omega⟩) - eVec (leftIdx n ⟨j.val + 1, by omega⟩) :=
        fun j hj ↦ by
          rw [typeDOrbitRep_simple n hn (by omega), typeDSimpleIdx_vec_of_lt n hn (by omega)]
          rfl
      rw [hs j₁ hj1_a1, hs j₂ hj2_a1, typeDCycle1_mul_typeDCycle2_zpow] at hk_vec
      ext i
      have hi := congrFun hk_vec (leftIdx n i)
      rw [pairEmbed_smul_leftIdx_apply] at hi
      have hfun : (fun t ↦ (eVec (leftIdx n ⟨j₂.val, by omega⟩) -
          eVec (leftIdx n ⟨j₂.val + 1, by omega⟩)) (leftIdx n t)) =
          eVec (⟨j₂.val, by omega⟩ : Fin n) - eVec (⟨j₂.val + 1, by omega⟩ : Fin n) := by
        ext t; simp [eVec, Pi.single_apply, Fin.ext_iff]
      have hrhs : (eVec (leftIdx n ⟨j₁.val, by omega⟩) -
          eVec (leftIdx n ⟨j₁.val + 1, by omega⟩)) (leftIdx n i) =
          (eVec (⟨j₁.val, by omega⟩ : Fin n) - eVec (⟨j₁.val + 1, by omega⟩ : Fin n)) i := by
        simp [eVec, Pi.single_apply, Fin.ext_iff]
      rw [hfun, hrhs] at hi
      exact hi
    have hdiff := conj_zpow_diff_invariant n hn (typeDCycle1Equiv n hn) k
      (Fin.ext_iff.not.mpr (by dsimp; omega)) (Fin.ext_iff.not.mpr (by dsimp; omega)) hrestrict
    rw [typeDCycle1_u_diff n hn (by omega), typeDCycle1_u_diff n hn (by omega)] at hdiff
    have hz1 := zmod_pm_n_natAbs hn (by omega : 1 ≤ j₁.val + 1) (by omega)
      (z := (if j₁.val % 2 = 0 then ((j₁.val + 1 : ℕ) : ZMod (2 * n))
        else -((j₁.val + 1 : ℕ) : ZMod (2 * n))) + n)
      (by split_ifs <;> [left; right] <;> ring)
    rcases hdiff with heq | heq
    · have hz2 := zmod_pm_n_natAbs hn (by omega : 1 ≤ j₂.val + 1) (by omega)
        (z := (if j₂.val % 2 = 0 then ((j₂.val + 1 : ℕ) : ZMod (2 * n))
          else -((j₂.val + 1 : ℕ) : ZMod (2 * n))) + n)
        (by split_ifs <;> [left; right] <;> ring)
      rw [heq] at hz1; rw [hz1] at hz2; exact Fin.ext (by omega)
    · have hz2 := zmod_pm_n_natAbs hn (by omega : 1 ≤ j₂.val + 1) (by omega)
        (z := -((if j₂.val % 2 = 0 then ((j₂.val + 1 : ℕ) : ZMod (2 * n))
          else -((j₂.val + 1 : ℕ) : ZMod (2 * n))) + n)) (by
        have hnneg : -((n : ZMod (2 * n))) = (n : ZMod (2 * n)) := by
          rw [eq_comm, eq_neg_iff_add_eq_zero, ← Nat.cast_add, ← two_mul, ZMod.natCast_self]
        split_ifs <;> [right; left] <;> [rw [neg_add, hnneg]; rw [neg_add, hnneg]] <;> ring)
      rw [heq] at hz1; rw [hz1] at hz2; exact Fin.ext (by omega)
  · by_cases hj1_a3 : n ≤ j₁.val ∧ j₁.val < 2 * n - 1
    · have hj2_a3 : n ≤ j₂.val ∧ j₂.val < 2 * n - 1 := by
        have h1 := (hblock j₁).2.1 hj1_a3
        by_contra hnot
        by_cases hj2_a1 : j₂.val < n - 1
        · exact ((hblock j₂).1 hj2_a1).2 (hge_iff.mpr h1.2)
        · exact h1.1 (hlt_iff.mp ((hblock j₂).2.2 (by omega)).1)
      have hrestrict : (conjSignedPerm (typeDCycle2Equiv n hn) (stdSignedCycle n) ^ k) •
          (eVec (⟨j₂.val - n, by omega⟩ : Fin n) - eVec (⟨j₂.val - n + 1, by omega⟩ : Fin n)) =
          eVec (⟨j₁.val - n, by omega⟩ : Fin n) - eVec (⟨j₁.val - n + 1, by omega⟩ : Fin n) := by
        have hs : ∀ (j : Fin (4 * n - 2)) (hj : n ≤ j.val ∧ j.val < 2 * n - 1),
            (typeDRootEquiv (2 * n) (by omega) (typeDOrbitRep n hn j)).1 =
              eVec (rightIdx n ⟨j.val - n, by omega⟩) -
                eVec (rightIdx n ⟨j.val - n + 1, by omega⟩) := fun j hj ↦ by
          rw [typeDOrbitRep_simple n hn hj.2, typeDSimpleIdx_vec_of_lt n hn (by omega)]
          congr 1 <;> [skip; skip] <;> ext t <;>
            simp [eVec, Pi.single_apply, Fin.ext_iff] <;> omega
        rw [hs j₁ hj1_a3, hs j₂ hj2_a3, typeDCycle1_mul_typeDCycle2_zpow] at hk_vec
        ext i
        have hi := congrFun hk_vec (rightIdx n i)
        rw [pairEmbed_smul_rightIdx_apply] at hi
        have hfun : (fun t ↦ (eVec (rightIdx n ⟨j₂.val - n, by omega⟩) -
            eVec (rightIdx n ⟨j₂.val - n + 1, by omega⟩)) (rightIdx n t)) =
            eVec (⟨j₂.val - n, by omega⟩ : Fin n) -
              eVec (⟨j₂.val - n + 1, by omega⟩ : Fin n) := by
          ext t; simp [eVec, Pi.single_apply, Fin.ext_iff, Nat.add_left_cancel_iff]
        have hrhs : (eVec (rightIdx n ⟨j₁.val - n, by omega⟩) -
            eVec (rightIdx n ⟨j₁.val - n + 1, by omega⟩)) (rightIdx n i) =
            (eVec (⟨j₁.val - n, by omega⟩ : Fin n) -
              eVec (⟨j₁.val - n + 1, by omega⟩ : Fin n)) i := by
          simp [eVec, Pi.single_apply, Fin.ext_iff, Nat.add_left_cancel_iff]
        rw [hfun, hrhs] at hi
        exact hi
      have hdiff := @conj_zpow_diff_invariant n hn (typeDCycle2Equiv n hn) k
        ⟨j₂.val - n, by omega⟩ ⟨j₂.val - n + 1, by omega⟩
        ⟨j₁.val - n, by omega⟩ ⟨j₁.val - n + 1, by omega⟩
        (Fin.ext_iff.not.mpr (by dsimp; omega)) (Fin.ext_iff.not.mpr (by dsimp; omega)) hrestrict
      rw [typeDCycle2_u_diff n hn (by omega), typeDCycle2_u_diff n hn (by omega)] at hdiff
      have hz1 := zmod_pm_n_natAbs hn (by omega : 1 ≤ n - 1 - (j₁.val - n)) (by omega)
        (z := (if (n + (j₁.val - n)) % 2 = 0 then -((n - 1 - (j₁.val - n) : ℕ) : ZMod (2 * n))
          else ((n - 1 - (j₁.val - n) : ℕ) : ZMod (2 * n))) + n)
        (by split_ifs <;> [right; left] <;> ring)
      rcases hdiff with heq | heq
      · have hz2 := zmod_pm_n_natAbs hn (by omega : 1 ≤ n - 1 - (j₂.val - n)) (by omega)
          (z := (if (n + (j₂.val - n)) % 2 = 0 then -((n - 1 - (j₂.val - n) : ℕ) : ZMod (2 * n))
            else ((n - 1 - (j₂.val - n) : ℕ) : ZMod (2 * n))) + n)
          (by split_ifs <;> [right; left] <;> ring)
        rw [heq] at hz1; rw [hz1] at hz2; exact Fin.ext (by omega)
      · have hz2 := zmod_pm_n_natAbs hn (by omega : 1 ≤ n - 1 - (j₂.val - n)) (by omega)
          (z := -((if (n + (j₂.val - n)) % 2 = 0 then -((n - 1 - (j₂.val - n) : ℕ) : ZMod (2 * n))
            else ((n - 1 - (j₂.val - n) : ℕ) : ZMod (2 * n))) + n)) (by
          have hnneg : -((n : ZMod (2 * n))) = (n : ZMod (2 * n)) := by
            rw [eq_comm, eq_neg_iff_add_eq_zero, ← Nat.cast_add, ← two_mul, ZMod.natCast_self]
          split_ifs <;> [left; right] <;> [rw [neg_add, hnneg]; rw [neg_add, hnneg]] <;> ring)
        rw [heq] at hz1; rw [hz1] at hz2; exact Fin.ext (by omega)
    · have hj1_m : j₁.val = n - 1 ∨ 2 * n - 1 ≤ j₁.val := by omega
      have hj2_m : j₂.val = n - 1 ∨ 2 * n - 1 ≤ j₂.val := by
        have h1 := (hblock j₁).2.2 hj1_m
        by_contra hnot
        by_cases hj2_a1 : j₂.val < n - 1
        · exact ((hblock j₂).1 hj2_a1).2 (hge_iff.mpr h1.2)
        · exact ((hblock j₂).2.1 (by omega)).1 (hlt_iff.mpr h1.1)
      have hmixed_vec : ∀ j : Fin (4 * n - 2), (j.val = n - 1 ∨ 2 * n - 1 ≤ j.val) →
          (typeDRootEquiv (2 * n) (by omega) (typeDOrbitRep n hn j)).1 =
            eVec (leftIdx n (mixedData n hn j).1) +
              (if (mixedData n hn j).2.2 then (-1 : ℤ) else 1) •
                eVec (rightIdx n (mixedData n hn j).2.1) := fun j hjm ↦ by
        dsimp only [mixedData]
        rcases hjm with hjm | hjm
        · rw [typeDOrbitRep_simple n hn (by omega), typeDSimpleIdx_vec_of_lt n hn (by omega)]
          simp only [hjm, ↓reduceIte, neg_one_smul, sub_eq_add_neg]
          ext t; simp [eVec, Pi.single_apply, Fin.ext_iff, show n - 1 + 1 = n by omega]
        · by_cases h2 : j.val = 2 * n - 1
          · rw [typeDOrbitRep_beta n hn h2, typeDRootEquiv_typeDBeta]
            simp only [h2, show 2 * n - 1 ≠ n - 1 by omega, ↓reduceIte, Bool.false_eq_true]
            ext t; simp [eVec, Pi.single_apply, Fin.ext_iff]
          · by_cases h3 : j.val < 3 * n - 1
            · rw [typeDOrbitRep_eta n hn (by omega) h3, typeDRootEquiv_typeDEta]
              have hne : j.val ≠ n - 1 := by omega
              simp only [hne, h2, h3, ↓reduceIte]
              ext t; simp [eVec, Pi.single_apply, Fin.ext_iff, sub_eq_add_neg]
            · by_cases h4 : j.val = 3 * n - 1
              · rw [typeDOrbitRep_nu0 n hn h4, typeDRootEquiv_typeDNu]
                simp only [h4, show 3 * n - 1 ≠ n - 1 by omega,
                  show 3 * n - 1 ≠ 2 * n - 1 by omega, show ¬ 3 * n - 1 < 3 * n - 1 by omega,
                  ↓reduceIte]
                ext t; simp [eVec, Pi.single_apply, Fin.ext_iff, sub_eq_add_neg]
              · rw [typeDOrbitRep_nu n hn (by omega), typeDRootEquiv_typeDNu]
                have hne : j.val ≠ n - 1 := by omega
                simp only [hne, h2, h3, h4, ↓reduceIte]
                ext t; simp [eVec, Pi.single_apply, Fin.ext_iff, sub_eq_add_neg]
      rw [hmixed_vec j₁ hj1_m, hmixed_vec j₂ hj2_m] at hk_vec
      have hzeq := (mixedInvNat_zmod_eq n hn j₂ hj2_m).trans
        ((mixed_invariant_eq n hn k hk_vec).trans (mixedInvNat_zmod_eq n hn j₁ hj1_m).symm)
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (mixedInvNat_lt n hn j₂),
        Nat.mod_eq_of_lt (mixedInvNat_lt n hn j₁)] at hzeq
      exact eq_of_mixedInvNat_eq hn hj1_m hj2_m hzeq.symm

/-- All `4 * n - 2` explicit orbit representatives `typeDOrbitRep n hn` lie in distinct
`\langle \sigma \rangle`-orbits. -/
theorem typeDOrbitRep_injective_orbits (n : ℕ) (hn : 2 ≤ n) :
    Function.Injective (fun j : Fin (4 * n - 2) ↦
      (Quotient.mk'' (typeDOrbitRep n hn j) :
        Quotient (MulAction.orbitRel (Subgroup.zpowers (typeDSigma n hn))
          (Fin (DynkinType.D (2 * n)).numRoots)))) :=
  fun _ _ h ↦ typeDOrbitRep_klass_eq hn h

/-- The number of `\langle \sigma \rangle`-orbits on the roots of `D_{2n}` is `4 * n - 2`
(using `Nat.card`). -/
theorem natCard_quotient_typeDSigma (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers (typeDSigma n hn))
      (Fin (DynkinType.D (2 * n)).numRoots))) = 4 * n - 2 := by
  classical
  have hfinW : Finite (typeDRootSystem n hn).weylGroup := RootPairing.finite_weylGroup _
  let instW : Fintype (typeDRootSystem n hn).weylGroup := Fintype.ofFinite _
  let G := Subgroup.zpowers (typeDSigma n hn)
  let I := Fin (DynkinType.D (2 * n)).numRoots
  let _instQ : Fintype (Quotient (MulAction.orbitRel G I)) := Fintype.ofFinite _
  have heq := MulAction.selfEquivOrbitsQuotientProd (G := G) (X := I)
    (stabilizer_typeDSigma_eq_bot n hn)
  have hcard := Fintype.card_congr heq
  have hcI : Fintype.card I = 2 * (2 * n) * (2 * n - 1) :=
    (Fintype.card_fin _).trans (DynkinType.numRoots_D (2 * n))
  rw [Fintype.card_prod, hcI] at hcard
  have hg : Fintype.card ↥G = 2 * n := by
    change Fintype.card ↥(Subgroup.zpowers (typeDSigma n hn)) = 2 * n
    rw [Fintype.card_zpowers, orderOf_typeDSigma n hn]
  rw [hg] at hcard
  have hprod : 2 * (2 * n) * (2 * n - 1) = (4 * n - 2) * (2 * n) := by
    rw [show 4 * n - 2 = 2 * (2 * n - 1) by omega]; ring
  rw [hprod] at hcard
  have hq : Fintype.card (Quotient (MulAction.orbitRel G I)) = 4 * n - 2 :=
    Nat.mul_right_cancel (by omega) hcard.symm
  exact Nat.card_eq_fintype_card.trans hq

/-- The number of `\langle \sigma \rangle`-orbits on the roots of `D_{2n}` is `4 * n - 2`. -/
theorem typeDOrbitRep_card_quotient (n : ℕ) (hn : 2 ≤ n)
    [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers (typeDSigma n hn))
      (Fin (DynkinType.D (2 * n)).numRoots)))] :
    Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers (typeDSigma n hn))
      (Fin (DynkinType.D (2 * n)).numRoots))) = 4 * n - 2 :=
  Nat.card_eq_fintype_card.symm.trans (natCard_quotient_typeDSigma n hn)

/-- Every root of `D_{2n}` lies in the `\langle \sigma \rangle`-orbit of a unique representative
`typeDOrbitRep n hn j` (`j : Fin (4 * n - 2)`). -/
theorem typeDOrbitRep_orbit_cover (n : ℕ) (hn : 2 ≤ n)
    (r : Fin (DynkinType.D (2 * n)).numRoots) :
    ∃! j : Fin (4 * n - 2),
      r ∈ MulAction.orbit (Subgroup.zpowers (typeDSigma n hn)) (typeDOrbitRep n hn j) := by
  classical
  let G := Subgroup.zpowers (typeDSigma n hn)
  let I := Fin (DynkinType.D (2 * n)).numRoots
  let Ω := Quotient (MulAction.orbitRel G I)
  let _instΩ : Fintype Ω := Fintype.ofFinite _
  let f : Fin (4 * n - 2) → Ω := fun j ↦ Quotient.mk'' (typeDOrbitRep n hn j)
  have hbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ?_
    refine ⟨typeDOrbitRep_injective_orbits n hn, ?_⟩
    rw [Fintype.card_fin, typeDOrbitRep_card_quotient n hn]
  obtain ⟨j, hj⟩ := hbij.2 (Quotient.mk'' r)
  refine ⟨j, ?_, ?_⟩
  · have hrel : MulAction.orbitRel G I (typeDOrbitRep n hn j) r := Quotient.exact hj
    rw [MulAction.orbitRel_apply, ← MulAction.orbit_eq_iff] at hrel
    change r ∈ MulAction.orbit G (typeDOrbitRep n hn j)
    rw [hrel]
    exact MulAction.mem_orbit_self _
  · intro j' hj'
    have hj_mk : f j' = Quotient.mk'' r := by
      refine Quotient.sound ?_
      change MulAction.orbitRel G I (typeDOrbitRep n hn j') r
      rw [MulAction.orbitRel_apply]
      exact MulAction.orbit_eq_iff.mp (MulAction.orbit_eq_iff.mpr hj').symm
    exact hbij.1 (hj_mk.trans hj.symm)

/-- Equivalence between `Fin (4 * n - 2)` and the `\langle \sigma \rangle`-orbit quotient. -/
noncomputable def typeDOrbitRepEquivQuotient (n : ℕ) (hn : 2 ≤ n) :
    Fin (4 * n - 2) ≃
      Quotient (MulAction.orbitRel (Subgroup.zpowers (typeDSigma n hn))
        (Fin (DynkinType.D (2 * n)).numRoots)) := by
  classical
  let G := Subgroup.zpowers (typeDSigma n hn)
  let I := Fin (DynkinType.D (2 * n)).numRoots
  let Ω := Quotient (MulAction.orbitRel G I)
  let _instΩ : Fintype Ω := Fintype.ofFinite _
  exact Equiv.ofBijective (fun j ↦ Quotient.mk'' (typeDOrbitRep n hn j))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨typeDOrbitRep_injective_orbits n hn,
       by rw [Fintype.card_fin, typeDOrbitRep_card_quotient n hn]⟩)

end OrbitDistinctness

end Papers.arxiv_2606_23887
