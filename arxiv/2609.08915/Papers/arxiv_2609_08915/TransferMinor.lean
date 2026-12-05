module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Enkai Zhang, "Sharp order-preserving integer models for short additive equalities",
arXiv:2609.08915, https://arxiv.org/abs/2609.08915. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_08915.Elementary
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer-Minor Lemma and One-Dimensional Kernels

Unit-transfer decomposition of deleted balanced vectors, unit-transfer minor bound `|det| ≤ 1`,
Shin's transfer-minor estimate (`M-lem:mass-minor`), ordering-boundary rows
(`M-rem:mass-minor-rows`), cofactor construction for one-dimensional kernels (`M-cor:max-rank`),
and rank-`(m - 2)` sharpness witnesses from Section 2 (`M-sec:prelim`) of Enkai Zhang,
*Sharp order-preserving integer models for short additive equalities* (`arXiv:2609.08915`).

## Main declarations

- `IsUnitTransfer`, `isUnitTransfer_iff_balancedMass_restoreZero_le_one`,
  `IsBalanced.exists_sum_balancedMass_eq_one`, `exists_sum_isUnitTransfer`,
  `IsBalanced.exists_deleteZero_sum_isUnitTransfer`.
- `abs_det_le_one_of_isUnitTransfer`, `det_abs_le_prod_mass`, `det_abs_le_prod_mass_square`,
  `det_abs_le_prod_mass_restoreZero`.
- `orderBoundaryRow`, `isUnitTransfer_orderBoundaryRow`,
  `balancedMass_restoreZero_orderBoundaryRow`, `dotReal_restoreZero_orderBoundaryRow_zero`,
  `dotReal_restoreZero_orderBoundaryRow_succ`.
- `cofactorVec`, `row_dot_cofactorVec`, `cofactorVec_ne_zero`, `exists_zeroProfile_basis`,
  `max_rank_primitive_model_of_basis`, `max_rank_primitive_model`.
- `four_rank_two_sharp`, `max_rank_power_sharp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_08915

section UnitTransfersAndMinors

/-- A vector `u : Fin n → ℤ` is a projected unit transfer if it is `0`, `±e_i`, or `e_i - e_j`. -/
def IsUnitTransfer {n : ℕ} (u : Fin n → ℤ) : Prop :=
  u = 0 ∨ (∃ i : Fin n, u = Pi.single i 1 ∨ u = Pi.single i (-1)) ∨
    ∃ i j : Fin n, u = Pi.single i 1 - Pi.single j 1

/-- Definitional unfolding of `IsUnitTransfer`. -/
theorem isUnitTransfer_def {n : ℕ} (u : Fin n → ℤ) :
    IsUnitTransfer u =
      (u = 0 ∨ (∃ i : Fin n, u = Pi.single i 1 ∨ u = Pi.single i (-1)) ∨
        ∃ i j : Fin n, u = Pi.single i 1 - Pi.single j 1) := rfl

/-- The zero vector is a projected unit transfer. -/
@[simp] theorem isUnitTransfer_zero {n : ℕ} : IsUnitTransfer (0 : Fin n → ℤ) := Or.inl rfl

/-- The standard basis vector `e_i` is a projected unit transfer. -/
theorem isUnitTransfer_single_one {n : ℕ} (i : Fin n) :
    IsUnitTransfer (Pi.single i (1 : ℤ)) := Or.inr (Or.inl ⟨i, Or.inl rfl⟩)

/-- The negated basis vector `-e_i` is a projected unit transfer. -/
theorem isUnitTransfer_single_neg_one {n : ℕ} (i : Fin n) :
    IsUnitTransfer (Pi.single i (-1 : ℤ)) := Or.inr (Or.inl ⟨i, Or.inr rfl⟩)

/-- The difference `e_i - e_j` is a projected unit transfer. -/
theorem isUnitTransfer_single_sub_single {n : ℕ} (i j : Fin n) :
    IsUnitTransfer (Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ)) := Or.inr (Or.inr ⟨i, j, rfl⟩)

private lemma neg_pi_single_eq {n : ℕ} (i : Fin n) (c : ℤ) :
    -(Pi.single i c : Fin n → ℤ) = Pi.single i (-c) := by
  ext k; by_cases hk : k = i <;> simp [hk]

/-- Negating a projected unit transfer gives a projected unit transfer. -/
theorem IsUnitTransfer.neg {n : ℕ} {u : Fin n → ℤ} (hu : IsUnitTransfer u) :
    IsUnitTransfer (-u) := by
  rw [isUnitTransfer_def] at hu
  rcases hu with rfl | ⟨i, rfl | rfl⟩ | ⟨i, j, rfl⟩
  · simp
  · rw [neg_pi_single_eq]; exact isUnitTransfer_single_neg_one i
  · rw [neg_pi_single_eq]; norm_num; exact isUnitTransfer_single_one i
  · rw [neg_sub]; exact isUnitTransfer_single_sub_single j i

private lemma pi_single_comp_of_injective {s n : ℕ} {col : Fin s → Fin n}
    (hcol : Function.Injective col) (i : Fin n) (c : ℤ) :
    (Pi.single i c ∘ col = 0) ∨ ∃ i' : Fin s, Pi.single i c ∘ col = Pi.single i' c := by
  by_cases hi : ∃ i' : Fin s, col i' = i
  · obtain ⟨i', rfl⟩ := hi
    exact Or.inr ⟨i', funext fun k ↦ by simp [Pi.single_apply, hcol.eq_iff]⟩
  · exact Or.inl (funext fun k ↦ by have hne : col k ≠ i := fun h ↦ hi ⟨k, h⟩; simp [hne])

/-- Restricting a projected unit transfer along an injective column selection preserves
`IsUnitTransfer`. -/
theorem IsUnitTransfer.comp {s n : ℕ} {u : Fin n → ℤ} (hu : IsUnitTransfer u)
    {col : Fin s → Fin n} (hcol : Function.Injective col) : IsUnitTransfer (u ∘ col) := by
  rw [isUnitTransfer_def] at hu
  rcases hu with rfl | ⟨i, rfl | rfl⟩ | ⟨i, j, rfl⟩
  · simp
  · rcases pi_single_comp_of_injective hcol i 1 with h0 | ⟨i', hi'⟩
    · rw [h0]; exact isUnitTransfer_zero
    · rw [hi']; exact isUnitTransfer_single_one i'
  · rcases pi_single_comp_of_injective hcol i (-1) with h0 | ⟨i', hi'⟩
    · rw [h0]; exact isUnitTransfer_zero
    · rw [hi']; exact isUnitTransfer_single_neg_one i'
  · change IsUnitTransfer ((Pi.single i (1 : ℤ) ∘ col) - (Pi.single j 1 ∘ col))
    rcases pi_single_comp_of_injective hcol i 1 with hi0 | ⟨i', hi'⟩ <;>
      rcases pi_single_comp_of_injective hcol j 1 with hj0 | ⟨j', hj'⟩
    · rw [hi0, hj0, sub_zero]; exact isUnitTransfer_zero
    · rw [hi0, hj', zero_sub, neg_pi_single_eq]; exact isUnitTransfer_single_neg_one j'
    · rw [hi', hj0, sub_zero]; exact isUnitTransfer_single_one i'
    · rw [hi', hj']; exact isUnitTransfer_single_sub_single i' j'

private lemma restoreZero_zero_eq_zero {n : ℕ} : restoreZero (0 : Fin n → ℤ) = 0 := by
  ext i; refine Fin.cases (by simp [restoreZero_zero]) (fun j ↦ ?_) i
  rw [restoreZero_succ]; rfl

private lemma restoreZero_single {n : ℕ} (i : Fin n) (c : ℤ) :
    restoreZero (Pi.single i c : Fin n → ℤ) =
      (Pi.single i.succ c : Fin (n + 1) → ℤ) - Pi.single (0 : Fin (n + 1)) c := by
  ext k; refine Fin.cases ?_ (fun j ↦ ?_) k
  · simp [restoreZero_zero, Pi.single_apply, (Fin.succ_ne_zero i).symm]
  · simp [restoreZero_succ, Pi.single_apply, Fin.succ_ne_zero]

private lemma restoreZero_single_sub_single {n : ℕ} (i j : Fin n) :
    restoreZero ((Pi.single i (1 : ℤ) : Fin n → ℤ) - Pi.single j 1) =
      (Pi.single i.succ 1 : Fin (n + 1) → ℤ) - Pi.single j.succ 1 := by
  ext k; refine Fin.cases ?_ (fun l ↦ ?_) k
  · simp [restoreZero_zero, Finset.sum_sub_distrib, (Fin.succ_ne_zero _).symm]
  · simp [restoreZero_succ, Pi.single_apply]

private lemma balancedMass_single_sub_single {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    balancedMass ((Pi.single a (1 : ℤ) : Fin m → ℤ) - Pi.single b 1) = 1 := by
  rw [balancedMass_def]
  have hc : ∀ k : Fin m,
      ((Pi.single a (1 : ℤ) - Pi.single b (1 : ℤ) : Fin m → ℤ) k).toNat =
        if k = a then 1 else 0 := fun k ↦ by
    rw [Pi.sub_apply, Pi.single_apply, Pi.single_apply]
    split_ifs with h1 h2 <;> simp_all
  rw [Finset.sum_congr rfl fun k _ ↦ by simpa [Pi.sub_apply] using hc k]
  simp

private lemma exists_unique_pos_of_balancedMass_eq_one {m : ℕ} {δ : Fin m → ℤ}
    (hm : balancedMass δ = 1) : ∃ a : Fin m, δ a = 1 ∧ ∀ k, k ≠ a → δ k ≤ 0 := by
  have hex : ∃ a : Fin m, (δ a).toNat ≠ 0 := by
    by_contra h; push Not at h
    have hz : balancedMass δ = 0 := by rw [balancedMass_def]; exact Finset.sum_eq_zero fun x _ ↦ h x
    omega
  obtain ⟨a, ha⟩ := hex
  have hale : (δ a).toNat ≤ 1 := by
    have hs := Finset.single_le_sum (f := fun x : Fin m ↦ (δ x).toNat)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
    rw [← balancedMass_def] at hs; omega
  refine ⟨a, by omega, fun k hka ↦ ?_⟩
  have hsum : (δ a).toNat + (δ k).toNat ≤ balancedMass δ := by
    rw [balancedMass_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    exact Nat.add_le_add_left (Finset.single_le_sum (f := fun x : Fin m ↦ (δ x).toNat)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hka, Finset.mem_univ k⟩)) _
  omega

/-- A vector `u : Fin n → ℤ` is a projected unit transfer iff `balancedMass (restoreZero u) ≤ 1`. -/
theorem isUnitTransfer_iff_balancedMass_restoreZero_le_one {n : ℕ} (u : Fin n → ℤ) :
    IsUnitTransfer u ↔ balancedMass (restoreZero u) ≤ 1 := by
  constructor
  · intro hu; rw [isUnitTransfer_def] at hu
    rcases hu with rfl | ⟨i, rfl | rfl⟩ | ⟨i, j, rfl⟩
    · rw [restoreZero_zero_eq_zero, balancedMass_zero]; exact Nat.zero_le 1
    · rw [restoreZero_single, balancedMass_single_sub_single (Fin.succ_ne_zero i)]
    · have h : restoreZero (Pi.single i (-1 : ℤ)) =
          (Pi.single (0 : Fin (n + 1)) 1 : Fin (n + 1) → ℤ) - Pi.single i.succ 1 := by
        ext k; rw [restoreZero_single, Pi.sub_apply, Pi.sub_apply, Pi.single_apply,
          Pi.single_apply, Pi.single_apply, Pi.single_apply]
        split_ifs <;> omega
      rw [h, balancedMass_single_sub_single (Fin.succ_ne_zero i).symm]
    · by_cases hij : i = j
      · subst hij; simp [restoreZero_zero_eq_zero]
      · rw [restoreZero_single_sub_single,
          balancedMass_single_sub_single (fun h ↦ hij (Fin.succ_injective n h))]
  · intro hle
    let δ := restoreZero u
    have hle' : balancedMass δ ≤ 1 := hle
    have hbal : IsBalanced δ := isBalanced_restoreZero u
    by_cases hm0 : balancedMass δ = 0
    · have hδ0 := hbal.balancedMass_eq_zero_iff.mp hm0
      have hu0 : u = 0 := by
        ext i; rw [← deleteZero_restoreZero u, ← show δ = restoreZero u from rfl, hδ0,
          deleteZero_apply]; rfl
      rw [hu0]; exact isUnitTransfer_zero
    · obtain ⟨a, ha1, hpos⟩ := exists_unique_pos_of_balancedMass_eq_one (by omega :
        balancedMass δ = 1)
      obtain ⟨b, hb1n, hneg⟩ := exists_unique_pos_of_balancedMass_eq_one (by
        rw [hbal.balancedMass_neg_eq]; omega : balancedMass (-δ) = 1)
      have hb1 : δ b = -1 := by simp only [Pi.neg_apply] at hb1n; omega
      have hδ_eq : δ = (Pi.single a (1 : ℤ) : Fin (n + 1) → ℤ) - Pi.single b 1 := by
        ext k; rw [Pi.sub_apply, Pi.single_apply, Pi.single_apply]
        by_cases hka : k = a <;> by_cases hkb : k = b
        · subst hka; subst hkb; omega
        · subst hka; simp [ha1, hkb]
        · subst hkb; simp [hb1, hka]
        · have := hpos k hka; have := hneg k hkb; simp only [Pi.neg_apply] at this
          simp [hka, hkb]; omega
      have hdel : ∀ k : Fin n, u k = δ k.succ := fun k ↦ by
        rw [← deleteZero_restoreZero u, deleteZero_apply]
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
      · omega
      · rw [show u = Pi.single j (-1) from funext fun k ↦ by
          rw [hdel, hδ_eq, Pi.sub_apply, Pi.single_apply, Pi.single_apply, Pi.single_apply]
          simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj, zero_sub]
          split_ifs <;> rfl]
        exact isUnitTransfer_single_neg_one j
      · rw [show u = Pi.single i 1 from funext fun k ↦ by
          rw [hdel, hδ_eq, Pi.sub_apply, Pi.single_apply, Pi.single_apply, Pi.single_apply]
          simp [Fin.succ_ne_zero]]
        exact isUnitTransfer_single_one i
      · rw [show u = Pi.single i 1 - Pi.single j 1 from funext fun k ↦ by
          rw [hdel, hδ_eq, Pi.sub_apply, Pi.sub_apply]; simp [Pi.single_apply]]
        exact isUnitTransfer_single_sub_single i j

/-- `IsUnitTransfer u` characterizes deleted rows of balanced vectors of mass at most `1`. -/
theorem isUnitTransfer_iff_isBalanced_and_balancedMass_le_one {n : ℕ} (u : Fin n → ℤ) :
    IsUnitTransfer u ↔ IsBalanced (restoreZero u) ∧ balancedMass (restoreZero u) ≤ 1 :=
  ⟨fun h ↦ ⟨isBalanced_restoreZero u, (isUnitTransfer_iff_balancedMass_restoreZero_le_one u).mp h⟩,
   fun h ↦ (isUnitTransfer_iff_balancedMass_restoreZero_le_one u).mpr h.2⟩

/-- Every balanced vector of mass `h` decomposes as a sum of `h` balanced vectors of mass `1`. -/
theorem IsBalanced.exists_sum_balancedMass_eq_one {m : ℕ} {δ : Fin m → ℤ} (hbal : IsBalanced δ) :
    ∃ u : Fin (balancedMass δ) → (Fin m → ℤ),
      (∀ j, IsBalanced (u j) ∧ balancedMass (u j) = 1) ∧ δ = ∑ j, u j := by
  suffices h : ∀ k : ℕ, ∀ γ : Fin m → ℤ, IsBalanced γ → balancedMass γ = k →
      ∃ u : Fin k → (Fin m → ℤ),
        (∀ j, IsBalanced (u j) ∧ balancedMass (u j) = 1) ∧ γ = ∑ j, u j from
    h (balancedMass δ) δ hbal rfl
  intro k; induction k with
  | zero => intro γ hγ hm; exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, by
      simp [hγ.balancedMass_eq_zero_iff.mp hm]⟩
  | succ k ih =>
    intro γ hγ hm
    have find_pos : ∀ η : Fin m → ℤ, balancedMass η = k + 1 → ∃ x : Fin m, 0 < η x := by
      intro η hη; by_contra hn; push Not at hn
      have hz : balancedMass η = 0 := by
        rw [balancedMass_def]; exact Finset.sum_eq_zero fun x _ ↦ Int.toNat_of_nonpos (hn x)
      omega
    obtain ⟨a, ha⟩ := find_pos γ hm
    obtain ⟨b, hb'⟩ := find_pos (-γ) (by rw [hγ.balancedMass_neg_eq, hm])
    have hb : γ b < 0 := by simp only [Pi.neg_apply] at hb'; omega
    have hab : a ≠ b := fun h ↦ by subst h; omega
    let e : Fin m → ℤ := (Pi.single a (1 : ℤ) : Fin m → ℤ) - Pi.single b 1
    have he_bal : IsBalanced e := by rw [isBalanced_iff]; simp [e, Finset.sum_sub_distrib]
    have he_mass : balancedMass e = 1 := balancedMass_single_sub_single hab
    let γ' : Fin m → ℤ := γ - e
    have hpt : ∀ i : Fin m, (γ' i).toNat + (e i).toNat = (γ i).toNat := fun i ↦ by
      dsimp [γ', e]; rw [Pi.single_apply, Pi.single_apply]
      by_cases hia : i = a <;> by_cases hib : i = b
      · subst hia; exact absurd hib hab
      · subst hia; simp [hib]; omega
      · subst hib; simp [hia]; omega
      · simp [hia, hib]
    have hadd : balancedMass γ' + balancedMass e = balancedMass γ := by
      rw [balancedMass_def, balancedMass_def, balancedMass_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hpt i
    obtain ⟨u', hu', hsum'⟩ := ih γ' (hγ.sub he_bal) (by omega)
    refine ⟨Fin.cons e u', fun j ↦ Fin.cases ⟨he_bal, he_mass⟩ hu' j, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    have htail : (∑ j : Fin k, (Fin.cons e u' : Fin (k + 1) → Fin m → ℤ) j.succ) =
        ∑ j : Fin k, u' j := by simp [Fin.cons_succ]
    rw [htail, ← hsum']; ext i; simp [γ']

/-- Every vector `v : Fin n → ℤ` decomposes as a sum of `balancedMass (restoreZero v)` projected
unit transfers. -/
theorem exists_sum_isUnitTransfer {n : ℕ} (v : Fin n → ℤ) :
    ∃ u : Fin (balancedMass (restoreZero v)) → (Fin n → ℤ),
      (∀ j, IsUnitTransfer (u j)) ∧ v = ∑ j, u j := by
  obtain ⟨u₀, hu₀, hsum⟩ := (isBalanced_restoreZero v).exists_sum_balancedMass_eq_one
  refine ⟨fun j ↦ deleteZero (u₀ j), fun j ↦ ?_, ?_⟩
  · rw [isUnitTransfer_iff_balancedMass_restoreZero_le_one, (hu₀ j).1.restoreZero_deleteZero,
      (hu₀ j).2]
  · ext i
    have hv : v i = (restoreZero v) i.succ := by
      rw [← deleteZero_restoreZero v, deleteZero_apply]; rfl
    have hsum_i := congrFun hsum i.succ
    rw [hv, hsum_i]; simp only [Finset.sum_apply, deleteZero_apply]

/-- The deleted row of a balanced vector `δ` of mass `h` decomposes as a sum of `h` projected unit
transfers. -/
theorem IsBalanced.exists_deleteZero_sum_isUnitTransfer {n : ℕ} {δ : Fin (n + 1) → ℤ}
    (hbal : IsBalanced δ) :
    ∃ u : Fin (balancedMass δ) → (Fin n → ℤ),
      (∀ j, IsUnitTransfer (u j)) ∧ deleteZero δ = ∑ j, u j := by
  obtain ⟨u₀, hu₀, hsum⟩ := hbal.exists_sum_balancedMass_eq_one
  refine ⟨fun j ↦ deleteZero (u₀ j), fun j ↦ ?_, ?_⟩
  · rw [isUnitTransfer_iff_balancedMass_restoreZero_le_one, (hu₀ j).1.restoreZero_deleteZero,
      (hu₀ j).2]
  · ext i
    have hsum_i := congrFun hsum i.succ
    rw [deleteZero_apply, hsum_i]; simp only [Finset.sum_apply, deleteZero_apply]

/-- Every square matrix whose rows are projected unit transfers has determinant `0`, `1`, or `-1`.
-/
theorem abs_det_le_one_of_isUnitTransfer {s : ℕ} {M : Matrix (Fin s) (Fin s) ℤ}
    (hM : ∀ i, IsUnitTransfer (M i)) : |M.det| ≤ 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    by_cases h0 : ∃ i₀ : Fin (s + 1), M i₀ = 0
    · obtain ⟨i₀, hi₀⟩ := h0
      rw [Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ congrFun hi₀ j, abs_zero]; exact zero_le_one
    · by_cases hsingle : ∃ i₀ j₀ : Fin (s + 1), ∃ c : ℤ,
          (c = 1 ∨ c = -1) ∧ M i₀ = Pi.single j₀ c
      · obtain ⟨i₀, j₀, c, hc, hi₀⟩ := hsingle
        have hc_abs : |c| = 1 := by rcases hc with rfl | rfl <;> simp
        rw [Matrix.det_succ_row M i₀, Finset.sum_eq_single j₀]
        · rw [hi₀, Pi.single_eq_same, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
            one_mul, hc_abs, one_mul]
          exact ih fun i ↦ (hM (i₀.succAbove i)).comp Fin.succAbove_right_injective
        · intro j _ hj; simp [show M i₀ j = 0 by rw [hi₀, Pi.single_eq_of_ne hj]]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · push Not at h0 hsingle
        have hmul : M.mulVec (fun _ ↦ (1 : ℤ)) = 0 := by
          ext i; have hi := hM i; rw [isUnitTransfer_def] at hi
          rcases hi with hz | ⟨j, hj | hj⟩ | ⟨a, b, hab⟩
          · exact absurd hz (h0 i)
          · exact absurd hj (hsingle i j 1 (Or.inl rfl))
          · exact absurd hj (hsingle i j (-1) (Or.inr rfl))
          · simp [Matrix.mulVec, dotProduct, hab, Finset.sum_sub_distrib]
        rw [Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hmul (i := 0)
          (one_mem (nonZeroDivisors ℤ)), abs_zero]
        exact zero_le_one

/-- Every square matrix of projected unit transfers has determinant in `{0, 1, -1}`. -/
theorem det_eq_zero_or_one_or_neg_one_of_isUnitTransfer {s : ℕ} {M : Matrix (Fin s) (Fin s) ℤ}
    (hM : ∀ i, IsUnitTransfer (M i)) : M.det = 0 ∨ M.det = 1 ∨ M.det = -1 := by
  have := abs_le.mp (abs_det_le_one_of_isUnitTransfer hM); omega

/-- **Transfer-minor lemma (`M-lem:mass-minor`)**: any `s × s` minor formed from deleted rows of
balanced vectors `δ i` satisfies `|det| ≤ ∏ i, balancedMass (δ i)`. -/
theorem det_abs_le_prod_mass {s n : ℕ} (δ : Fin s → (Fin (n + 1) → ℤ))
    (hbal : ∀ i, IsBalanced (δ i)) (col : Fin s → Fin n) :
    |(Matrix.of fun i j ↦ deleteZero (δ i) (col j)).det| ≤
      ∏ i : Fin s, (balancedMass (δ i) : ℤ) := by
  by_cases hcol : Function.Injective col
  · choose u hu_unit hu_sum using fun i ↦ (hbal i).exists_deleteZero_sum_isUnitTransfer
    let v : ∀ i : Fin s, Fin (balancedMass (δ i)) → (Fin s → ℤ) := fun i k j ↦ u i k (col j)
    have hM : Matrix.of (fun i j ↦ deleteZero (δ i) (col j)) =
        fun i ↦ ∑ k : Fin (balancedMass (δ i)), v i k := by
      ext i j; rw [Matrix.of_apply, hu_sum i, Finset.sum_apply, Finset.sum_apply]
    let f := (Matrix.detRowAlternating : (Fin s → ℤ) [⋀^Fin s]→ₗ[ℤ] ℤ).toMultilinearMap
    have hdet : (Matrix.of fun i j ↦ deleteZero (δ i) (col j)).det =
        ∑ r : (∀ i : Fin s, Fin (balancedMass (δ i))), (Matrix.of fun i ↦ v i (r i)).det := by
      change f (Matrix.of fun i j ↦ deleteZero (δ i) (col j)) = _; rw [hM, f.map_sum]; rfl
    rw [hdet]
    calc |∑ r : (∀ i : Fin s, Fin (balancedMass (δ i))), (Matrix.of fun i ↦ v i (r i)).det|
        ≤ ∑ r : (∀ i : Fin s, Fin (balancedMass (δ i))),
            |(Matrix.of fun i ↦ v i (r i)).det| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : (∀ i : Fin s, Fin (balancedMass (δ i))), (1 : ℤ) :=
          Finset.sum_le_sum fun r _ ↦ abs_det_le_one_of_isUnitTransfer fun i ↦
            (hu_unit i (r i)).comp hcol
      _ = ∏ i : Fin s, (balancedMass (δ i) : ℤ) := by simp [Fintype.card_pi, Fintype.card_fin]
  · rw [Function.Injective] at hcol; push Not at hcol; obtain ⟨j₁, j₂, heq, hne⟩ := hcol
    rw [Matrix.det_zero_of_column_eq hne fun i ↦ by simp [heq], abs_zero]
    exact Finset.prod_nonneg fun i _ ↦ Int.natCast_nonneg _

/-- Square specialization of `det_abs_le_prod_mass` for `s × s` matrices of deleted balanced
rows. -/
theorem det_abs_le_prod_mass_square {s : ℕ} (δ : Fin s → (Fin (s + 1) → ℤ))
    (hbal : ∀ i, IsBalanced (δ i)) :
    |(Matrix.of fun i j ↦ deleteZero (δ i) j).det| ≤
      ∏ i : Fin s, (balancedMass (δ i) : ℤ) :=
  det_abs_le_prod_mass δ hbal id

/-- Transfer-minor bound phrased directly on `Fin n → ℤ` rows via `restoreZero`. -/
theorem det_abs_le_prod_mass_restoreZero {s n : ℕ} (v : Fin s → (Fin n → ℤ))
    (col : Fin s → Fin n) :
    |(Matrix.of fun i j ↦ v i (col j)).det| ≤
      ∏ i : Fin s, (balancedMass (restoreZero (v i)) : ℤ) := by
  simpa [deleteZero_restoreZero] using
    det_abs_le_prod_mass (fun i ↦ restoreZero (v i)) (fun i ↦ isBalanced_restoreZero (v i)) col

end UnitTransfersAndMinors

section OrderBoundaryRows

/-- Ordering-boundary rows (`M-rem:mass-minor-rows`): `e_0` for `i = 0`, and `e_i - e_{i-1}` for
`i > 0`. -/
def orderBoundaryRow {n : ℕ} (i : Fin n) : Fin n → ℤ :=
  if i.val = 0 then Pi.single i 1
  else Pi.single i 1 - Pi.single ⟨i.val - 1, by omega⟩ 1

/-- Definitional unfolding of `orderBoundaryRow`. -/
theorem orderBoundaryRow_def {n : ℕ} (i : Fin n) :
    orderBoundaryRow i =
      if i.val = 0 then Pi.single i 1
      else Pi.single i 1 - Pi.single ⟨i.val - 1, by omega⟩ 1 := rfl

/-- The `0`-th ordering-boundary row is `Pi.single 0 1`. -/
@[simp, grind =] theorem orderBoundaryRow_zero {n : ℕ} :
    orderBoundaryRow (0 : Fin (n + 1)) = Pi.single 0 1 := by
  rw [orderBoundaryRow_def]; simp

/-- The `j.succ`-th ordering-boundary row is `Pi.single j.succ 1 - Pi.single j.castSucc 1`. -/
@[simp, grind =] theorem orderBoundaryRow_succ {n : ℕ} (j : Fin n) :
    orderBoundaryRow j.succ = Pi.single j.succ 1 - Pi.single j.castSucc 1 := by
  have hprev : (⟨j.succ.val - 1, by omega⟩ : Fin (n + 1)) = j.castSucc := Fin.ext rfl
  rw [orderBoundaryRow_def, ite_eq_right_iff.mpr (fun h ↦ by simp at h), hprev]

/-- Every ordering-boundary row is a projected unit transfer. -/
theorem isUnitTransfer_orderBoundaryRow {n : ℕ} (i : Fin n) :
    IsUnitTransfer (orderBoundaryRow i) := by
  rw [orderBoundaryRow_def]; split_ifs
  · exact isUnitTransfer_single_one i
  · exact isUnitTransfer_single_sub_single i ⟨i.val - 1, by omega⟩

/-- Every ordering-boundary row determines a balanced vector of mass `1`
(`M-rem:mass-minor-rows`). -/
theorem balancedMass_restoreZero_orderBoundaryRow {n : ℕ} (i : Fin n) :
    balancedMass (restoreZero (orderBoundaryRow i)) = 1 := by
  have hle := (isUnitTransfer_iff_balancedMass_restoreZero_le_one _).mp
    (isUnitTransfer_orderBoundaryRow i)
  have hne_i : orderBoundaryRow i i ≠ 0 := by
    rw [orderBoundaryRow_def]; split_ifs
    · simp
    · have hlt : (⟨i.val - 1, by omega⟩ : Fin n) ≠ i := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [Pi.single_eq_of_ne hlt.symm]
  have hpos : balancedMass (restoreZero (orderBoundaryRow i)) ≠ 0 := fun hz ↦ hne_i (by
    have h0 := (isBalanced_restoreZero (orderBoundaryRow i)).balancedMass_eq_zero_iff.mp hz
    rw [← deleteZero_restoreZero (orderBoundaryRow i), h0, deleteZero_apply]; rfl)
  omega

/-- Pairing the `0`-th ordering-boundary row with any vector `y` extracts `y 0`. -/
theorem sum_orderBoundaryRow_zero_mul {n : ℕ} {R : Type*} [CommRing R] (y : Fin (n + 1) → R) :
    ∑ k : Fin (n + 1), (orderBoundaryRow (0 : Fin (n + 1)) k : R) * y k = y 0 := by
  simp [orderBoundaryRow_zero, Pi.single_apply]

/-- Pairing the `j.succ`-th ordering-boundary row with `y` extracts `y j.succ - y j.castSucc`. -/
theorem sum_orderBoundaryRow_succ_mul {n : ℕ} {R : Type*} [CommRing R] (j : Fin n)
    (y : Fin (n + 1) → R) :
    ∑ k : Fin (n + 1), (orderBoundaryRow j.succ k : R) * y k = y j.succ - y j.castSucc := by
  simp [orderBoundaryRow_succ, Pi.single_apply, sub_mul, Finset.sum_sub_distrib]

/-- Pairing `T` with `restoreZero (orderBoundaryRow 0)` equals `T 1 - T 0`
(`M-rem:mass-minor-rows`). -/
theorem dotReal_restoreZero_orderBoundaryRow_zero {n : ℕ} (T : Fin (n + 2) → ℝ) :
    dotReal T (restoreZero (orderBoundaryRow (0 : Fin (n + 1)))) = T 1 - T 0 := by
  rw [dotReal_restoreZero]
  simpa [Int.cast_id, translateZero_apply] using sum_orderBoundaryRow_zero_mul (translateZero T)

/-- Pairing `T` with `restoreZero (orderBoundaryRow j.succ)` equals
`T j.succ.succ - T j.castSucc.succ` (`M-rem:mass-minor-rows`). -/
theorem dotReal_restoreZero_orderBoundaryRow_succ {n : ℕ} (T : Fin (n + 2) → ℝ) (j : Fin n) :
    dotReal T (restoreZero (orderBoundaryRow j.succ)) = T j.succ.succ - T j.castSucc.succ := by
  rw [dotReal_restoreZero, sum_orderBoundaryRow_succ_mul j (translateZero T), translateZero_apply,
    translateZero_apply]
  ring

end OrderBoundaryRows

section OneDimensionalKernels

/-- The signed maximal minor (cofactor) vector of a `k × (k + 1)` integer matrix `B`. -/
def cofactorVec {k : ℕ} (B : Matrix (Fin k) (Fin (k + 1)) ℤ) (j : Fin (k + 1)) : ℤ :=
  (-1) ^ j.val * (B.submatrix id j.succAbove).det

/-- Definitional unfolding of `cofactorVec`. -/
theorem cofactorVec_def {k : ℕ} (B : Matrix (Fin k) (Fin (k + 1)) ℤ) :
    cofactorVec B = fun j : Fin (k + 1) ↦ (-1) ^ j.val * (B.submatrix id j.succAbove).det := rfl

/-- Pointwise evaluation of `cofactorVec`. -/
@[simp, grind =] theorem cofactorVec_apply {k : ℕ} (B : Matrix (Fin k) (Fin (k + 1)) ℤ)
    (j : Fin (k + 1)) :
    cofactorVec B j = (-1) ^ j.val * (B.submatrix id j.succAbove).det := rfl

/-- Pairing any vector `v : Fin (k + 1) → R` with `cofactorVec B` equals the determinant of
`Fin.cons v B` via Laplace expansion along row `0`. -/
theorem sum_mul_cofactorVec {k : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin k) (Fin (k + 1)) ℤ) (v : Fin (k + 1) → R) :
    ∑ j : Fin (k + 1), v j * (cofactorVec B j : R) =
      (Matrix.of (Fin.cons v fun i j ↦ (B i j : R))).det := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (Matrix.of (Fin.cons v fun i j ↦ (B i j : R))).submatrix Fin.succ j.succAbove =
      (B.submatrix id j.succAbove).map (Int.cast : ℤ → R) := by ext i l; simp
  have hcast : ((B.submatrix id j.succAbove).det : R) =
      ((Matrix.of (Fin.cons v fun i j ↦ (B i j : R))).submatrix Fin.succ j.succAbove).det := by
    rw [hsub, ← Int.cast_det]
  rw [cofactorVec_apply, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, hcast,
    Matrix.of_apply, Fin.cons_zero]
  ring

/-- Every row of `B` is orthogonal to `cofactorVec B`. -/
theorem row_dot_cofactorVec {k : ℕ} (B : Matrix (Fin k) (Fin (k + 1)) ℤ) (i : Fin k) :
    ∑ j : Fin (k + 1), B i j * cofactorVec B j = 0 := by
  have h := sum_mul_cofactorVec (R := ℤ) B (B i)
  simp only [Int.cast_id] at h
  rw [h]
  exact Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by ext c; rfl)

/-- If the rows of `B : Matrix (Fin k) (Fin (k + 1)) ℤ` are linearly independent over `ℚ`, then
`cofactorVec B ≠ 0`. -/
theorem cofactorVec_ne_zero {k : ℕ} {B : Matrix (Fin k) (Fin (k + 1)) ℤ}
    (hli : LinearIndependent ℚ (fun i j ↦ (B i j : ℚ))) : cofactorVec B ≠ 0 := by
  let u : Fin k → (Fin (k + 1) → ℚ) := fun i j ↦ (B i j : ℚ)
  let W : Submodule ℚ (Fin (k + 1) → ℚ) := Submodule.span ℚ (Set.range u)
  have hW_ne_top : W ≠ ⊤ := fun htop ↦ by
    have h1 : Module.finrank ℚ (Fin (k + 1) → ℚ) = k := by
      rw [← finrank_top ℚ (Fin (k + 1) → ℚ), ← htop, finrank_span_eq_card hli, Fintype.card_fin]
    rw [Module.finrank_fin_fun] at h1; omega
  have hj₀_ex : ∃ j₀ : Fin (k + 1), Pi.single j₀ (1 : ℚ) ∉ W := by
    by_contra h; push Not at h; apply hW_ne_top; rw [eq_top_iff]; intro x _
    rw [show x = ∑ j : Fin (k + 1), x j • Pi.single j (1 : ℚ) from by
      ext l; simp [Finset.sum_apply, Pi.single_apply]]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (h j)
  obtain ⟨j₀, hj₀⟩ := hj₀_ex
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ := Matrix.of (Fin.cons (Pi.single j₀ 1) u)
  have hM_li : LinearIndependent ℚ M.row := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsplit : c 0 • Pi.single j₀ (1 : ℚ) + ∑ i : Fin k, c i.succ • u i = 0 := by
      simpa [M, Fin.sum_univ_succ] using hc
    have hc0 : c 0 = 0 := by
      by_contra hne; apply hj₀
      have heq : Pi.single j₀ (1 : ℚ) = -(c 0)⁻¹ • ∑ i : Fin k, c i.succ • u i := by
        have h1 := eq_neg_of_add_eq_zero_left hsplit
        calc Pi.single j₀ (1 : ℚ) = (c 0)⁻¹ • (c 0 • Pi.single j₀ (1 : ℚ)) := by
              rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = -(c 0)⁻¹ • ∑ i : Fin k, c i.succ • u i := by rw [h1]; simp
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have htail : ∑ i : Fin k, c i.succ • u i = 0 := by simpa [hc0] using hsplit
    exact fun i ↦ Fin.cases hc0 (Fintype.linearIndependent_iff.mp hli (fun j ↦ c j.succ) htail) i
  have hMdet : M.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_row_iff_isUnit.mp hM_li)).ne_zero
  have hsum : (cofactorVec B j₀ : ℚ) = M.det := by
    simpa [Pi.single_apply] using sum_mul_cofactorVec (R := ℚ) B (Pi.single j₀ (1 : ℚ))
  intro hz; exact hMdet (by rw [← hsum, congrFun hz j₀, Pi.zero_apply, Int.cast_zero])

/-- The last entry of `cofactorVec B` is bounded in absolute value by the product of the masses
of the rows of `B` (after `restoreZero`). -/
theorem abs_cofactorVec_last_le {k : ℕ} (B : Matrix (Fin k) (Fin (k + 1)) ℤ) :
    |cofactorVec B (Fin.last k)| ≤ ∏ i : Fin k, (balancedMass (restoreZero (B i)) : ℤ) := by
  rw [cofactorVec_apply, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hsub : B.submatrix id (Fin.last k).succAbove =
      Matrix.of fun i (j : Fin k) ↦ B i ((Fin.last k).succAbove j) := by ext i j; rfl
  rw [hsub]; exact det_abs_le_prod_mass_restoreZero B (Fin.last k).succAbove

/-- Every real alphabet `T` has a basis of `shortRelSubspace q T` consisting of deleted rows of
elements of `zeroProfile q T`. -/
theorem exists_zeroProfile_basis {n : ℕ} (q : ℕ) (T : Fin (n + 1) → ℝ) :
    ∃ δ : Fin (shortRelRank q T) → (Fin (n + 1) → ℤ),
      (∀ j, δ j ∈ zeroProfile q T) ∧
      LinearIndependent ℚ (fun j i ↦ (deleteZero (δ j) i : ℚ)) ∧
      shortRelSubspace q T = Submodule.span ℚ (Set.range fun j i ↦ (deleteZero (δ j) i : ℚ)) := by
  let S : Set (Fin n → ℚ) := {v | ∃ δ ∈ zeroProfile q T, v = fun i ↦ (deleteZero δ i : ℚ)}
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℚ S
  have hS_sub : S ⊆ (fun δ i ↦ (deleteZero δ i : ℚ)) '' zeroProfile q T :=
    fun _ ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, h.symm⟩
  have hb_fin : b.Finite :=
    ((finite_zeroProfile (n + 1) q T).image (fun δ i ↦ (deleteZero δ i : ℚ))).subset
      (hb_sub.trans hS_sub)
  let _ : Fintype b := hb_fin.fintype
  have hcard : Fintype.card b = shortRelRank q T := by
    have hfr := finrank_span_eq_card hb_li
    rw [Subtype.range_coe] at hfr
    rw [shortRelRank_def, shortRelSubspace_def, ← hb_span, hfr]
  let e : Fin (shortRelRank q T) ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  choose δ hδ_mem hδ_eq using fun j : Fin (shortRelRank q T) ↦ hb_sub (e j).2
  have heq : (fun j i ↦ (deleteZero (δ j) i : ℚ)) = ((↑) : b → Fin n → ℚ) ∘ e :=
    funext fun j ↦ (hδ_eq j).symm
  refine ⟨δ, hδ_mem, heq ▸ hb_li.comp e e.injective, ?_⟩
  rw [shortRelSubspace_def, ← hb_span, heq, Set.range_comp, e.range_eq_univ, Set.image_univ,
    Subtype.range_coe]

private lemma max_rank_primitive_model_succ {k q : ℕ} {T : Fin (k + 2) → ℝ} (hT : StrictMono T)
    (hrank : shortRelRank q T = k) {δ : Fin k → (Fin (k + 2) → ℤ)}
    (hδ_mem : ∀ j, δ j ∈ zeroProfile q T)
    (hδ_li : LinearIndependent ℚ (fun j i ↦ (deleteZero (δ j) i : ℚ))) :
    ∃ w : Fin (k + 2) → ℤ,
      w 0 = 0 ∧ IsPrimitiveAlphabet w ∧ StrictMono w ∧ IsOrderModel q T w ∧
      (∃ c : ℝ, 0 < c ∧ ∀ i, T i = T 0 + c * (w i : ℝ)) ∧
      (∀ γ : Fin (k + 2) → ℤ, IsBalanced γ → (dotReal T γ = 0 ↔ dotInt w γ = 0)) ∧
      alphabetDiam w ≤ ∏ j : Fin k, balancedMass (δ j) ∧
      ∏ j : Fin k, balancedMass (δ j) ≤ q ^ k := by
  let B : Matrix (Fin k) (Fin (k + 1)) ℤ := Matrix.of fun i j ↦ deleteZero (δ i) j
  let c₀ : Fin (k + 1) → ℤ := cofactorVec B
  let u : Fin k → (Fin (k + 1) → ℚ) := fun i j ↦ (B i j : ℚ)
  have hu_eq : u = fun j i ↦ (deleteZero (δ j) i : ℚ) := rfl
  have hspan_eq : Submodule.span ℚ (Set.range u) = shortRelSubspace q T := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩; exact deleteZero_mem_shortRelSubspace (hδ_mem i)
    · rw [hu_eq, finrank_span_eq_card hδ_li, Fintype.card_fin, ← shortRelRank_def, hrank]
  let c₀ℝ : Fin (k + 1) → ℝ := fun j ↦ (c₀ j : ℝ)
  have hc₀_mem : c₀ℝ ∈ realKernel q T := by
    rw [mem_realKernel_iff]; intro v hv; rw [← hspan_eq] at hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      have hdotR : ((∑ j : Fin (k + 1), B i j * c₀ j : ℤ) : ℝ) = 0 := by
        exact_mod_cast row_dot_cofactorVec B i
      simpa [u, c₀ℝ] using hdotR
    | zero => simp
    | add _ _ _ _ hw₁ hw₂ => simp [add_mul, Finset.sum_add_distrib, hw₁, hw₂]
    | smul _ _ _ hw => simp [mul_assoc, ← Finset.mul_sum, hw]
  have hc₀_ne : (⟨c₀ℝ, hc₀_mem⟩ : realKernel q T) ≠ 0 := fun h0 ↦
    cofactorVec_ne_zero (B := B) hδ_li (funext fun j ↦
      Int.cast_eq_zero.mp (congrFun (congrArg Subtype.val h0) j))
  have hker_dim : Module.finrank ℝ (realKernel q T) = 1 := by
    rw [finrank_realKernel, kernelDim_def, hrank]; omega
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨c₀ℝ, hc₀_mem⟩ : realKernel q T) hc₀_ne).mp
    hker_dim ⟨translateZero T, translateZero_mem_realKernel q T⟩
  have htx : translateZero T = a • c₀ℝ := (congrArg Subtype.val ha).symm
  have hc₀_last_ne : c₀ (Fin.last k) ≠ 0 := fun hz ↦ by
    have hlast : translateZero T (Fin.last k) = a * (c₀ (Fin.last k) : ℝ) := by rw [htx]; rfl
    have := translateZero_pos hT (Fin.last k); rw [hz, Int.cast_zero, mul_zero] at hlast; linarith
  let c₁ : Fin (k + 1) → ℤ := if 0 < c₀ (Fin.last k) then c₀ else -c₀
  let a₁ : ℝ := if 0 < c₀ (Fin.last k) then a else -a
  have htx₁ : translateZero T = a₁ • fun j ↦ (c₁ j : ℝ) := by
    by_cases hpos : 0 < c₀ (Fin.last k)
    · simpa [c₁, a₁, hpos] using htx
    · ext j; simp only [c₁, a₁, hpos, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
        Int.cast_neg, neg_mul_neg]
      simpa [c₀ℝ] using congrFun htx j
  have ha₁_pos : 0 < a₁ := by
    have hc₁_last : 0 < c₁ (Fin.last k) := by
      by_cases hpos : 0 < c₀ (Fin.last k) <;> simp [c₁, hpos]; omega
    have hlast₁ : translateZero T (Fin.last k) = a₁ * (c₁ (Fin.last k) : ℝ) := by rw [htx₁]; rfl
    have hc₁R : (0 : ℝ) < (c₁ (Fin.last k) : ℝ) := Int.cast_pos.mpr hc₁_last
    nlinarith [translateZero_pos hT (Fin.last k)]
  have hc₁_pos : ∀ j : Fin (k + 1), 0 < c₁ j := fun j ↦ by
    have htr : translateZero T j = a₁ * (c₁ j : ℝ) := by rw [htx₁]; rfl
    have hlt : a₁ * 0 < a₁ * (c₁ j : ℝ) := by rw [mul_zero, ← htr]; exact translateZero_pos hT j
    exact Int.cast_pos.mp (lt_of_mul_lt_mul_left hlt ha₁_pos.le)
  have hc₁_sm : StrictMono c₁ := fun i j hij ↦ by
    have hlt := translateZero_strictMono hT hij
    have hi : translateZero T i = a₁ * (c₁ i : ℝ) := by rw [htx₁]; rfl
    have hj : translateZero T j = a₁ * (c₁ j : ℝ) := by rw [htx₁]; rfl
    rw [hi, hj] at hlt; exact Int.cast_lt.mp (lt_of_mul_lt_mul_left hlt ha₁_pos.le)
  let S₁ : Fin (k + 2) → ℤ := Fin.cons 0 c₁
  have hS₁_sm : StrictMono S₁ := Fin.strictMono_iff_lt_succ.mpr fun ⟨i, _⟩ ↦ by
    cases i with
    | zero => simpa [S₁] using hc₁_pos 0
    | succ m => exact hc₁_sm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
  let w : Fin (k + 2) → ℤ := gcdReduce S₁
  have hw0 : w 0 = 0 := by simp [w, gcdReduce_def, S₁]
  have hgcd_pos : 0 < alphabetGcd S₁ := alphabetGcd_pos_of_strictMono (by omega) hS₁_sm
  have hgcd_mul : ∀ i : Fin (k + 2), (alphabetGcd S₁ : ℤ) * w i = S₁ i := fun i ↦ by
    dsimp [w]; rw [gcdReduce_def]
    exact Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i)))
  have hw_sm : StrictMono w := fun i j hij ↦ by
    have hlt := hS₁_sm hij; rw [← hgcd_mul i, ← hgcd_mul j] at hlt
    exact lt_of_mul_lt_mul_left hlt (Int.natCast_nonneg _)
  let c : ℝ := a₁ * (alphabetGcd S₁ : ℝ)
  have hc_pos : 0 < c := mul_pos ha₁_pos (Nat.cast_pos.mpr hgcd_pos)
  have haff : ∀ i : Fin (k + 2), T i = T 0 + c * (w i : ℝ) := fun i ↦ by
    refine Fin.cases (by simp [hw0]) (fun j ↦ ?_) i
    have htr : T j.succ = T 0 + translateZero T j := by rw [translateZero_apply]; ring
    have hmulR : (alphabetGcd S₁ : ℝ) * (w j.succ : ℝ) = (c₁ j : ℝ) := by
      exact_mod_cast hgcd_mul j.succ
    have hj_eq : translateZero T j = a₁ * (c₁ j : ℝ) := by rw [htx₁]; rfl
    rw [htr, hj_eq, ← hmulR]; dsimp [c]; ring
  have hbal_eq : ∀ γ : Fin (k + 2) → ℤ, IsBalanced γ → (dotReal T γ = 0 ↔ dotInt w γ = 0) :=
    fun γ hγ ↦ by
      rw [show T = fun i ↦ T 0 + c * (w i : ℝ) from funext haff,
        dotReal_const_add_of_isBalanced (T 0) (fun i ↦ c * (w i : ℝ)) hγ,
        dotReal_const_mul c (fun i ↦ (w i : ℝ)) γ, dotReal_intCast_eq w γ,
        mul_eq_zero, or_iff_right hc_pos.ne', Int.cast_eq_zero]
  have hc₁_abs : c₁ (Fin.last k) ≤ ∏ j : Fin k, (balancedMass (δ j) : ℤ) := by
    have habs_eq : c₁ (Fin.last k) = |c₀ (Fin.last k)| := by
      by_cases hpos : 0 < c₀ (Fin.last k)
      · simp [c₁, hpos, abs_of_pos hpos]
      · simp [c₁, hpos, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hc₀_last_ne)]
    have hrest : ∀ j : Fin k, restoreZero (B j) = δ j := fun j ↦ by
      rw [show B j = deleteZero (δ j) from rfl]; exact (hδ_mem j).1.restoreZero_deleteZero
    simpa [c₀, habs_eq, hrest] using abs_cofactorVec_last_le B
  have hdiam_le_H : alphabetDiam w ≤ ∏ j : Fin k, balancedMass (δ j) := by
    have h1 : (alphabetDiam w : ℤ) ≤ (alphabetDiam S₁ : ℤ) :=
      Int.ofNat_le.mpr (alphabetDiam_gcdReduce_le hS₁_sm.monotone)
    have hS₁_diam : (alphabetDiam S₁ : ℤ) = c₁ (Fin.last k) := by
      rw [intCast_alphabetDiam_succ hS₁_sm.monotone]; simp [S₁]
    exact Int.ofNat_le.mp (by push_cast; exact (h1.trans_eq hS₁_diam).trans hc₁_abs)
  have hH_le_pow : ∏ j : Fin k, balancedMass (δ j) ≤ q ^ k := by
    calc ∏ j : Fin k, balancedMass (δ j) ≤ ∏ _ : Fin k, q :=
          Finset.prod_le_prod fun j _ ↦ (hδ_mem j).2.1
      _ = q ^ k := by simp
  exact ⟨w, hw0, isPrimitiveAlphabet_gcdReduce (by omega) hS₁_sm (Nat.succ_pos (k + 1)) rfl,
    hw_sm, isOrderModel_iff_int.mpr ⟨hT, hw_sm, fun γ hγ _ ↦ hbal_eq γ hγ⟩,
    ⟨c, hc_pos, haff⟩, hbal_eq, hdiam_le_H, hH_le_pow⟩

/-- **One-dimensional kernels (`M-cor:max-rank`, basis form)**: if `shortRelRank q T = n - 1` and
`δ` is a basis of `n - 1` deleted rows from `zeroProfile q T`, then the primitive integer
generator `w` of `realKernel q T` defines an order-preserving `q`-model of `T` preserving all
balanced relations, with `T` positively affinely equivalent to `w` and
`alphabetDiam w ≤ ∏ j, balancedMass (δ j) ≤ q ^ (n - 1)`. -/
theorem max_rank_primitive_model_of_basis {n q : ℕ} (hn : 1 ≤ n) {T : Fin (n + 1) → ℝ}
    (hT : StrictMono T) (hrank : shortRelRank q T = n - 1)
    {δ : Fin (n - 1) → (Fin (n + 1) → ℤ)} (hδ_mem : ∀ j, δ j ∈ zeroProfile q T)
    (hδ_li : LinearIndependent ℚ (fun j i ↦ (deleteZero (δ j) i : ℚ))) :
    ∃ w : Fin (n + 1) → ℤ,
      w 0 = 0 ∧ IsPrimitiveAlphabet w ∧ StrictMono w ∧ IsOrderModel q T w ∧
      (∃ c : ℝ, 0 < c ∧ ∀ i, T i = T 0 + c * (w i : ℝ)) ∧
      (∀ γ : Fin (n + 1) → ℤ, IsBalanced γ → (dotReal T γ = 0 ↔ dotInt w γ = 0)) ∧
      alphabetDiam w ≤ ∏ j : Fin (n - 1), balancedMass (δ j) ∧
      ∏ j : Fin (n - 1), balancedMass (δ j) ≤ q ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact max_rank_primitive_model_succ hT hrank hδ_mem hδ_li

/-- **One-dimensional kernels (`M-cor:max-rank`)**: if `shortRelRank q T = n - 1`, then `T` is
positively affinely equivalent to a primitive integer `q`-model `w` preserving all balanced
relations with `alphabetDiam w ≤ q ^ (n - 1)`. -/
theorem max_rank_primitive_model {n q : ℕ} (hn : 1 ≤ n) {T : Fin (n + 1) → ℝ} (hT : StrictMono T)
    (hrank : shortRelRank q T = n - 1) :
    ∃ w : Fin (n + 1) → ℤ,
      w 0 = 0 ∧ IsPrimitiveAlphabet w ∧ StrictMono w ∧ IsOrderModel q T w ∧
      (∃ c : ℝ, 0 < c ∧ ∀ i, T i = T 0 + c * (w i : ℝ)) ∧
      (∀ γ : Fin (n + 1) → ℤ, IsBalanced γ → (dotReal T γ = 0 ↔ dotInt w γ = 0)) ∧
      alphabetDiam w ≤ q ^ (n - 1) := by
  obtain ⟨δ₀, hδ_mem, hδ_li, _⟩ := exists_zeroProfile_basis q T
  let e : Fin (n - 1) ≃ Fin (shortRelRank q T) := Equiv.cast (congrArg Fin hrank.symm)
  obtain ⟨w, hw0, hw_prim, hw_sm, hmodel, haff, hbal, hdiam, hpow⟩ :=
    max_rank_primitive_model_of_basis hn hT hrank (δ := δ₀ ∘ e) (fun j ↦ hδ_mem (e j))
      (hδ_li.comp e e.injective)
  exact ⟨w, hw0, hw_prim, hw_sm, hmodel, haff, hbal, hdiam.trans hpow⟩

end OneDimensionalKernels

section MaxRankSharpness

/-- **Four-letter rank-2 sharpness witness (`M-sec:prelim`)**: for `q ≥ 2`, the alphabet
`![0, q, q + 1, q^2]` has `shortRelRank = 2` and `minModelDiam = q^2`. -/
theorem four_rank_two_sharp (q : ℕ) (hq : 2 ≤ q) :
    StrictMono ![0, (q : ℝ), (q : ℝ) + 1, (q : ℝ) ^ 2] ∧
      shortRelRank q ![0, (q : ℝ), (q : ℝ) + 1, (q : ℝ) ^ 2] = 2 ∧
      minModelDiam q ![0, (q : ℝ), (q : ℝ) + 1, (q : ℝ) ^ 2] = q ^ 2 := by
  let T : Fin 4 → ℝ := ![0, (q : ℝ), (q : ℝ) + 1, (q : ℝ) ^ 2]
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_sq_gt : (q : ℝ) + 1 < (q : ℝ) ^ 2 := by nlinarith
  have hT : StrictMono T := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [T] <;> linarith
  let δ₁ : Fin 4 → ℤ := ![-((q : ℤ) - 1), (q : ℤ), 0, -1]
  let δ₂ : Fin 4 → ℤ := ![-((q : ℤ) - 2), -1, (q : ℤ), -1]
  have hδ₁_mem : δ₁ ∈ zeroProfile q T := by
    refine ⟨by rw [isBalanced_iff, Fin.sum_univ_four]; dsimp [δ₁]; ring, ?_, ?_⟩
    · rw [balancedMass_def, Fin.sum_univ_four]
      have h0 : (-((q : ℤ) - 1)).toNat = 0 := Int.toNat_of_nonpos (by omega)
      dsimp [δ₁]; rw [h0]; simp
    · rw [dotReal_def, Fin.sum_univ_four]; simp [T, δ₁]; ring
  have hδ₂_mem : δ₂ ∈ zeroProfile q T := by
    refine ⟨by rw [isBalanced_iff, Fin.sum_univ_four]; dsimp [δ₂]; ring, ?_, ?_⟩
    · rw [balancedMass_def, Fin.sum_univ_four]
      have h0 : (-((q : ℤ) - 2)).toNat = 0 := Int.toNat_of_nonpos (by omega)
      dsimp [δ₂]; rw [h0]; simp
    · rw [dotReal_def, Fin.sum_univ_four]; simp [T, δ₂]; ring
  let u : Fin 2 → (Fin 3 → ℚ) := ![fun i ↦ (deleteZero δ₁ i : ℚ), fun i ↦ (deleteZero δ₂ i : ℚ)]
  have hu_li : LinearIndependent ℚ u := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hq_ne : (q : ℚ) ≠ 0 := by positivity
    have hc1 : c 1 = 0 := by
      have hi := congrFun hc 1
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        u, deleteZero_apply, δ₁, δ₂] at hi
      change c 0 * ((0 : ℤ) : ℚ) + c 1 * ((q : ℤ) : ℚ) = 0 at hi
      rw [Int.cast_zero, mul_zero, zero_add] at hi
      exact (mul_eq_zero.mp hi).resolve_right hq_ne
    have hc0 : c 0 = 0 := by
      have hi := congrFun hc 0
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        hc1, zero_mul, add_zero, u, deleteZero_apply, δ₁] at hi
      change c 0 * ((q : ℤ) : ℚ) = 0 at hi
      exact (mul_eq_zero.mp hi).resolve_right hq_ne
    intro i; fin_cases i <;> assumption
  have hrank_ge : 2 ≤ shortRelRank q T := by
    rw [shortRelRank_def]
    calc 2 = Module.finrank ℚ (Submodule.span ℚ (Set.range u)) := by
          rw [finrank_span_eq_card hu_li, Fintype.card_fin]
      _ ≤ Module.finrank ℚ (shortRelSubspace q T) := Submodule.finrank_mono (by
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
          · exact deleteZero_mem_shortRelSubspace hδ₁_mem
          · exact deleteZero_mem_shortRelSubspace hδ₂_mem)
  have hrank_lt : shortRelRank q T < 3 := shortRelRank_lt (n := 3) (by omega) q hT
  let S₀ : Fin 4 → ℤ := ![0, (q : ℤ), (q : ℤ) + 1, (q : ℤ) ^ 2]
  have hS₀_model : IsOrderModel q T S₀ := by
    rw [isOrderModel_def, show (fun i ↦ (S₀ i : ℝ)) = T from by
      ext i; fin_cases i <;> simp [T, S₀]]
    exact IsOrderEquiv.refl hT
  have hdiam_le : minModelDiam q T ≤ q ^ 2 := by
    calc minModelDiam q T ≤ alphabetDiam S₀ := minModelDiam_le hS₀_model
      _ = q ^ 2 := by
        rw [alphabetDiam_succ, show S₀ (Fin.last 3) - S₀ 0 = ((q ^ 2 : ℕ) : ℤ) by
          simp [S₀, Fin.last]]
        exact Int.toNat_natCast _
  have hdiam_ge : q ^ 2 ≤ minModelDiam q T := by
    refine le_minModelDiam ⟨S₀, hS₀_model⟩ fun S hS ↦ ?_
    let s : Fin 4 → ℤ := fun i ↦ S i - S 0
    have hs0 : s 0 = 0 := sub_self (S 0)
    have hdot1 : dotInt s δ₁ = 0 := by
      rw [show s = fun i ↦ S i + (-S 0) from rfl,
        dotInt_add_const_of_isBalanced S (-S 0) hδ₁_mem.1]
      exact ((isOrderModel_iff_int.mp hS).2.2 δ₁ hδ₁_mem.1 hδ₁_mem.2.1).mp hδ₁_mem.2.2
    have hdot2 : dotInt s δ₂ = 0 := by
      rw [show s = fun i ↦ S i + (-S 0) from rfl,
        dotInt_add_const_of_isBalanced S (-S 0) hδ₂_mem.1]
      exact ((isOrderModel_iff_int.mp hS).2.2 δ₂ hδ₂_mem.1 hδ₂_mem.2.1).mp hδ₂_mem.2.2
    have heq1 : (q : ℤ) * s 1 = s 3 := by
      rw [dotInt_def, Fin.sum_univ_four, hs0, mul_zero, zero_add] at hdot1
      have h11 : δ₁ 1 = q := rfl; have h12 : δ₁ 2 = 0 := rfl; have h13 : δ₁ 3 = -1 := rfl
      rw [h11, h12, h13] at hdot1; linarith
    have heq2 : (q : ℤ) * s 2 = s 1 + s 3 := by
      rw [dotInt_def, Fin.sum_univ_four, hs0, mul_zero, zero_add] at hdot2
      have h21 : δ₂ 1 = -1 := rfl; have h22 : δ₂ 2 = q := rfl; have h23 : δ₂ 3 = -1 := rfl
      rw [h21, h22, h23] at hdot2; linarith
    have hs1_pos : 0 < s 1 := sub_pos.mpr (hS.strictMono_int (by decide : (0 : Fin 4) < 1))
    have hqZ : (0 : ℤ) < (q : ℤ) := by omega
    have hdiff : (q : ℤ) * (s 2 - s 1) = s 1 := by linarith
    have hdiff_pos : 0 < s 2 - s 1 := by nlinarith
    have hs1_ge : (q : ℤ) ≤ s 1 := by nlinarith
    have hs3_ge : (q : ℤ) ^ 2 ≤ s 3 := by nlinarith
    have hdiam_eq : (alphabetDiam S : ℤ) = s 3 :=
      intCast_alphabetDiam_succ hS.strictMono_int.monotone
    exact Int.ofNat_le.mp (by push_cast; rw [hdiam_eq]; exact hs3_ge)
  exact ⟨hT, by change shortRelRank q T = 2; omega, le_antisymm hdiam_le hdiam_ge⟩

private lemma sum_three_single_mul {n : ℕ} {R : Type*} [CommRing R] (q : ℤ)
    (j : Fin n) (f : Fin (n + 2) → R) (hf0 : f 0 = 0) :
    ∑ i : Fin (n + 2),
      (((Pi.single (0 : Fin (n + 2)) (-(q - 1 : ℤ)) : Fin (n + 2) → ℤ) +
        (Pi.single j.succ.castSucc (q : ℤ) : Fin (n + 2) → ℤ) +
        (Pi.single j.succ.succ (-1 : ℤ) : Fin (n + 2) → ℤ)) i : R) * f i =
      (q : R) * f j.succ.castSucc - f j.succ.succ := by
  have hsingle : ∀ (p : Fin (n + 2)) (a : ℤ),
      ∑ i : Fin (n + 2), (((Pi.single p a : Fin (n + 2) → ℤ) i : ℤ) : R) * f i = (a : R) * f p :=
    fun p a ↦ by
      have hc : ∀ i : Fin (n + 2), (((Pi.single p a : Fin (n + 2) → ℤ) i : ℤ) : R) * f i =
          if i = p then (a : R) * f p else 0 := fun i ↦ by
        rw [Pi.single_apply]; split_ifs with h <;> simp [h]
      rw [Finset.sum_congr rfl fun i _ ↦ hc i, Finset.sum_ite_eq']
      simp
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, hsingle, hf0, mul_zero,
    zero_add]
  push_cast; ring

/-- **General rank-`m - 2` sharpness witness (`M-sec:prelim`)**: for any `n : ℕ` and `q ≥ 2`, the
alphabet `{0, 1, q, ..., q^n}` of length `m = n + 2` has `shortRelRank = n = m - 2` and
`minModelDiam = q^n = q^(m - 2)`. -/
theorem max_rank_power_sharp (n : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    StrictMono (fun i : Fin (n + 2) ↦ if i = 0 then (0 : ℝ) else (q : ℝ) ^ (i.val - 1)) ∧
      shortRelRank q (fun i : Fin (n + 2) ↦ if i = 0 then (0 : ℝ) else (q : ℝ) ^ (i.val - 1)) = n ∧
      minModelDiam q (fun i : Fin (n + 2) ↦ if i = 0 then (0 : ℝ) else (q : ℝ) ^ (i.val - 1)) =
        q ^ n := by
  let T : Fin (n + 2) → ℝ := fun i ↦ if i = 0 then (0 : ℝ) else (q : ℝ) ^ (i.val - 1)
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hT : StrictMono T := fun i j hij ↦ by
    dsimp [T]
    by_cases hi0 : i = 0
    · subst hi0; simp only [↓reduceIte, hij.ne']; exact pow_pos (by linarith) _
    · have hj0 : j ≠ 0 := fun h ↦ by subst h; exact not_lt_of_ge (Fin.zero_le i) hij
      simp only [hi0, ↓reduceIte, hj0]
      have : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
      exact pow_lt_pow_right₀ hqR (by have := Fin.lt_def.mp hij; omega)
  let δ : Fin n → (Fin (n + 2) → ℤ) := fun j ↦
    (Pi.single (0 : Fin (n + 2)) (-((q : ℤ) - 1)) : Fin (n + 2) → ℤ) +
      (Pi.single j.succ.castSucc (q : ℤ) : Fin (n + 2) → ℤ) +
      (Pi.single j.succ.succ (-1 : ℤ) : Fin (n + 2) → ℤ)
  have hδ_mem : ∀ j : Fin n, δ j ∈ zeroProfile q T := fun j ↦ by
    have h0a : (0 : Fin (n + 2)) ≠ j.succ.castSucc := by simp [Fin.ext_iff]
    have h0b : (0 : Fin (n + 2)) ≠ j.succ.succ := by simp [Fin.ext_iff]
    have hab : j.succ.castSucc ≠ j.succ.succ := Fin.castSucc_lt_succ.ne
    refine ⟨by rw [isBalanced_iff]; simp [δ, Finset.sum_add_distrib], ?_, ?_⟩
    · rw [balancedMass_def]
      have hc : ∀ i : Fin (n + 2), (δ j i).toNat = if i = j.succ.castSucc then q else 0 :=
        fun i ↦ by
          dsimp [δ]; rw [Pi.single_apply, Pi.single_apply, Pi.single_apply]
          split_ifs with h1 h2 h3 <;> simp_all; omega
      simp [hc]
    · rw [dotReal_def]
      have hsum := sum_three_single_mul (R := ℝ) (q : ℤ) j T (by simp [T])
      simp only [Pi.add_apply] at hsum
      rw [show (∑ i, (δ j i : ℝ) * T i) = (q : ℝ) * T j.succ.castSucc - T j.succ.succ from hsum]
      have hT1 : T j.succ.castSucc = (q : ℝ) ^ j.val := by
        simp [T]
      have hT2 : T j.succ.succ = (q : ℝ) ^ (j.val + 1) := by
        simp [T, h0b.symm]
      rw [hT1, hT2, pow_succ']; ring
  let u : Fin n → (Fin (n + 1) → ℚ) := fun j i ↦ (deleteZero (δ j) i : ℚ)
  have hu_apply : ∀ (j : Fin n) (i : Fin (n + 1)),
      u j i = if i = j.castSucc then (q : ℚ) else if i = j.succ then -1 else 0 := fun j i ↦ by
    change (deleteZero (δ j) i : ℚ) = _; rw [deleteZero_apply]; dsimp [δ]
    rw [Pi.single_apply, Pi.single_apply, Pi.single_apply]
    have hs1 : i.succ = j.castSucc.succ ↔ i = j.castSucc := Fin.succ_inj
    have hs2 : i.succ = j.succ.succ ↔ i = j.succ := Fin.succ_inj
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero i)]
    simp only [hs1, hs2]
    split_ifs with h1 h2
    · subst h1; exact absurd h2 Fin.castSucc_lt_succ.ne
    · simp
    · simp
    · simp
  have hu_li : LinearIndependent ℚ u := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hstrong : ∀ m : ℕ, ∀ (hm : m < n), c ⟨m, hm⟩ = 0 := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm; let k : Fin n := ⟨m, hm⟩
        have hcoord := congrFun hc k.castSucc
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
        have hsum_k : ∑ j : Fin n, c j * u j k.castSucc = c k * (q : ℚ) := by
          calc ∑ j : Fin n, c j * u j k.castSucc = c k * u k k.castSucc := by
                refine Finset.sum_eq_single k (fun j _ hjk ↦ ?_)
                  (fun h ↦ absurd (Finset.mem_univ _) h)
                rw [hu_apply]; split_ifs with h1 h2
                · exact absurd (Fin.castSucc_injective n h1).symm hjk
                · have hj_lt : j.val < m := by
                    have := congrArg Fin.val h2; simp [k] at this; omega
                  simp [ih j.val hj_lt j.isLt]
                · simp
            _ = c k * (q : ℚ) := by simp [hu_apply]
        rw [hsum_k] at hcoord
        exact (mul_eq_zero.mp hcoord).resolve_right (by positivity)
    intro j; exact hstrong j.val j.isLt
  have hrank_ge : n ≤ shortRelRank q T := by
    rw [shortRelRank_def]
    calc n = Module.finrank ℚ (Submodule.span ℚ (Set.range u)) := by
          rw [finrank_span_eq_card hu_li, Fintype.card_fin]
      _ ≤ Module.finrank ℚ (shortRelSubspace q T) := Submodule.finrank_mono (by
          rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
          exact deleteZero_mem_shortRelSubspace (hδ_mem j))
  have hrank_lt : shortRelRank q T < n + 1 := shortRelRank_lt (Nat.succ_pos n) q hT
  let S₀ : Fin (n + 2) → ℤ := fun i ↦ if i = 0 then 0 else (q : ℤ) ^ (i.val - 1)
  have hS₀_model : IsOrderModel q T S₀ := by
    rw [isOrderModel_def, show (fun i ↦ (S₀ i : ℝ)) = T from by
      ext i; by_cases hi : i = 0 <;> simp [T, S₀, hi]]
    exact IsOrderEquiv.refl hT
  have hdiam_le : minModelDiam q T ≤ q ^ n := by
    calc minModelDiam q T ≤ alphabetDiam S₀ := minModelDiam_le hS₀_model
      _ = q ^ n := by
        rw [alphabetDiam_succ, show S₀ (Fin.last (n + 1)) - S₀ 0 = ((q ^ n : ℕ) : ℤ) by
          simp [S₀, Fin.last]]
        exact Int.toNat_natCast _
  have hdiam_ge : q ^ n ≤ minModelDiam q T := by
    refine le_minModelDiam ⟨S₀, hS₀_model⟩ fun S hS ↦ ?_
    let s : Fin (n + 2) → ℤ := fun i ↦ S i - S 0
    have hstep : ∀ j : Fin n, s j.succ.succ = (q : ℤ) * s j.succ.castSucc := fun j ↦ by
      have hdot : dotInt s (δ j) = 0 := by
        rw [show s = fun i ↦ S i + (-S 0) from rfl,
          dotInt_add_const_of_isBalanced S (-S 0) (hδ_mem j).1]
        exact ((isOrderModel_iff_int.mp hS).2.2 (δ j) (hδ_mem j).1 (hδ_mem j).2.1).mp
          (hδ_mem j).2.2
      have hsum := sum_three_single_mul (R := ℤ) (q : ℤ) j s (sub_self (S 0))
      simp only [Int.cast_id, Pi.add_apply] at hsum
      rw [dotInt_def,
        show (∑ i, δ j i * s i) = (q : ℤ) * s j.succ.castSucc - s j.succ.succ from hsum] at hdot
      linarith
    have hpow_eq : ∀ k : ℕ, ∀ hk : k < n + 1, s ⟨k + 1, by omega⟩ = (q : ℤ) ^ k * s 1 := fun k ↦ by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hst := hstep ⟨k, by omega⟩
        change s ⟨k + 2, by omega⟩ = (q : ℤ) * s ⟨k + 1, by omega⟩ at hst
        rw [hst, ih (by omega), pow_succ']; ring
    have hlast : s (Fin.last (n + 1)) = (q : ℤ) ^ n * s 1 := hpow_eq n (Nat.lt_succ_self n)
    have hs1_pos : 0 < s 1 := sub_pos.mpr (hS.strictMono_int (Fin.succ_pos 0))
    have hdiam_eq : (alphabetDiam S : ℤ) = s (Fin.last (n + 1)) :=
      intCast_alphabetDiam_succ hS.strictMono_int.monotone
    exact Int.ofNat_le.mp (by
      rw [hdiam_eq, hlast]; push_cast
      exact le_mul_of_one_le_right (pow_nonneg (by omega) n) hs1_pos)
  exact ⟨hT, by change shortRelRank q T = n; omega, le_antisymm hdiam_le hdiam_ge⟩

end MaxRankSharpness

end Papers.arxiv_2609_08915
