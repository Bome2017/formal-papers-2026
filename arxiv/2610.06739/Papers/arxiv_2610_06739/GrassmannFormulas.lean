module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Gharahi, Diego Ponterio, "Symmetric
   Grassmann Formulas: Monotone Dimension-Defect Hierarchies", arXiv:2610.06739,
   https://arxiv.org/abs/2610.06739v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2610_06739.Defs
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Grassmann-Type Formulas for Finite Subspace Families

This module formalizes Section 2 and Appendix A of Gharahi and Ponterio (`arXiv:2610.06739v1`),
proving the ordered, symmetric, weighted, and dual intersection Grassmann-type dimension
formulas, the $n = 2, 3$ specializations and planar benchmarks, the comparison with the
Tian–Makrides–Szemberg proper-sum identities, and the inductive proof via maximal proper sums.
All results hold under standard Lean axioms.

## Source correspondence

- Source: Masoud Gharahi, Diego Ponterio, *Symmetric Grassmann Formulas: Monotone
  Dimension-Defect Hierarchies*, `arXiv:2610.06739v1`
  (`Sym-Grassmann.tex`), Section 2 and
  Appendix A.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_06739

universe u v

open scoped BigOperators ENNReal NNReal

private theorem predSet_mul {n : ℕ} (τ π : Equiv.Perm (Fin n)) (i : Fin n) :
    predSet (τ * π) (τ i) = (predSet π i).image τ := by
  ext j; rw [mem_predSet_iff, Finset.mem_image]
  change π.symm (τ.symm j) < π.symm (τ.symm (τ i)) ↔ ∃ a ∈ predSet π i, τ a = j
  rw [τ.symm_apply_apply]; exact ⟨fun h ↦ ⟨τ.symm j, mem_predSet_iff.mpr h, τ.apply_symm_apply j⟩,
    by rintro ⟨a, ha, rfl⟩; simpa [mem_predSet_iff] using ha⟩

private theorem card_filter_predSet_congr {n : ℕ} (i : Fin n) {S₁ S₂ : Finset (Fin n)}
    (hS₁ : S₁ ⊆ Finset.univ.erase i) (hS₂ : S₂ ⊆ Finset.univ.erase i) (hc : S₁.card = S₂.card) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ predSet π i = S₁).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ predSet π i = S₂).card := by
  classical
  let e : {x : {u : Fin n // u ≠ i} // x.1 ∈ S₁} ≃ {x : {u : Fin n // u ≠ i} // x.1 ∈ S₂} :=
    ⟨fun u ↦ let v := Finset.equivOfCardEq hc ⟨u.1.1, u.2⟩
      ⟨⟨v.1, (Finset.mem_erase.mp (hS₂ v.2)).1⟩, v.2⟩, fun v ↦
      let u := (Finset.equivOfCardEq hc).symm ⟨v.1.1, v.2⟩
      ⟨⟨u.1, (Finset.mem_erase.mp (hS₁ u.2)).1⟩, u.2⟩, fun _ ↦ by simp, fun _ ↦ by simp⟩
  let τ := Equiv.Perm.ofSubtype e.extendSubtype
  have hτi : τ i = i := Equiv.Perm.ofSubtype_apply_of_not_mem _ (not_not.mpr rfl)
  have hτS : S₁.image τ = S₂ := Finset.eq_of_subset_of_card_le (fun z hz ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hxi : x ≠ i := (Finset.mem_erase.mp (hS₁ hx)).1
    simpa [τ, Equiv.Perm.ofSubtype_apply_of_mem, hxi, Equiv.extendSubtype_apply_of_mem, hx] using
      (e ⟨⟨x, hxi⟩, hx⟩).2) (by rw [Finset.card_image_of_injective _ τ.injective, hc])
  refine Finset.card_bij (fun π _ ↦ τ * π) (fun _ hπ ↦ ?_) (fun _ _ _ _ h ↦ mul_left_cancel h)
    fun σ hσ ↦ ⟨τ⁻¹ * σ, ?_, mul_inv_cancel_left τ σ⟩ <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
  · rw [← hτi, predSet_mul, hπ, hτS]
  · rw [← show τ⁻¹ i = i from τ.symm_apply_eq.mpr hτi.symm, predSet_mul, hσ, ← hτS,
      Finset.image_image]; ext; simp [Equiv.Perm.inv_def]

/-- Number of permutations `π` of `Fin n` in which exactly `S ⊆ univ \ {i}` precedes `i`. -/
theorem card_filter_predSet_eq {n : ℕ} (i : Fin n) {S : Finset (Fin n)}
    (hS : S ⊆ Finset.univ.erase i) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ predSet π i = S).card =
      S.card.factorial * (n - S.card - 1).factorial := by
  classical
  rcases n with _ | m; · exact Fin.elim0 i
  have hs_le : S.card ≤ m := by simpa [Finset.card_erase_of_mem] using Finset.card_le_card hS
  let k₀ : Fin (m + 1) := ⟨S.card, by omega⟩
  let P (S' : Finset (Fin (m + 1))) := Finset.univ.filter fun π ↦ predSet π i = S'
  let F (j : Fin (m + 1)) := Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦ π k₀ = j
  have hconst (j : Fin (m + 1)) : (F j).card = (F i).card := Finset.card_bij
    (fun π _ ↦ Equiv.swap j i * π) (fun _ hπ ↦ by simp_all [F, Equiv.Perm.mul_apply])
    (fun _ _ _ _ h ↦ mul_left_cancel h)
    fun σ hσ ↦ ⟨Equiv.swap j i * σ, by simp_all [F, Equiv.Perm.mul_apply], by simp⟩
  have htot := (Finset.card_biUnion (s := Finset.univ) (t := F) fun _ _ _ _ h ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h (h1.symm.trans h2)).symm
  rw [show Finset.univ.biUnion F = Finset.univ by ext; simp [F], Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ] at htot
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
  have hsum := Finset.card_biUnion (s := (Finset.univ.erase i).powersetCard S.card) (t := P)
    fun _ _ _ _ h ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h (h1.symm.trans h2)
  rw [show ((Finset.univ.erase i).powersetCard S.card).biUnion P = F i by
      ext π; simp only [P, F, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, ⟨_, hc⟩, hp⟩ ↦ (Fin.ext (by rw [← card_predSet, hp, hc]) :
          π.symm i = k₀) ▸ π.apply_symm_apply i, fun hπ ↦ ⟨predSet π i,
        ⟨predSet_subset_erase π i, by rw [card_predSet, ← hπ, π.symm_apply_apply]⟩, rfl⟩⟩,
    Nat.mul_left_cancel (Nat.succ_pos m) htot, ← Nat.choose_mul_factorial_mul_factorial hs_le,
    mul_assoc, Finset.sum_congr rfl fun S' hS' ↦ card_filter_predSet_congr i
      (Finset.mem_powersetCard.mp hS').1 hS (Finset.mem_powersetCard.mp hS').2,
    Finset.sum_const, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, smul_eq_mul] at hsum
  rw [show m + 1 - S.card - 1 = m - S.card by omega]
  exact Nat.mul_left_cancel (Nat.choose_pos hs_le) hsum.symm

/-- Under uniform permutations, `predProb` at `S ⊆ univ \ {i}` equals
`grassmannCoeff n (S.card + 1)`. -/
theorem predProb_uniformFintype_eq_grassmannCoeff {n : ℕ} (i : Fin n) {S : Finset (Fin n)}
    (hS : S ⊆ Finset.univ.erase i) :
    predProb (PMF.uniformFintype (Equiv.Perm (Fin n))) i S = grassmannCoeff n (S.card + 1) := by
  rcases n with _ | m; · exact Fin.elim0 i
  have hs_le : S.card ≤ m := by simpa [Finset.card_erase_of_mem] using Finset.card_le_card hS
  rw [predProb_eq]; simp_rw [PMF.uniformFintype_apply, Fintype.card_perm, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.sum_const, nsmul_eq_mul,
    card_filter_predSet_eq i hS, grassmannCoeff_eq_inv_mul_choose_pred (Nat.le_add_left 1 S.card),
    Nat.add_sub_cancel, show m + 1 - S.card - 1 = m - S.card by omega]
  have hcr : ((m + 1 : ℕ) : ℝ) * (m.choose S.card : ℝ) *
      ((S.card.factorial * (m - S.card).factorial : ℕ) : ℝ) = ((m + 1).factorial : ℝ) := by
    exact_mod_cast (by rw [mul_assoc, ← mul_assoc (m.choose S.card),
      Nat.choose_mul_factorial_mul_factorial hs_le, ← Nat.factorial_succ] :
      (m + 1) * m.choose S.card * (S.card.factorial * (m - S.card).factorial) = (m + 1).factorial)
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1)), Nat.cast_ne_zero.mpr
    (Nat.succ_ne_zero m), Nat.cast_ne_zero.mpr (Nat.choose_pos hs_le).ne']; linarith

/-- Pairwise Grassmann coefficient simplification $2 c_{n,2} = \binom{n}{2}^{-1}$. -/
theorem two_mul_grassmannCoeff_two (n : ℕ) : 2 * grassmannCoeff n 2 = ((n.choose 2 : ℝ))⁻¹ := by
  rw [grassmannCoeff_eq, Nat.cast_ofNat, mul_inv, ← mul_assoc]; norm_num

private theorem filter_not_nonempty_powerset {α : Type*} (U : Finset α) :
    (U.powerset.filter fun S ↦ ¬S.Nonempty) = {∅} := by
  ext S; simp +contextual [Finset.not_nonempty_iff_eq_empty]

/-- For `1 ≤ n`, the sum of all symmetric Grassmann correction weights equals `n - 1`. -/
theorem sum_grassmannCoeff_powerset_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (∑ i : Fin n, ∑ S ∈ (Finset.univ.erase i).powerset.filter Finset.Nonempty,
      grassmannCoeff n (S.card + 1)) = (n : ℝ) - 1 := by
  classical
  have hinner (i : Fin n) : (∑ S ∈ (Finset.univ.erase i).powerset.filter Finset.Nonempty,
      grassmannCoeff n (S.card + 1)) = 1 - (n : ℝ)⁻¹ := by
    have htot := sum_predProb_powerset_erase (PMF.uniformFintype (Equiv.Perm (Fin n))) i
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i).powerset Finset.Nonempty,
      filter_not_nonempty_powerset, Finset.sum_singleton,
      predProb_uniformFintype_eq_grassmannCoeff i (Finset.empty_subset _), Finset.card_empty,
      grassmannCoeff_eq, Nat.cast_one, one_mul, Nat.choose_one_right,
      Finset.sum_congr rfl fun S hS ↦ predProb_uniformFintype_eq_grassmannCoeff i
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)] at htot; linarith
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]

/-- Diagonal symmetric Grassmann coefficient $c_{n,n} = n^{-1}$. -/
theorem grassmannCoeff_self (n : ℕ) : grassmannCoeff n n = (n : ℝ)⁻¹ := by
  rw [grassmannCoeff_eq, Nat.choose_self, Nat.cast_one, mul_one]

/-- Inductive step identity $\frac{n - k}{n} c_{n-1, k} = c_{n, k}$ for $2 \le k < n$. -/
theorem grassmannCoeff_inductive_step {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    (((n - k : ℕ) : ℝ) / (n : ℝ)) * grassmannCoeff (n - 1) k = grassmannCoeff n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega); have hkm : k ≤ m := by omega
  have hreal : (((m + 1 - k : ℕ) : ℝ) * ((m + 1).choose k : ℝ)) =
      ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by exact_mod_cast
    (by rw [← Nat.choose_symm (Nat.le_succ_of_le hkm), show m + 1 - k = m - k + 1 by omega,
      mul_comm, ← Nat.add_one_mul_choose_eq, Nat.choose_symm hkm] :
      (m + 1 - k) * (m + 1).choose k = (m + 1) * m.choose k)
  rw [grassmannCoeff_eq, grassmannCoeff_eq, Nat.add_sub_cancel]
  field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m), Nat.cast_ne_zero.mpr (by omega : k ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne', Nat.cast_ne_zero.mpr
    (Nat.choose_pos (Nat.le_succ_of_le hkm)).ne']; linarith

private theorem sum_map_powerset_nonempty {α β : Type*} (e : α ↪ β) (T : Finset α)
    (f : Finset β → ℝ) : ∑ S ∈ (T.map e).powerset.filter Finset.Nonempty, f S =
      ∑ S₀ ∈ T.powerset.filter Finset.Nonempty, f (S₀.map e) := by
  classical
  simp only [Finset.map_eq_image, Finset.powerset_image, Finset.filter_image]
  rw [Finset.sum_image fun _ _ _ _ h ↦ Finset.image_injective e.injective h]
  exact Finset.sum_congr (by ext; simp [Finset.image_nonempty]) fun _ _ ↦ rfl

section Subspaces
variable {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

private theorem subspaceSum_image {m n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (f : Fin m → Fin n)
    (S : Finset (Fin m)) : subspaceSum (fun a ↦ Vfam (f a)) S = subspaceSum Vfam (S.image f) := by
  rw [subspaceSum_eq_biSup, subspaceSum_eq_biSup]; exact le_antisymm
    (iSup₂_le fun a ha ↦ le_iSup₂_of_le (f a) (Finset.mem_image_of_mem f ha) le_rfl)
    (iSup₂_le fun _ hx ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; exact le_iSup₂_of_le a ha le_rfl)

/-- Vanishing of the `S = ∅` intersection subspace in the weighted Grassmann expansion. -/
theorem inf_subspaceSum_empty {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (i : Fin n) :
    Vfam i ⊓ subspaceSum Vfam ∅ = ⊥ := by simp

/-- Evaluating the weighted Grassmann formula at uniform permutations gives the symmetric form. -/
theorem weighted_grassmann_uniform_eq_symmetric {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    (∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i) : ℝ)) -
        ∑ i : Fin n, ∑ S ∈ (Finset.univ.erase i).powerset,
          predProb (PMF.uniformFintype (Equiv.Perm (Fin n))) i S *
            (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ) =
      ∑ i : Fin n, ((Module.finrank 𝔽 ↥(Vfam i) : ℝ) -
        ∑ S ∈ (Finset.univ.erase i).powerset.filter Finset.Nonempty,
          grassmannCoeff n (S.card + 1) *
            (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ)) := by
  classical
  rw [Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i).powerset Finset.Nonempty,
    filter_not_nonempty_powerset, Finset.sum_singleton, inf_subspaceSum_empty, finrank_bot,
    Nat.cast_zero, mul_zero, add_zero]
  exact Finset.sum_congr rfl fun S hS ↦ by rw [predProb_uniformFintype_eq_grassmannCoeff i
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)]

/-- Dual annihilator of an indexed subspace sum equals the intersection of dual annihilators. -/
theorem dualAnnihilator_subspaceSum {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (S : Finset (Fin n)) :
    (subspaceSum Vfam S).dualAnnihilator = ⨅ i ∈ S, (Vfam i).dualAnnihilator := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Submodule.dualAnnihilator_bot]
  | insert _ _ _ ih =>
    rw [subspaceSum_insert, Submodule.dualAnnihilator_sup_eq, ih, Finset.iInf_insert]

/-- Dual annihilator of an indexed subspace intersection equals the sum of dual annihilators. -/
theorem dualAnnihilator_subspaceInter {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (S : Finset (Fin n)) :
    (subspaceInter Vfam S).dualAnnihilator = ⨆ i ∈ S, (Vfam i).dualAnnihilator := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Submodule.dualAnnihilator_top]
  | insert _ _ _ ih =>
    rw [subspaceInter_insert, Subspace.dualAnnihilator_inf_eq, ih, Finset.iSup_insert]

variable [FiniteDimensional 𝔽 V]

/-- Ordered Grassmann telescoping expansion along a permutation `π` of `Fin n`. -/
theorem finrank_iSup_eq_sum_ordered {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (π : Equiv.Perm (Fin n)) : Module.finrank 𝔽 ↥(⨆ i, Vfam i) =
      ∑ k : Fin n, (Module.finrank 𝔽 ↥(Vfam (π k)) -
        Module.finrank 𝔽 ↥(Vfam (π k) ⊓ ⨆ l ∈ Finset.Iio k, Vfam (π l))) := by
  let U (m : ℕ) : Submodule 𝔽 V := ⨆ (l : Fin n) (_ : (l : ℕ) < m), Vfam (π l)
  have hstep (m : ℕ) (hm : m ≤ n) : Module.finrank 𝔽 ↥(U m) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < m), (Module.finrank 𝔽 ↥(Vfam (π k)) -
        Module.finrank 𝔽 ↥(Vfam (π k) ⊓ ⨆ l ∈ Finset.Iio k, Vfam (π l))) := by
    induction m with
    | zero => simp [U]
    | succ m ih =>
      let k₀ : Fin n := ⟨m, hm⟩
      have hU_succ : U (m + 1) = Vfam (π k₀) ⊔ U m := le_antisymm (iSup₂_le fun l hl ↦
        (Nat.lt_succ_iff_lt_or_eq.mp hl).elim (fun h ↦ le_sup_of_le_right
          (le_iSup₂_of_le l h le_rfl)) (fun heq ↦ (Fin.ext heq : l = k₀) ▸ le_sup_left))
        (sup_le (le_iSup₂_of_le k₀ (Nat.lt_succ_self m) le_rfl)
          (iSup₂_mono' fun l hl ↦ ⟨l, Nat.lt_succ_of_lt hl, le_rfl⟩))
      have hg := Submodule.finrank_sup_add_finrank_inf_eq (Vfam (π k₀)) (U m)
      have hl := Submodule.finrank_mono (inf_le_left : Vfam (π k₀) ⊓ U m ≤ Vfam (π k₀))
      rw [show Finset.univ.filter (fun k : Fin n ↦ k.1 < m + 1) = insert k₀ (Finset.univ.filter
          (fun k : Fin n ↦ k.1 < m)) by ext k; simp [k₀, Fin.ext_iff]; omega,
        Finset.sum_insert (by simp [k₀]), ← ih (Nat.le_of_succ_le hm), hU_succ,
        ← (show U m = ⨆ l ∈ Finset.Iio k₀, Vfam (π l) by ext; simp [U, k₀, Fin.lt_def])]; omega
  rw [← (show U n = ⨆ l, Vfam (π l) by simp [U]).trans (Equiv.iSup_comp π), hstep n le_rfl,
    show Finset.univ.filter (fun k : Fin n ↦ k.1 < n) = Finset.univ by ext; simp]

/-- Real-valued ordered Grassmann expansion along a permutation `π`. -/
theorem finrank_iSup_eq_sum_ordered_real {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (π : Equiv.Perm (Fin n)) : (Module.finrank 𝔽 ↥(⨆ i, Vfam i) : ℝ) =
      ∑ k : Fin n, ((Module.finrank 𝔽 ↥(Vfam (π k)) : ℝ) -
        (Module.finrank 𝔽 ↥(Vfam (π k) ⊓ ⨆ l ∈ Finset.Iio k, Vfam (π l)) : ℝ)) := by
  rw [finrank_iSup_eq_sum_ordered Vfam π, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Nat.cast_sub (Submodule.finrank_mono inf_le_left)

/-- Ordered Grassmann expansion reindexed by `i = π k` using `predSet π i`. -/
theorem finrank_iSup_eq_sum_predSet_real {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (π : Equiv.Perm (Fin n)) : (Module.finrank 𝔽 ↥(⨆ i, Vfam i) : ℝ) =
      (∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i) : ℝ)) -
        ∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam (predSet π i)) : ℝ) := by
  rw [finrank_iSup_eq_sum_ordered_real Vfam π, Finset.sum_sub_distrib,
    Equiv.sum_comp π (fun i ↦ (Module.finrank 𝔽 ↥(Vfam i) : ℝ)), ← Equiv.sum_comp π
      (fun i ↦ (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam (predSet π i)) : ℝ))]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [predSet_apply_eq_image_Iio, ← subspaceSum_image, subspaceSum_eq_biSup])

/-- Weighted Grassmann-type formula obtained by averaging over `μ : PMF (Equiv.Perm (Fin n))`. -/
theorem finrank_iSup_eq_weighted_grassmann {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (μ : PMF (Equiv.Perm (Fin n))) : (Module.finrank 𝔽 ↥(⨆ i, Vfam i) : ℝ) =
      (∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i) : ℝ)) -
        ∑ i : Fin n, ∑ S ∈ (Finset.univ.erase i).powerset,
          predProb μ i S * (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ) := by
  classical
  have h1 : ∑ π : Equiv.Perm (Fin n), (μ π).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun π _ ↦ μ.apply_ne_top π),
      show ∑ π : Equiv.Perm (Fin n), μ π = 1 by simpa [tsum_fintype] using μ.tsum_coe]; simp
  conv_lhs => rw [← one_mul (Module.finrank 𝔽 ↥(⨆ i, Vfam i) : ℝ), ← h1, Finset.sum_mul,
    Finset.sum_congr rfl fun π _ ↦ by rw [finrank_iSup_eq_sum_predSet_real Vfam π]]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun π _ ↦ Finset.mem_powerset.mpr (predSet_subset_erase π i))]
  refine Finset.sum_congr rfl fun S _ ↦ ?_; rw [predProb_eq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]

/-- Symmetric Grassmann-type formula obtained by uniform permutation averaging. -/
theorem finrank_iSup_eq_symmetric_grassmann {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    (Module.finrank 𝔽 ↥(⨆ i, Vfam i) : ℝ) =
      ∑ i : Fin n, ((Module.finrank 𝔽 ↥(Vfam i) : ℝ) -
        ∑ S ∈ (Finset.univ.erase i).powerset.filter Finset.Nonempty,
          grassmannCoeff n (S.card + 1) *
            (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ)) := by
  rw [finrank_iSup_eq_weighted_grassmann Vfam (PMF.uniformFintype (Equiv.Perm (Fin n))),
    weighted_grassmann_uniform_eq_symmetric]

/-- Specialization of the symmetric Grassmann formula to `n = 2`. -/
theorem symmetric_grassmann_two (Vfam : Fin 2 → Submodule 𝔽 V) :
    (Module.finrank 𝔽 ↥(⨆ i, Vfam i) : ℝ) = (Module.finrank 𝔽 ↥(Vfam 0) : ℝ) +
      (Module.finrank 𝔽 ↥(Vfam 1) : ℝ) - (Module.finrank 𝔽 ↥(Vfam 0 ⊓ Vfam 1) : ℝ) := by
  rw [finrank_iSup_eq_symmetric_grassmann Vfam, Fin.sum_univ_two,
    show (Finset.univ.erase (0 : Fin 2)).powerset.filter Finset.Nonempty = {{1}} by decide,
    show (Finset.univ.erase (1 : Fin 2)).powerset.filter Finset.Nonempty = {{0}} by decide,
    Finset.sum_singleton, Finset.sum_singleton, Finset.card_singleton, Finset.card_singleton,
    grassmannCoeff_two_two, subspaceSum_singleton, subspaceSum_singleton,
    inf_comm (Vfam 1) (Vfam 0)]; ring

/-- Specialization of the symmetric Grassmann formula to `n = 3`. -/
theorem symmetric_grassmann_three (Vfam : Fin 3 → Submodule 𝔽 V) :
    (Module.finrank 𝔽 ↥(⨆ i, Vfam i) : ℝ) =
      (∑ i : Fin 3, (Module.finrank 𝔽 ↥(Vfam i) : ℝ)) - (1 / 3 : ℝ) *
        (∑ i : Fin 3, ∑ j ∈ Finset.Ioi i, (Module.finrank 𝔽 ↥(Vfam i ⊓ Vfam j) : ℝ)) -
        (1 / 3 : ℝ) * ∑ i : Fin 3, (Module.finrank 𝔽 ↥(Vfam i ⊓ properSum Vfam i) : ℝ) := by
  simp only [finrank_iSup_eq_symmetric_grassmann, Fin.sum_univ_three,
    show (Finset.univ.erase (0 : Fin 3)).powerset.filter Finset.Nonempty =
      {{1}, {2}, Finset.univ.erase 0} by decide, show (Finset.univ.erase
      (1 : Fin 3)).powerset.filter Finset.Nonempty = {{0}, {2}, Finset.univ.erase 1} by decide,
    show (Finset.univ.erase (2 : Fin 3)).powerset.filter Finset.Nonempty =
      {{0}, {1}, Finset.univ.erase 2} by decide, show Finset.Ioi (0 : Fin 3) = {1, 2} by decide,
    show Finset.Ioi (1 : Fin 3) = {2} by decide, show Finset.Ioi (2 : Fin 3) = ∅ by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty]
  simp only [Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  rw [grassmannCoeff_three_two, grassmannCoeff_three_three, subspaceSum_singleton,
    subspaceSum_singleton, subspaceSum_singleton, ← properSum_eq, ← properSum_eq, ← properSum_eq,
    inf_comm (Vfam 1) (Vfam 0), inf_comm (Vfam 2) (Vfam 0), inf_comm (Vfam 2) (Vfam 1)]; ring

/-- Dual symmetric Grassmann-type formula for intersections via dual annihilators. -/
theorem finrank_iInf_eq_dual_symmetric_grassmann {n : ℕ} (hn : 1 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) : (Module.finrank 𝔽 ↥(⨅ i, Vfam i) : ℝ) =
      (∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i) : ℝ)) -
        ∑ i : Fin n, ∑ S ∈ (Finset.univ.erase i).powerset.filter Finset.Nonempty,
          grassmannCoeff n (S.card + 1) *
            (Module.finrank 𝔽 ↥(Vfam i ⊔ subspaceInter Vfam S) : ℝ) := by
  have hcodim (W : Submodule 𝔽 V) : (Module.finrank 𝔽 ↥W.dualAnnihilator : ℝ) =
      (Module.finrank 𝔽 V : ℝ) - (Module.finrank 𝔽 ↥W : ℝ) :=
    eq_sub_of_add_eq' (by exact_mod_cast Subspace.finrank_add_finrank_dualAnnihilator_eq W)
  have hdual := finrank_iSup_eq_symmetric_grassmann (fun i : Fin n ↦ (Vfam i).dualAnnihilator)
  rw [← Subspace.dualAnnihilator_iInf_eq Vfam, hcodim] at hdual
  simp_rw [hcodim, show ∀ (i : Fin n) (S : Finset (Fin n)), (Module.finrank 𝔽
      ↥((Vfam i).dualAnnihilator ⊓ subspaceSum (fun j ↦ (Vfam j).dualAnnihilator) S) : ℝ) =
      (Module.finrank 𝔽 V : ℝ) - (Module.finrank 𝔽 ↥(Vfam i ⊔ subspaceInter Vfam S) : ℝ) from
      fun i S ↦ by rw [subspaceSum_eq_biSup, ← dualAnnihilator_subspaceInter Vfam S,
        ← Submodule.dualAnnihilator_sup_eq, hcodim], mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hdual
  rw [sum_grassmannCoeff_powerset_nonempty hn] at hdual; linarith

/-- Specialization of the dual symmetric Grassmann formula to `n = 2`. -/
theorem dual_symmetric_grassmann_two (Vfam : Fin 2 → Submodule 𝔽 V) :
    (Module.finrank 𝔽 ↥(Vfam 0 ⊓ Vfam 1) : ℝ) = (Module.finrank 𝔽 ↥(Vfam 0) : ℝ) +
      (Module.finrank 𝔽 ↥(Vfam 1) : ℝ) - (Module.finrank 𝔽 ↥(Vfam 0 ⊔ Vfam 1) : ℝ) := by
  have h := finrank_iInf_eq_dual_symmetric_grassmann (by decide : 1 ≤ 2) Vfam
  rw [le_antisymm (le_inf (iInf_le Vfam 0) (iInf_le Vfam 1))
      (le_iInf fun i ↦ by fin_cases i <;> [exact inf_le_left; exact inf_le_right]),
    Fin.sum_univ_two, Fin.sum_univ_two,
    show (Finset.univ.erase (0 : Fin 2)).powerset.filter Finset.Nonempty = {{1}} by decide,
    show (Finset.univ.erase (1 : Fin 2)).powerset.filter Finset.Nonempty = {{0}} by decide,
    Finset.sum_singleton, Finset.sum_singleton, Finset.card_singleton, Finset.card_singleton,
    grassmannCoeff_two_two, subspaceInter_singleton, subspaceInter_singleton,
    sup_comm (Vfam 1) (Vfam 0)] at h; linarith

private theorem finrank_iSup_add_inf_properSum {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (i : Fin n) : Module.finrank 𝔽 ↥(⨆ j, Vfam j) +
      Module.finrank 𝔽 ↥(Vfam i ⊓ properSum Vfam i) =
      Module.finrank 𝔽 ↥(Vfam i) + Module.finrank 𝔽 ↥(properSum Vfam i) := by
  rw [← show Vfam i ⊔ properSum Vfam i = ⨆ j, Vfam j by rw [properSum_eq, ← subspaceSum_insert,
    Finset.insert_erase (Finset.mem_univ i), subspaceSum_univ]]
  exact Submodule.finrank_sup_add_finrank_inf_eq (Vfam i) (properSum Vfam i)

/-- Natural-number Tian–Makrides–Szemberg identity for maximal proper sums. -/
theorem tian_makrides_szemberg_sum_nat {n : ℕ} (hn : 1 ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    (n - 1) * Module.finrank 𝔽 ↥(⨆ i, Vfam i) + Module.finrank 𝔽 ↥(commonProperSum Vfam) =
      ∑ i : Fin n, Module.finrank 𝔽 ↥(properSum Vfam i) := by
  classical
  have hle (k : Fin n) : properSum Vfam k ≤ ⨆ j, Vfam j :=
    properSum_eq Vfam k ▸ subspaceSum_univ Vfam ▸ subspaceSum_mono Vfam (Finset.erase_subset _ _)
  have hmem {a b : Fin n} (h : a ≠ b) : Vfam a ≤ properSum Vfam b :=
    properSum_eq Vfam b ▸ le_subspaceSum_of_mem _ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
  have hS (S : Finset (Fin n)) : S.Nonempty → (S.card - 1) * Module.finrank 𝔽 ↥(⨆ i, Vfam i) +
      Module.finrank 𝔽 ↥(⨅ k ∈ S, properSum Vfam k) =
      ∑ k ∈ S, Module.finrank 𝔽 ↥(properSum Vfam k) := by
    induction S using Finset.induction_on with
    | empty => exact fun h ↦ absurd h Finset.not_nonempty_empty
    | insert a T haT ih =>
      intro _; rcases T.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
      · rw [Finset.insert_empty, Finset.iInf_singleton]; simp
      · have hsup : properSum Vfam a ⊔ (⨅ k ∈ T, properSum Vfam k) = ⨆ j, Vfam j :=
          le_antisymm (sup_le (hle a) ((biInf_le _ hb).trans (hle b))) (iSup_le fun j ↦ by
            by_cases hja : j = a
            · subst hja; exact le_sup_of_le_right (le_iInf₂ fun k hk ↦ hmem fun h ↦ haT (h ▸ hk))
            · exact le_sup_of_le_left (hmem hja))
        have hg := Submodule.finrank_sup_add_finrank_inf_eq (properSum Vfam a)
          (⨅ k ∈ T, properSum Vfam k); rw [hsup, ← Finset.iInf_insert] at hg
        have hp := ih ⟨b, hb⟩
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Finset.card_pos.mpr ⟨b, hb⟩)
        rw [Finset.card_insert_of_notMem haT, Finset.sum_insert haT, Nat.add_sub_cancel, hm,
          Nat.succ_mul]; rw [hm, Nat.add_sub_cancel] at hp; omega
  have huniv := hS Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rwa [Finset.card_univ, Fintype.card_fin, show (⨅ k ∈ (Finset.univ : Finset (Fin n)),
    properSum Vfam k) = commonProperSum Vfam by simp [commonProperSum_eq]] at huniv

/-- Real-valued Tian–Makrides–Szemberg identity for maximal proper sums. -/
theorem tian_makrides_szemberg_sum {n : ℕ} (hn : 1 ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    ((n : ℝ) - 1) * (Module.finrank 𝔽 ↥(⨆ i, Vfam i) : ℝ) =
      (∑ i : Fin n, (Module.finrank 𝔽 ↥(properSum Vfam i) : ℝ)) -
        (Module.finrank 𝔽 ↥(commonProperSum Vfam) : ℝ) := by
  have h : (((n - 1 : ℕ) : ℝ) * (Module.finrank 𝔽 ↥(⨆ i, Vfam i) : ℝ)) + (Module.finrank 𝔽
    ↥(commonProperSum Vfam) : ℝ) = ∑ i : Fin n, (Module.finrank 𝔽 ↥(properSum Vfam i) : ℝ) := by
    exact_mod_cast tian_makrides_szemberg_sum_nat hn Vfam
  rw [Nat.cast_sub hn, Nat.cast_one] at h; linarith

/-- Makrides–Szemberg corollary relating $\sum_i V_i$, $V_i \cap W_i$, and $Y$. -/
theorem makrides_szemberg_corollary {n : ℕ} (hn : 1 ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    Module.finrank 𝔽 ↥(⨆ i, Vfam i) + ∑ i : Fin n, Module.finrank 𝔽 ↥(Vfam i ⊓ properSum Vfam i) =
      (∑ i : Fin n, Module.finrank 𝔽 ↥(Vfam i)) + Module.finrank 𝔽 ↥(commonProperSum Vfam) := by
  have hsum : Finset.sum Finset.univ (fun i ↦ Module.finrank 𝔽 ↥(⨆ j, Vfam j) +
      Module.finrank 𝔽 ↥(Vfam i ⊓ properSum Vfam i)) =
      ∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i) + Module.finrank 𝔽 ↥(properSum Vfam i)) :=
    Finset.sum_congr rfl fun i _ ↦ finrank_iSup_add_inf_properSum Vfam i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum; have htms := tian_makrides_szemberg_sum_nat hn Vfam
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel] at htms; rw [Nat.succ_mul] at hsum; omega

/-- Equality of the symmetric Grassmann and Tian–Makrides–Szemberg total overlap corrections. -/
theorem symmetric_grassmann_correction_eq_tms {n : ℕ} (hn : 1 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    (∑ i : Fin n, ∑ S ∈ (Finset.univ.erase i).powerset.filter Finset.Nonempty,
      grassmannCoeff n (S.card + 1) * (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ)) =
      (∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i ⊓ properSum Vfam i) : ℝ)) -
        (Module.finrank 𝔽 ↥(commonProperSum Vfam) : ℝ) := by
  have hsym := finrank_iSup_eq_symmetric_grassmann Vfam; rw [Finset.sum_sub_distrib] at hsym
  have hms : (Module.finrank 𝔽 ↥(⨆ i, Vfam i) : ℝ) + ∑ i : Fin n,
      (Module.finrank 𝔽 ↥(Vfam i ⊓ properSum Vfam i) : ℝ) = (∑ i : Fin n,
      (Module.finrank 𝔽 ↥(Vfam i) : ℝ)) + (Module.finrank 𝔽 ↥(commonProperSum Vfam) : ℝ) := by
    exact_mod_cast makrides_szemberg_corollary hn Vfam
  linarith

private theorem sum_powerset_nonempty_erase {n : ℕ} (g : Fin n → Finset (Fin n) → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      ∑ S ∈ ((Finset.univ.erase i).erase j).powerset.filter Finset.Nonempty, g j S) =
      ∑ j : Fin n, ∑ S ∈ (Finset.univ.erase j).powerset.filter Finset.Nonempty,
        (((n - (S.card + 1) : ℕ) : ℝ) * g j S) := by
  classical
  have h1 (i : Fin n) : (∑ j ∈ Finset.univ.erase i, ∑ S ∈ ((Finset.univ.erase i).erase
      j).powerset.filter Finset.Nonempty, g j S) = ∑ j : Fin n, ∑ S ∈ (Finset.univ.erase
      j).powerset.filter Finset.Nonempty, if i ∈ (Finset.univ.erase j) \ S then g j S else 0 := by
    rw [← Finset.sum_subset (Finset.erase_subset i Finset.univ) fun j _ hj ↦
      by rw [show j = i by simpa using hj]; exact Finset.sum_eq_zero fun _ _ ↦ by simp]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl; have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_sdiff, Finset.subset_iff,
      Finset.mem_erase, Finset.mem_univ, and_true]; grind
  simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hs := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hle : S.card ≤ n - 1 := by simpa [Finset.card_erase_of_mem] using Finset.card_le_card hs
  rw [← Finset.sum_filter, show (Finset.univ.filter fun i ↦ i ∈ (Finset.univ.erase j) \ S) =
      (Finset.univ.erase j) \ S by ext; simp, Finset.sum_const, nsmul_eq_mul,
    Finset.card_sdiff_of_subset hs, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin]; have hn1 : 1 ≤ n := Fin.pos j
  rw [show n - 1 - S.card = n - (S.card + 1) by omega]

/-- Inductive proof of the symmetric Grassmann-type formula via maximal proper sums $W_i$. -/
theorem finrank_iSup_eq_symmetric_grassmann_inductive {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    (Module.finrank 𝔽 ↥(⨆ i, Vfam i) : ℝ) =
      ∑ i : Fin n, ((Module.finrank 𝔽 ↥(Vfam i) : ℝ) -
        ∑ S ∈ (Finset.univ.erase i).powerset.filter Finset.Nonempty,
          grassmannCoeff n (S.card + 1) *
            (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam S) : ℝ)) := by
  classical
  induction n with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · rw [le_antisymm (iSup_le fun i ↦ by fin_cases i; exact le_rfl) (le_iSup Vfam 0),
        Fin.sum_univ_one, show (Finset.univ.erase (0 : Fin 1)).powerset.filter Finset.Nonempty =
        ∅ by decide, Finset.sum_empty, sub_zero]
    · let r (U : Submodule 𝔽 V) : ℝ := (Module.finrank 𝔽 ↥U : ℝ)
      let P (U : Finset (Fin (m + 1 + 1))) := U.powerset.filter Finset.Nonempty
      have hn_ne : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hW (i : Fin (m + 1 + 1)) : r (properSum Vfam i) = (∑ j ∈ Finset.univ.erase i,
          r (Vfam j)) - ∑ j ∈ Finset.univ.erase i, ∑ S ∈ P ((Finset.univ.erase i).erase j),
          grassmannCoeff (m + 1) (S.card + 1) * r (Vfam j ⊓ subspaceSum Vfam S) := by
        let e := i.succAboveOrderEmb.toEmbedding
        have himg : (Finset.univ : Finset (Fin (m + 1))).map e = Finset.univ.erase i := by
          ext; simp [e, Fin.exists_succAbove_eq_iff]
        have hmap (S₀ : Finset (Fin (m + 1))) :
            subspaceSum (fun a ↦ Vfam (e a)) S₀ = subspaceSum Vfam (S₀.map e) := by
          rw [Finset.map_eq_image, subspaceSum_image]
        dsimp only [r, P]; rw [show properSum Vfam i = ⨆ q : Fin (m + 1), Vfam (e q) by
          rw [properSum_eq, ← himg, ← hmap Finset.univ, subspaceSum_univ],
          ih (fun q ↦ Vfam (e q)), Finset.sum_sub_distrib, ← himg, Finset.sum_map, Finset.sum_map]
        congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← Finset.map_erase e _ q, sum_map_powerset_nonempty]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_map, hmap]
      have hswap : (∑ i : Fin (m + 1 + 1), ∑ j ∈ Finset.univ.erase i, ∑ S ∈ P
          ((Finset.univ.erase i).erase j), grassmannCoeff (m + 1) (S.card + 1) *
          r (Vfam j ⊓ subspaceSum Vfam S)) + (∑ j : Fin (m + 1 + 1),
          r (Vfam j ⊓ properSum Vfam j)) = ((m + 1 + 1 : ℕ) : ℝ) * ∑ j : Fin (m + 1 + 1),
          ∑ S ∈ P (Finset.univ.erase j), grassmannCoeff (m + 1 + 1) (S.card + 1) *
          r (Vfam j ⊓ subspaceSum Vfam S) := by
        rw [sum_powerset_nonempty_erase, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hc : (Finset.univ.erase j).card = m + 1 := by simp
        have hfull : Finset.univ.erase j ∈ P (Finset.univ.erase j) := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, Finset.card_pos.mp (by omega)⟩
        rw [← Finset.sum_erase_add _ _ hfull, Finset.mul_sum, show ((m + 1 + 1 -
          ((Finset.univ.erase j).card + 1) : ℕ) : ℝ) * _ = 0 by simp [hc], add_zero,
          ← Finset.sum_erase_add (P (Finset.univ.erase j)) _ hfull]; congr 1
        · refine Finset.sum_congr rfl fun S hS ↦ ?_
          obtain ⟨hSne, hSmem⟩ := Finset.mem_erase.mp hS
          obtain ⟨hSpow, hSnonempty⟩ := Finset.mem_filter.mp hSmem
          have hlt := Finset.card_lt_card
            (ssubset_of_subset_of_ne (Finset.mem_powerset.mp hSpow) hSne); rw [hc] at hlt
          rw [← grassmannCoeff_inductive_step (Nat.succ_le_succ hSnonempty.card_pos)
            (Nat.succ_lt_succ hlt)]; field_simp [hn_ne]; exact mul_right_comm _ _ _
        · dsimp only [r]; rw [hc, grassmannCoeff_self (m + 1 + 1), ← properSum_eq, ← mul_assoc,
            mul_inv_cancel₀ hn_ne, one_mul]
      have havg : ((m + 1 + 1 : ℕ) : ℝ) * r (⨆ j, Vfam j) = ∑ i : Fin (m + 1 + 1),
          (r (properSum Vfam i) + r (Vfam i) - r (Vfam i ⊓ properSum Vfam i)) := by
        rw [← show ∑ _i : Fin (m + 1 + 1), r (⨆ j, Vfam j) =
          ((m + 1 + 1 : ℕ) : ℝ) * r (⨆ j, Vfam j) by simp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hg : (Module.finrank 𝔽 ↥(⨆ j, Vfam j) : ℝ) +
            (Module.finrank 𝔽 ↥(Vfam i ⊓ properSum Vfam i) : ℝ) =
            (Module.finrank 𝔽 ↥(Vfam i) : ℝ) + (Module.finrank 𝔽 ↥(properSum Vfam i) : ℝ) := by
          exact_mod_cast finrank_iSup_add_inf_properSum Vfam i
        dsimp only [r]; linarith
      simp_rw [hW] at havg; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib] at havg; dsimp only [r, P] at hswap havg
      have hdim_sum : (∑ i : Fin (m + 1 + 1), ∑ j ∈ Finset.univ.erase i,
          (Module.finrank 𝔽 ↥(Vfam j) : ℝ)) + ∑ i : Fin (m + 1 + 1),
          (Module.finrank 𝔽 ↥(Vfam i) : ℝ) = ((m + 1 + 1 : ℕ) : ℝ) * ∑ j : Fin (m + 1 + 1),
          (Module.finrank 𝔽 ↥(Vfam j) : ℝ) := by simp_rw [← Finset.sum_add_distrib,
          Finset.sum_erase_add _ _ (Finset.mem_univ _), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_sub_distrib, ← mul_right_inj' hn_ne, mul_sub]; linarith

end Subspaces

private theorem finrank_span_ne_zero {𝔽 : Type u} [Field 𝔽] {m : ℕ} {v : Fin m → 𝔽}
    (k : Fin m) (hk : v k = 1) : Module.finrank 𝔽 ↥(Submodule.span 𝔽 {v}) = 1 :=
  finrank_span_singleton fun h0 ↦ one_ne_zero (α := 𝔽) (hk ▸ congr_fun h0 k)

private theorem span_inf_eq_bot {𝔽 : Type u} [Field 𝔽] {v w : Fin 2 → 𝔽}
    (h : ∀ a b : 𝔽, a • v = b • w → a = 0) : Submodule.span 𝔽 {v} ⊓ Submodule.span 𝔽 {w} = ⊥ := by
  rw [eq_bot_iff]; rintro x ⟨hv, hw⟩; rcases Submodule.mem_span_singleton.mp hv with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hw with ⟨b, hb⟩; simp [h a b hb.symm]

/-- Each line in `threeLines 𝔽` is one-dimensional over any field `𝔽`. -/
theorem finrank_threeLines {𝔽 : Type u} [Field 𝔽] (i : Fin 3) :
    Module.finrank 𝔽 ↥(threeLines 𝔽 i) = 1 := by
  fin_cases i
  · exact (threeLines_zero 𝔽).symm ▸ finrank_span_ne_zero 0 (by simp)
  · exact (threeLines_one 𝔽).symm ▸ finrank_span_ne_zero 1 (by simp)
  · exact (threeLines_two 𝔽).symm ▸ finrank_span_ne_zero 0 (by simp)

/-- Distinct lines in `threeLines 𝔽` have trivial pairwise intersection over any field `𝔽`. -/
theorem threeLines_inf_eq_bot {𝔽 : Type u} [Field 𝔽] {i j : Fin 3} (hij : i ≠ j) :
    threeLines 𝔽 i ⊓ threeLines 𝔽 j = ⊥ := by
  have hlt {a b : Fin 3} (hab : a < b) : threeLines 𝔽 a ⊓ threeLines 𝔽 b = ⊥ := by
    rcases a with ⟨_ | _ | _ | _, ha⟩ <;> rcases b with ⟨_ | _ | _ | _, hb⟩ <;>
      try (simp only [Fin.lt_def] at hab; omega)
    · exact (threeLines_zero 𝔽).symm ▸ (threeLines_one 𝔽).symm ▸
        span_inf_eq_bot fun _ _ h ↦ by simpa using congr_fun h 0
    · exact (threeLines_zero 𝔽).symm ▸ (threeLines_two 𝔽).symm ▸ span_inf_eq_bot fun _ b h ↦ by
        simpa [show b = 0 by simpa using (congr_fun h 1).symm] using congr_fun h 0
    · exact (threeLines_one 𝔽).symm ▸ (threeLines_two 𝔽).symm ▸ span_inf_eq_bot fun _ b h ↦ by
        simpa [show b = 0 by simpa using (congr_fun h 0).symm] using congr_fun h 1
  exact (lt_or_gt_of_ne hij).elim hlt fun hgt ↦ (inf_comm _ _).trans (hlt hgt)

/-- Each line in `threeLines 𝔽` is contained in the sum of the remaining two lines. -/
theorem threeLines_inf_properSum {𝔽 : Type u} [Field 𝔽] (i : Fin 3) :
    threeLines 𝔽 i ⊓ properSum (threeLines 𝔽) i = threeLines 𝔽 i := by
  rw [inf_eq_left, properSum_eq]
  have hm0 : (Pi.single 0 1 : Fin 2 → 𝔽) ∈ threeLines 𝔽 0 :=
    threeLines_zero 𝔽 ▸ Submodule.subset_span rfl
  have hm1 : (Pi.single 1 1 : Fin 2 → 𝔽) ∈ threeLines 𝔽 1 :=
    threeLines_one 𝔽 ▸ Submodule.subset_span rfl
  have hm2 : (Pi.single 0 1 + Pi.single 1 1 : Fin 2 → 𝔽) ∈ threeLines 𝔽 2 :=
    threeLines_two 𝔽 ▸ Submodule.subset_span rfl
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · rw [show (⟨0, hi⟩ : Fin 3) = 0 from rfl, show Finset.univ.erase (0 : Fin 3) = {1, 2} by
      decide, subspaceSum_insert, subspaceSum_singleton, threeLines_zero,
      Submodule.span_singleton_le_iff_mem]
    simpa using Submodule.sub_mem _ (Submodule.mem_sup_right hm2) (Submodule.mem_sup_left hm1)
  · rw [show (⟨0 + 1, hi⟩ : Fin 3) = 1 from rfl, show Finset.univ.erase (1 : Fin 3) = {0, 2} by
      decide, subspaceSum_insert, subspaceSum_singleton, threeLines_one,
      Submodule.span_singleton_le_iff_mem]
    simpa using Submodule.sub_mem _ (Submodule.mem_sup_right hm2) (Submodule.mem_sup_left hm0)
  · rw [show (⟨0 + 1 + 1, hi⟩ : Fin 3) = 2 from rfl, show Finset.univ.erase (2 : Fin 3) = {0, 1}
      by decide, subspaceSum_insert, subspaceSum_singleton, threeLines_two,
      Submodule.span_singleton_le_iff_mem]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hm0) (Submodule.mem_sup_right hm1)
  · omega

/-- The three distinct lines in `threeLines 𝔽` span $\mathbb{F}^2$ of dimension `2`. -/
theorem finrank_iSup_threeLines {𝔽 : Type u} [Field 𝔽] :
    Module.finrank 𝔽 ↥(⨆ i, threeLines 𝔽 i) = 2 := by
  have h := symmetric_grassmann_three (threeLines 𝔽)
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    show Finset.Ioi (0 : Fin 3) = {1, 2} by decide, show Finset.Ioi (1 : Fin 3) = {2} by decide,
    show Finset.Ioi (2 : Fin 3) = ∅ by decide, Finset.sum_pair (by decide), Finset.sum_singleton,
    Finset.sum_empty, threeLines_inf_properSum, threeLines_inf_properSum,
    threeLines_inf_properSum, threeLines_inf_eq_bot (by decide : (0 : Fin 3) ≠ 1),
    threeLines_inf_eq_bot (by decide : (0 : Fin 3) ≠ 2),
    threeLines_inf_eq_bot (by decide : (1 : Fin 3) ≠ 2), finrank_bot, finrank_threeLines,
    finrank_threeLines, finrank_threeLines] at h
  exact Nat.cast_inj.mp (by norm_num at h; exact_mod_cast h :
    (Module.finrank 𝔽 ↥(⨆ i, threeLines 𝔽 i) : ℝ) = ((2 : ℕ) : ℝ))

/-- Concrete two-subspace family $V_0 = \mathrm{span}\{e_0\}$, $V_1 = \mathbb{F}^2$. -/
def weightedExampleSubspaces (𝔽 : Type u) [Field 𝔽] (i : Fin 2) : Submodule 𝔽 (Fin 2 → 𝔽) :=
  match i with | ⟨0, _⟩ => Submodule.span 𝔽 {Pi.single 0 1} | ⟨1, _⟩ => ⊤
/-- Unapplied defining equation for `weightedExampleSubspaces`. -/
theorem weightedExampleSubspaces_def (𝔽 : Type u) [Field 𝔽] :
    weightedExampleSubspaces 𝔽 = fun i : Fin 2 ↦
      match i with | ⟨0, _⟩ => Submodule.span 𝔽 {Pi.single 0 1} | ⟨1, _⟩ => ⊤ := by rfl
/-- Evaluation of `weightedExampleSubspaces 𝔽` at index `0`. -/
@[simp, grind =] theorem weightedExampleSubspaces_zero (𝔽 : Type u) [Field 𝔽] :
    weightedExampleSubspaces 𝔽 0 = Submodule.span 𝔽 {Pi.single 0 1} := by rfl
/-- Evaluation of `weightedExampleSubspaces 𝔽` at index `1`. -/
@[simp, grind =] theorem weightedExampleSubspaces_one (𝔽 : Type u) [Field 𝔽] :
    weightedExampleSubspaces 𝔽 1 = ⊤ := by rfl

/-- The `(3/4, 1/4)`-weighted distribution on `Equiv.Perm (Fin 2)`. -/
noncomputable def weightedExamplePMF : PMF (Equiv.Perm (Fin 2)) :=
  (PMF.pure 1).mix (a := 3 / 4) (b := 1 / 4) (by norm_num) (PMF.pure (Equiv.swap 0 1))
/-- Unapplied defining equation for `weightedExamplePMF`. -/
theorem weightedExamplePMF_def : weightedExamplePMF = (PMF.pure 1).mix (a := 3 / 4) (b := 1 / 4)
    (by norm_num) (PMF.pure (Equiv.swap 0 1)) := by rfl
/-- Explicit point mass evaluation of `weightedExamplePMF`. -/
@[simp, grind =] theorem weightedExamplePMF_apply (π : Equiv.Perm (Fin 2)) :
    weightedExamplePMF π = (3 / 4 : ℝ≥0∞) * PMF.pure 1 π +
      (1 / 4 : ℝ≥0∞) * PMF.pure (Equiv.swap 0 1) π := by
  rw [weightedExamplePMF_def, PMF.mix_apply]; norm_num

private theorem predProb_fin2 (i : Fin 2) (S : Finset (Fin 2)) :
    predProb weightedExamplePMF i S = (if predSet (1 : Equiv.Perm (Fin 2)) i = S then
      (3 / 4 : ℝ) else 0) + if predSet (Equiv.swap (0 : Fin 2) 1) i = S then 1 / 4 else 0 := by
  rw [predProb_eq, Finset.sum_filter, (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by decide) : ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) = Finset.univ).symm,
    Finset.sum_pair (by decide), weightedExamplePMF_apply, weightedExamplePMF_apply]
  norm_num [PMF.pure_apply, show (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 by decide,
    show Equiv.swap (0 : Fin 2) 1 ≠ 1 by decide]

/-- Under `weightedExamplePMF`, $\mathrm{p}_\mu(1, \{0\}) = 3 / 4$. -/
theorem predProb_weightedExamplePMF_one : predProb weightedExamplePMF 1 {0} = 3 / 4 := by
  rw [predProb_fin2, ite_eq_left_iff.mpr fun h ↦ absurd (by ext j; fin_cases j <;>
      (simp only [mem_predSet_iff, Finset.mem_singleton]; decide)) h, ite_eq_right_iff.mpr
    fun h ↦ absurd (mem_predSet_iff.mp (h ▸ Finset.mem_singleton_self 0)) (by decide)]; norm_num

/-- Under `weightedExamplePMF`, $\mathrm{p}_\mu(0, \{1\}) = 1 / 4$. -/
theorem predProb_weightedExamplePMF_zero : predProb weightedExamplePMF 0 {1} = 1 / 4 := by
  rw [predProb_fin2, ite_eq_right_iff.mpr fun h ↦ absurd (mem_predSet_iff.mp
      (h ▸ Finset.mem_singleton_self 1)) (by decide), ite_eq_left_iff.mpr fun h ↦ absurd
    (by ext j; fin_cases j <;> (simp only [mem_predSet_iff, Finset.mem_singleton]; decide)) h]
  norm_num

private theorem finrank_weightedExample_zero {𝔽 : Type u} [Field 𝔽] :
    Module.finrank 𝔽 ↥(weightedExampleSubspaces 𝔽 0) = 1 := by
  rw [weightedExampleSubspaces_zero]; exact finrank_span_ne_zero 0 (by simp)

/-- Expected dimension contribution of $V_0$ under `weightedExamplePMF` equals `3 / 4`. -/
theorem weightedExample_contrib_zero {𝔽 : Type u} [Field 𝔽] :
    (Module.finrank 𝔽 ↥(weightedExampleSubspaces 𝔽 0) : ℝ) -
      ∑ S ∈ (Finset.univ.erase (0 : Fin 2)).powerset, predProb weightedExamplePMF 0 S *
        (Module.finrank 𝔽
          ↥(weightedExampleSubspaces 𝔽 0 ⊓ subspaceSum (weightedExampleSubspaces 𝔽) S) : ℝ) =
      3 / 4 := by
  rw [show (Finset.univ.erase (0 : Fin 2)).powerset = {∅, {1}} by decide,
    Finset.sum_pair (by decide), subspaceSum_empty, inf_bot_eq, finrank_bot, Nat.cast_zero,
    mul_zero, zero_add, subspaceSum_singleton, weightedExampleSubspaces_one, inf_top_eq,
    finrank_weightedExample_zero, predProb_weightedExamplePMF_zero, Nat.cast_one]; ring

/-- Expected dimension contribution of $V_1$ under `weightedExamplePMF` equals `5 / 4`. -/
theorem weightedExample_contrib_one {𝔽 : Type u} [Field 𝔽] :
    (Module.finrank 𝔽 ↥(weightedExampleSubspaces 𝔽 1) : ℝ) -
      ∑ S ∈ (Finset.univ.erase (1 : Fin 2)).powerset, predProb weightedExamplePMF 1 S *
        (Module.finrank 𝔽
          ↥(weightedExampleSubspaces 𝔽 1 ⊓ subspaceSum (weightedExampleSubspaces 𝔽) S) : ℝ) =
      5 / 4 := by
  rw [show (Finset.univ.erase (1 : Fin 2)).powerset = {∅, {0}} by decide,
    Finset.sum_pair (by decide), subspaceSum_empty, inf_bot_eq, finrank_bot, Nat.cast_zero,
    mul_zero, zero_add, subspaceSum_singleton, weightedExampleSubspaces_one, finrank_top,
    Module.finrank_fin_fun, top_inf_eq, finrank_weightedExample_zero,
    predProb_weightedExamplePMF_one, Nat.cast_one, Nat.cast_ofNat]; ring

/-- The weighted Grassmann sum for `weightedExampleSubspaces` and `weightedExamplePMF` is `2`. -/
theorem finrank_iSup_weightedExampleSubspaces {𝔽 : Type u} [Field 𝔽] :
    Module.finrank 𝔽 ↥(⨆ i, weightedExampleSubspaces 𝔽 i) = 2 := by
  have h := finrank_iSup_eq_weighted_grassmann (weightedExampleSubspaces 𝔽) weightedExamplePMF
  rw [← Finset.sum_sub_distrib, Fin.sum_univ_two, weightedExample_contrib_zero,
    weightedExample_contrib_one] at h
  exact Nat.cast_inj.mp (by norm_num at h; exact_mod_cast h :
    (Module.finrank 𝔽 ↥(⨆ i, weightedExampleSubspaces 𝔽 i) : ℝ) = ((2 : ℕ) : ℝ))

end Papers.arxiv_2610_06739
