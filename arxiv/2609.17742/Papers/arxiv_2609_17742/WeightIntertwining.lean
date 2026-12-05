module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Tarasov, Alexander Varchenko,
   "Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step", arXiv:2609.17742
   (v2), https://arxiv.org/abs/2609.17742v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17742.WeightFunction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Site Permutations and Adjacent R-Matrix Intertwining on Weight Subspaces

This module formalizes:
1. Site permutations on `WeightIdx n r` and the induced linear equivalences `permWeightSpace`
   on `WeightSpace q μ r`.
2. Matrix entries of `rMatrixOnWeight` in `weightSpaceBasis` and conjugation of `rMatrixOnWeight`
   by `permWeightSpace`.
3. Adjacent `n`-site `R`-matrix intertwining of the symmetrized weight function `weightVec`
   (`rMatrixOnWeight_adj_weightVec`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2609_17742

public section

open scoped BigOperators
open TauCeti.UqSl2 (VermaModule)

section PermAndIntertwining
variable {q : ℂ} {n r : ℕ} {μ : Fin n → ℂ}

/-- Action of a site permutation `σ` on `WeightIdx n r`, moving coordinate `i` to `σ i`. -/
def permWeightIdx (σ : Equiv.Perm (Fin n)) (idx : WeightIdx n r) : WeightIdx n r :=
  ⟨fun i ↦ idx.1 (σ.symm i), (Equiv.sum_comp σ.symm idx.1).trans idx.2⟩

theorem permWeightIdx_def (σ : Equiv.Perm (Fin n)) (idx : WeightIdx n r) :
    permWeightIdx σ idx =
      ⟨fun i ↦ idx.1 (σ.symm i), (Equiv.sum_comp σ.symm idx.1).trans idx.2⟩ := by rfl

@[simp]
theorem permWeightIdx_apply (σ : Equiv.Perm (Fin n)) (idx : WeightIdx n r) (i : Fin n) :
    (permWeightIdx σ idx).1 i = idx.1 (σ.symm i) := by rfl

@[simp]
theorem permWeightIdx_one (idx : WeightIdx n r) : permWeightIdx 1 idx = idx :=
  Subtype.ext (funext fun _ ↦ rfl)

theorem permWeightIdx_mul (σ₂ σ₁ : Equiv.Perm (Fin n)) (idx : WeightIdx n r) :
    permWeightIdx (σ₂ * σ₁) idx = permWeightIdx σ₂ (permWeightIdx σ₁ idx) :=
  Subtype.ext (funext fun _ ↦ rfl)

/-- Bijection on `WeightIdx n r` induced by a site permutation `σ`. -/
def permWeightIdxEquiv (σ : Equiv.Perm (Fin n)) : WeightIdx n r ≃ WeightIdx n r where
  toFun := permWeightIdx σ
  invFun := permWeightIdx σ.symm
  left_inv idx := Subtype.ext (funext fun i ↦ by simp)
  right_inv idx := Subtype.ext (funext fun i ↦ by simp)

@[simp]
theorem permWeightIdxEquiv_apply (σ : Equiv.Perm (Fin n)) (idx : WeightIdx n r) :
    permWeightIdxEquiv σ idx = permWeightIdx σ idx := by rfl

/-- Linear equivalence `WeightSpace q (μ ∘ σ) r ≃ₗ[ℂ] WeightSpace q μ r` moving slot `i` to `σ i`.
-/
noncomputable def permWeightSpace (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ)
    (σ : Equiv.Perm (Fin n)) : WeightSpace q (μ ∘ σ) r ≃ₗ[ℂ] WeightSpace q μ r :=
  (weightSpaceBasis hq (fun j ↦ hμ (σ j)) r).equiv (weightSpaceBasis hq hμ r) (permWeightIdxEquiv σ)

theorem permWeightSpace_def (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ) (σ : Equiv.Perm (Fin n)) :
    permWeightSpace hq hμ r σ =
      (weightSpaceBasis hq (fun j ↦ hμ (σ j)) r).equiv (weightSpaceBasis hq hμ r)
        (permWeightIdxEquiv σ) := by rfl

@[simp]
theorem permWeightSpace_basis_apply (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ)
    (σ : Equiv.Perm (Fin n)) (idx : WeightIdx n r) :
    permWeightSpace hq hμ r σ (weightSpaceBasis hq (fun j ↦ hμ (σ j)) r idx) =
      weightSpaceBasis hq hμ r (permWeightIdx σ idx) := by
  rw [permWeightSpace_def, Module.Basis.equiv_apply, permWeightIdxEquiv_apply]

theorem permWeightSpace_trans (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ)
    (σ₂ σ₁ : Equiv.Perm (Fin n)) (v : WeightSpace q (μ ∘ ⇑(σ₂ * σ₁)) r) :
    permWeightSpace hq hμ r σ₂ (permWeightSpace hq (fun j ↦ hμ (σ₂ j)) r σ₁ v) =
      permWeightSpace hq hμ r (σ₂ * σ₁) v := by
  have hlin : (permWeightSpace hq hμ r σ₂).toLinearMap ∘ₗ
        (permWeightSpace hq (fun j ↦ hμ (σ₂ j)) r σ₁).toLinearMap =
      (permWeightSpace hq hμ r (σ₂ * σ₁)).toLinearMap := by
    apply (weightSpaceBasis hq (fun j ↦ hμ ((σ₂ * σ₁) j)) r).ext; intro idx
    change permWeightSpace hq hμ r σ₂ (permWeightSpace hq (fun j ↦ hμ (σ₂ j)) r σ₁
        (weightSpaceBasis hq (fun j ↦ hμ (σ₂ (σ₁ j))) r idx)) =
      permWeightSpace hq hμ r (σ₂ * σ₁) (weightSpaceBasis hq (fun j ↦ hμ ((σ₂ * σ₁) j)) r idx)
    rw [permWeightSpace_basis_apply, permWeightSpace_basis_apply, permWeightSpace_basis_apply,
      permWeightIdx_mul]
  exact LinearMap.congr_fun hlin v

theorem weightSpaceBasis_repr_permWeightSpace (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ)
    (σ : Equiv.Perm (Fin n)) (v : WeightSpace q (μ ∘ σ) r) (idx : WeightIdx n r) :
    (weightSpaceBasis hq hμ r).repr (permWeightSpace hq hμ r σ v) idx =
      (weightSpaceBasis hq (fun j ↦ hμ (σ j)) r).repr v (permWeightIdx σ.symm idx) := by
  let Bσ := weightSpaceBasis hq (fun j ↦ hμ (σ j)) r
  conv_lhs => rw [(Bσ.linearCombination_repr v).symm, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_sum, Finset.sum_apply']
  rw [Finset.sum_eq_single (permWeightIdx σ.symm idx)]
  · simp only [Bσ, map_smul, permWeightSpace_basis_apply, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply,
      show permWeightIdx σ (permWeightIdx σ.symm idx) = idx from
        Subtype.ext (funext fun i ↦ by simp), ↓reduceIte, mul_one]
  · intro j _ hne
    have hneq : permWeightIdx σ j ≠ idx := fun h ↦ hne (by
      rw [← h]; exact Subtype.ext (funext fun i ↦ by simp))
    simp only [Bσ, map_smul, permWeightSpace_basis_apply, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply, hneq, ↓reduceIte, mul_zero]
  · intro hnot
    have h0 : Bσ.repr v (permWeightIdx σ.symm idx) = 0 := by
      simpa [Finsupp.mem_support_iff] using hnot
    rw [h0, zero_smul, map_zero, map_zero, Finsupp.zero_apply]

private theorem sum_update_pair_eq (rv : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b) {c d : ℕ}
    (hcd : c + d = rv a + rv b) :
    ∑ j : Fin n, Function.update (Function.update rv a c) b d j = ∑ j : Fin n, rv j := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have h1 := Finset.add_sum_erase Finset.univ
    (Function.update (Function.update rv a c) b d) (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase (Finset.univ.erase a)
    (Function.update (Function.update rv a c) b d) hb
  have h3 := Finset.add_sum_erase Finset.univ rv (Finset.mem_univ a)
  have h4 := Finset.add_sum_erase (Finset.univ.erase a) rv hb
  have hrest : ∑ j ∈ (Finset.univ.erase a).erase b,
      Function.update (Function.update rv a c) b d j =
      ∑ j ∈ (Finset.univ.erase a).erase b, rv j := Finset.sum_congr rfl fun j hj ↦ by
    simp [Function.update_of_ne (Finset.mem_erase.mp hj).1,
      Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1]
  simp only [Function.update_self, Function.update_of_ne hab] at h1 h2; omega

private theorem pair_sum_eq_of_rest_eq {rv₁ rv₂ : Fin n → ℕ} {a b : Fin n} (hab : a ≠ b)
    (hsum : ∑ j, rv₁ j = ∑ j, rv₂ j) (hrest : ∀ i, i ≠ a → i ≠ b → rv₁ i = rv₂ i) :
    rv₁ a + rv₁ b = rv₂ a + rv₂ b := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have h1 := Finset.add_sum_erase Finset.univ rv₁ (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase (Finset.univ.erase a) rv₁ hb
  have h3 := Finset.add_sum_erase Finset.univ rv₂ (Finset.mem_univ a)
  have h4 := Finset.add_sum_erase (Finset.univ.erase a) rv₂ hb
  have heq : ∑ j ∈ (Finset.univ.erase a).erase b, rv₁ j =
      ∑ j ∈ (Finset.univ.erase a).erase b, rv₂ j := Finset.sum_congr rfl fun j hj ↦
    hrest j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1
  omega

/-- Matrix entry of `rMatrixOnWeight` in the canonical basis `weightSpaceBasis`. -/
theorem weightSpaceBasis_repr_rMatrixOnWeight (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ)
    {a b : Fin n} (hab : a ≠ b) (x : ℂ) (idx idx' : WeightIdx n r) :
    (weightSpaceBasis hq hμ r).repr
        (rMatrixOnWeight hq hμ r a b hab x (weightSpaceBasis hq hμ r idx)) idx' =
      if ∀ i : Fin n, i ≠ a → i ≠ b → idx'.1 i = idx.1 i then
        rMatrixEntry q (μ a) (μ b) x (idx.1 a) (idx.1 b) (idx'.1 a) (idx'.1 b)
      else 0 := by
  let B := weightSpaceBasis hq hμ r
  let updIdx (c : { c // c ∈ Finset.range (idx.1 a + idx.1 b + 1) }) : WeightIdx n r :=
    ⟨Function.update (Function.update idx.1 a c.1) b (idx.1 a + idx.1 b - c.1),
      (sum_update_pair_eq idx.1 hab
        (Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp c.2)))).trans idx.2⟩
  have hexp : rMatrixOnWeight hq hμ r a b hab x (B idx) =
      ∑ c ∈ (Finset.range (idx.1 a + idx.1 b + 1)).attach,
        rMatrixEntry q (μ a) (μ b) x (idx.1 a) (idx.1 b) c.1 (idx.1 a + idx.1 b - c.1) •
          B (updIdx c) := by
    apply Subtype.ext; rw [rMatrixOnWeight_basis_apply, Submodule.coe_sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [B, updIdx]
  change B.repr (rMatrixOnWeight hq hμ r a b hab x (B idx)) idx' = _
  rw [hexp, map_sum, Finset.sum_apply']
  split_ifs with hrest
  · have hpair := pair_sum_eq_of_rest_eq hab (idx'.2.trans idx.2.symm) hrest
    let c0 : { c // c ∈ Finset.range (idx.1 a + idx.1 b + 1) } :=
      ⟨idx'.1 a, Finset.mem_range.mpr (by omega)⟩
    rw [Finset.sum_eq_single c0]
    · have hidx_eq : updIdx c0 = idx' := by
        apply Subtype.ext; funext i; dsimp only [updIdx]
        by_cases hib : i = b
        · subst hib; simp [c0]; omega
        · by_cases hia : i = a
          · subst hia; simp [c0, hib]
          · simp [Function.update_of_ne hib, Function.update_of_ne hia, (hrest i hia hib).symm]
      have hb_eq : idx.1 a + idx.1 b - c0.1 = idx'.1 b := by dsimp [c0]; omega
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
        Finsupp.single_apply, hidx_eq, ↓reduceIte, mul_one, hb_eq, c0]
    · intro c _ hcne
      have hneq : updIdx c ≠ idx' := fun h ↦ by
        have ha := congrFun (congrArg Subtype.val h) a
        dsimp only [updIdx] at ha
        simp only [Function.update_of_ne hab, Function.update_self] at ha
        exact hcne (Subtype.ext ha)
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
        Finsupp.single_apply, hneq, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_attach _ c0) h
  · push Not at hrest; obtain ⟨i0, hia, hib, hne⟩ := hrest
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hneq : updIdx c ≠ idx' := fun h ↦ by
      have hi := congrFun (congrArg Subtype.val h) i0
      dsimp only [updIdx] at hi
      simp only [Function.update_of_ne hib, Function.update_of_ne hia] at hi
      exact hne hi.symm
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_apply, hneq, ↓reduceIte, mul_zero]

/-- Conjugation of `rMatrixOnWeight` by a site permutation `permWeightSpace`. -/
theorem permWeightSpace_conj_rMatrixOnWeight (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (r : ℕ)
    (σ : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) (x : ℂ) (v : WeightSpace q (μ ∘ σ) r) :
    permWeightSpace hq hμ r σ (rMatrixOnWeight hq (fun j ↦ hμ (σ j)) r a b hab x v) =
      rMatrixOnWeight hq hμ r (σ a) (σ b) (σ.injective.ne hab) x
        (permWeightSpace hq hμ r σ v) := by
  have hlin : (permWeightSpace hq hμ r σ).toLinearMap ∘ₗ
        rMatrixOnWeight hq (fun j ↦ hμ (σ j)) r a b hab x =
      rMatrixOnWeight hq hμ r (σ a) (σ b) (σ.injective.ne hab) x ∘ₗ
        (permWeightSpace hq hμ r σ).toLinearMap := by
    apply (weightSpaceBasis (μ := μ ∘ σ) hq (fun j ↦ hμ (σ j)) r).ext; intro idx
    apply (weightSpaceBasis hq hμ r).repr.injective; ext idx'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      weightSpaceBasis_repr_permWeightSpace, permWeightSpace_basis_apply,
      weightSpaceBasis_repr_rMatrixOnWeight, weightSpaceBasis_repr_rMatrixOnWeight]
    simp only [permWeightIdx_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    have hiff : (∀ i : Fin n, i ≠ a → i ≠ b → idx'.1 (σ i) = idx.1 i) ↔
        ∀ i : Fin n, i ≠ σ a → i ≠ σ b → idx'.1 i = idx.1 (σ.symm i) :=
      ⟨fun h i hia hib ↦ by
        simpa using h (σ.symm i) (fun heq ↦ hia (by rw [← heq, Equiv.apply_symm_apply]))
          (fun heq ↦ hib (by rw [← heq, Equiv.apply_symm_apply])),
       fun h i hia hib ↦ by simpa using h (σ i) (σ.injective.ne hia) (σ.injective.ne hib)⟩
    by_cases hc : ∀ i : Fin n, i ≠ σ a → i ≠ σ b → idx'.1 i = idx.1 (σ.symm i)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hc) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hc),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
  exact LinearMap.congr_fun hlin v

private def collapseIdx {n r : ℕ} (idx : WeightIdx n r) (m m' : Fin n) (hm : m ≠ m') :
    WeightIdx n r :=
  ⟨Function.update (Function.update idx.1 m (idx.1 m + idx.1 m')) m' 0,
    (sum_update_pair_eq idx.1 hm (Nat.add_zero _)).trans idx.2⟩

private noncomputable def adjOuterFactor (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ)
    (idxCol : WeightIdx n r) (m m' : Fin n) (t : Fin r → ℂ) (z : Fin n → ℂ)
    (g : WeightAssign idxCol) : ℂ :=
  (∏ i ∈ (Finset.univ.erase m).erase m', q ^ (idxCol.1 i * (idxCol.1 i - 1))) *
    (∏ j ∈ Finset.univ.filter (fun j ↦ g.1 j ≠ m), weightSiteFactor μ (g.1 j) (t j) z) *
    (∏ j ∈ Finset.univ.filter (fun j ↦ g.1 j = m),
      (∏ i' ∈ Finset.univ.filter (fun i' : Fin n ↦ i' < m), (1 - μ i' * (t j / z i'))) *
      (∏ i'' ∈ Finset.univ.filter (fun i'' : Fin n ↦ m' < i''), (μ i'' - t j / z i''))) *
    (∏ u : Fin r, ∏ v ∈ Finset.univ.filter (fun v : Fin r ↦ g.1 u < g.1 v),
      (1 - q ^ 2 * (t u / t v)) / (1 - t u / t v))

private theorem adjOuterFactor_swap (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (idxCol : WeightIdx n r)
    {m m' : Fin n} (hadj : m'.1 = m.1 + 1) (hm'0 : idxCol.1 m' = 0) (t : Fin r → ℂ)
    (z : Fin n → ℂ) (g : WeightAssign idxCol) :
    let σ := Equiv.swap m m'
    adjOuterFactor q (μ ∘ σ) idxCol m m' t (z ∘ σ) g = adjOuterFactor q μ idxCol m m' t z g := by
  intro σ
  have hgm' : ∀ j : Fin r, g.1 j ≠ m' := fun j h ↦ by
    have hc := g.2 m'; rw [hm'0] at hc
    exact (Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hc)) (Finset.mem_univ j) h
  have hlt_m : ∀ i : Fin n, i < m → i < m' ∧ i ≠ m ∧ i ≠ m' := fun i hi ↦
    ⟨Fin.lt_def.mpr (by omega), ne_of_lt hi, Fin.ne_of_lt (Fin.lt_def.mpr (by omega))⟩
  have hgt_m' : ∀ i : Fin n, m' < i → m < i ∧ i ≠ m ∧ i ≠ m' := fun i hi ↦
    ⟨Fin.lt_def.mpr (by omega), (Fin.ne_of_lt (Fin.lt_def.mpr (by omega))).symm, (ne_of_lt hi).symm⟩
  have hne_pair : ∀ i : Fin n, i ≠ m → i ≠ m' → i < m ∨ m' < i := fun i him him' ↦ by
    have h1 : i.1 ≠ m.1 := fun h ↦ him (Fin.ext h)
    have h2 : i.1 ≠ m'.1 := fun h ↦ him' (Fin.ext h)
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · exact Or.inl (Fin.lt_def.mpr hlt)
    · exact Or.inr (Fin.lt_def.mpr (by omega))
  have hsw_ne : ∀ i : Fin n, i ≠ m → i ≠ m' → σ i = i := fun i him him' ↦
    Equiv.swap_apply_of_ne_of_ne him him'
  have hwsf : ∀ i : Fin n, i ≠ m → i ≠ m' → ∀ u,
      weightSiteFactor (μ ∘ σ) i u (z ∘ σ) = weightSiteFactor μ i u z := fun i him him' u ↦ by
    simp only [weightSiteFactor_def, Function.comp_apply, hsw_ne i him him']
    rcases hne_pair i him him' with hlt | hgt
    · congr 1
      · congr 1; refine Finset.prod_congr rfl fun i' hi' ↦ ?_
        have hi'm : i' < m := lt_trans (Finset.mem_filter.mp hi').2 hlt
        rw [hsw_ne i' (hlt_m i' hi'm).2.1 (hlt_m i' hi'm).2.2]
      · have hmem : ∀ x : Fin n, i < x ↔ i < σ x := fun x ↦ by
          by_cases hxm : x = m
          · subst hxm; simp [σ, hlt, (hlt_m i hlt).1]
          · by_cases hxm' : x = m'
            · subst hxm'; simp [σ, hlt, (hlt_m i hlt).1]
            · simp [hsw_ne x hxm hxm']
        exact Finset.prod_bij (fun x _ ↦ σ x)
          (fun x hx ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (hmem x).mp (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ _ _ h ↦ σ.injective h)
          (fun y hy ↦ ⟨σ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hmem y).mp (Finset.mem_filter.mp hy).2⟩, Equiv.swap_apply_self ..⟩) (fun _ _ ↦ rfl)
    · congr 1
      · congr 1
        have hmem : ∀ x : Fin n, x < i ↔ σ x < i := fun x ↦ by
          by_cases hxm : x = m
          · subst hxm; simp [σ, hgt, (hgt_m' i hgt).1]
          · by_cases hxm' : x = m'
            · subst hxm'; simp [σ, hgt, (hgt_m' i hgt).1]
            · simp [hsw_ne x hxm hxm']
        exact Finset.prod_bij (fun x _ ↦ σ x)
          (fun x hx ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (hmem x).mp (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ _ _ h ↦ σ.injective h)
          (fun y hy ↦ ⟨σ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hmem y).mp (Finset.mem_filter.mp hy).2⟩, Equiv.swap_apply_self ..⟩) (fun _ _ ↦ rfl)
      · refine Finset.prod_congr rfl fun i'' hi'' ↦ ?_
        have hi''m' : m' < i'' := lt_trans hgt (Finset.mem_filter.mp hi'').2
        rw [hsw_ne i'' (hgt_m' i'' hi''m').2.1 (hgt_m' i'' hi''m').2.2]
  dsimp only [adjOuterFactor]
  congr 1; congr 1
  · congr 1
    exact Finset.prod_congr rfl fun j hj ↦ hwsf (g.1 j) (Finset.mem_filter.mp hj).2 (hgm' j) (t j)
  · refine Finset.prod_congr rfl fun j _ ↦ congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i' hi' ↦ by
        have hlt := (Finset.mem_filter.mp hi').2
        simp [Function.comp_apply, hsw_ne i' (hlt_m i' hlt).2.1 (hlt_m i' hlt).2.2])
      (Finset.prod_congr rfl fun i'' hi'' ↦ by
        have hgt := (Finset.mem_filter.mp hi'').2
        simp [Function.comp_apply, hsw_ne i'' (hgt_m' i'' hgt).2.1 (hgt_m' i'' hgt).2.2])

private theorem weightCoeffPart_adj_split (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ)
    {idx idxCol : WeightIdx n r} {m m' : Fin n} (hadj : m'.1 = m.1 + 1)
    (hcol : idxCol = collapseIdx idx m m' (Fin.ne_of_lt (Fin.lt_def.mpr (by omega))))
    (t : Fin r → ℂ) (z : Fin n → ℂ) :
    weightCoeffPart q μ idx t z =
      ∑ g : WeightAssign idxCol,
        adjOuterFactor q μ idxCol m m' t z g *
          let s := idxCol.1 m
          let eJ : Fin s ≃ { j : Fin r // g.1 j = m } :=
            (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact g.2 m)).symm
          weightCoeffPart q ![μ m, μ m']
            ⟨![idx.1 m, idx.1 m'], by
              have hne : m ≠ m' := Fin.ne_of_lt (Fin.lt_def.mpr (by omega))
              simp [Fin.sum_univ_two, s, hcol, collapseIdx, Function.update_of_ne hne]⟩
            (fun u : Fin s ↦ t (eJ u).1) ![z m, z m'] := by
  have hmm' : m < m' := Fin.lt_def.mpr (by omega)
  have hmne : m ≠ m' := Fin.ne_of_lt hmm'
  have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have hs_eq : idxCol.1 m = idx.1 m + idx.1 m' := by
    rw [hcol]; simp [collapseIdx, Function.update_of_ne hmne]
  have hm'0 : idxCol.1 m' = 0 := by rw [hcol]; simp [collapseIdx]
  have hrest_col : ∀ i, i ≠ m → i ≠ m' → idxCol.1 i = idx.1 i := fun i him him' ↦ by
    rw [hcol]; simp [collapseIdx, Function.update_of_ne him', Function.update_of_ne him]
  have hlt_iff : ∀ i : Fin n, i ≠ m → i ≠ m' → (i < m ↔ i < m') ∧ (m < i ↔ m' < i) :=
    fun i him him' ↦ by
      have h1 : i.1 ≠ m.1 := fun h ↦ him (Fin.ext h)
      have h2 : i.1 ≠ m'.1 := fun h ↦ him' (Fin.ext h)
      exact ⟨⟨fun h ↦ Fin.lt_def.mpr (by omega), fun h ↦ Fin.lt_def.mpr (by omega)⟩,
        ⟨fun h ↦ Fin.lt_def.mpr (by omega), fun h ↦ Fin.lt_def.mpr (by omega)⟩⟩
  let colOf : WeightAssign idx → WeightAssign idxCol := fun assign ↦
    ⟨fun j ↦ if assign.1 j = m' then m else assign.1 j, fun i ↦ by
      by_cases him : i = m
      · rw [him, hs_eq]
        have hu : Finset.univ.filter (fun j : Fin r ↦
            (if assign.1 j = m' then m else assign.1 j) = m) =
            Finset.univ.filter (fun j ↦ assign.1 j = m) ∪
              Finset.univ.filter (fun j ↦ assign.1 j = m') := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          by_cases h : assign.1 j = m' <;> simp [h]
        rw [hu, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
          hmne (h1.symm.trans h2)), assign.2 m, assign.2 m']
      · by_cases him' : i = m'
        · rw [him', hm'0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _; by_cases h : assign.1 j = m' <;> simp [h, hmne]
        · rw [hrest_col i him him', ← assign.2 i]; congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : assign.1 j = m'
          · simp [h, Ne.symm him, Ne.symm him']
          · simp [h]⟩
  rw [weightCoeffPart_def, Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := colOf) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  dsimp only
  set s := idxCol.1 m
  set eJ : Fin s ≃ { j : Fin r // g.1 j = m } :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact g.2 m)).symm
  let idx2 : WeightIdx 2 s := ⟨![idx.1 m, idx.1 m'], by simp [Fin.sum_univ_two, s, hs_eq]⟩
  let tJ : Fin s → ℂ := fun u ↦ t (eJ u).1
  have hgm' : ∀ j : Fin r, g.1 j ≠ m' := fun j h ↦ by
    have hc := g.2 m'; rw [hm'0] at hc
    exact (Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hc)) (Finset.mem_univ j) h
  rw [weightCoeffPart_def, ← mul_assoc, Finset.mul_sum]
  have hpre : (∏ i : Fin n, q ^ (idx.1 i * (idx.1 i - 1))) =
      (∏ i ∈ (Finset.univ.erase m).erase m', q ^ (idxCol.1 i * (idxCol.1 i - 1))) *
        (∏ i : Fin 2, q ^ (idx2.1 i * (idx2.1 i - 1))) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      ← Finset.mul_prod_erase (Finset.univ.erase m) _
        (Finset.mem_erase.mpr ⟨hmne.symm, Finset.mem_univ m'⟩),
      Fin.prod_univ_two]
    have hpr : ∏ i ∈ (Finset.univ.erase m).erase m', q ^ (idx.1 i * (idx.1 i - 1)) =
        ∏ i ∈ (Finset.univ.erase m).erase m', q ^ (idxCol.1 i * (idxCol.1 i - 1)) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [hrest_col i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          (Finset.mem_erase.mp hi).1]
    rw [hpr]; dsimp [idx2]; ring
  let embJ : Fin s ↪ Fin r := ⟨fun u ↦ (eJ u).1, fun _ _ h ↦ eJ.injective (Subtype.ext h)⟩
  let liftAssign : WeightAssign idx2 → WeightAssign idx := fun assign2 ↦
    ⟨fun j ↦ if hj : g.1 j = m then
        (if assign2.1 (eJ.symm ⟨j, hj⟩) = 0 then m else m') else g.1 j,
      fun i ↦ by
        by_cases him : i = m
        · rw [him]
          have hflt : Finset.univ.filter (fun j : Fin r ↦
              (if hj : g.1 j = m then (if assign2.1 (eJ.symm ⟨j, hj⟩) = 0 then m else m')
                else g.1 j) = m) =
              (Finset.univ.filter (fun u : Fin s ↦ assign2.1 u = 0)).map embJ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            by_cases hj : g.1 j = m
            · simp only [hj, ↓reduceDIte]
              refine ⟨fun h ↦ ⟨eJ.symm ⟨j, hj⟩, by by_contra h0; simp [h0, hmne.symm] at h,
                  by change (eJ (eJ.symm ⟨j, hj⟩)).1 = j; simp⟩,
                fun ⟨u, hu, hju⟩ ↦ by
                  have : eJ.symm ⟨j, hj⟩ = u := by
                    have hsub : (⟨j, hj⟩ : { j // g.1 j = m }) = eJ u := Subtype.ext hju.symm
                    rw [hsub, Equiv.symm_apply_apply]
                  simp [this, hu]⟩
            · simp only [hj, ↓reduceDIte, false_iff, not_exists]
              intro u ⟨_, hju⟩; exact hj (hju ▸ (eJ u).2)
          rw [hflt, Finset.card_map, assign2.2 0]; rfl
        · by_cases him' : i = m'
          · rw [him']
            have hflt : Finset.univ.filter (fun j : Fin r ↦
                (if hj : g.1 j = m then (if assign2.1 (eJ.symm ⟨j, hj⟩) = 0 then m else m')
                  else g.1 j) = m') =
                (Finset.univ.filter (fun u : Fin s ↦ assign2.1 u = 1)).map embJ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
              by_cases hj : g.1 j = m
              · simp only [hj, ↓reduceDIte]
                refine ⟨fun h ↦ ⟨eJ.symm ⟨j, hj⟩, ?_,
                    by change (eJ (eJ.symm ⟨j, hj⟩)).1 = j; simp⟩, fun ⟨u, hu, hju⟩ ↦ by
                  have : eJ.symm ⟨j, hj⟩ = u := by
                    have hsub : (⟨j, hj⟩ : { j // g.1 j = m }) = eJ u := Subtype.ext hju.symm
                    rw [hsub, Equiv.symm_apply_apply]
                  simp [this, hu]⟩
                rcases h01 (assign2.1 (eJ.symm ⟨j, hj⟩)) with h0 | h1
                · simp [h0, hmne] at h
                · exact h1
              · simp only [hj, ↓reduceDIte, hgm' j, false_iff, not_exists]
                intro u ⟨_, hju⟩; exact hj (hju ▸ (eJ u).2)
            rw [hflt, Finset.card_map, assign2.2 1]; rfl
          · rw [← hrest_col i him him', ← g.2 i]; congr 1; ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hj : g.1 j = m
            · simp only [hj, ↓reduceDIte, Ne.symm him, iff_false]
              split_ifs <;> [exact Ne.symm him; exact Ne.symm him']
            · simp [hj]⟩
  refine (Finset.sum_bij (fun assign2 _ ↦ liftAssign assign2) ?_ ?_ ?_ ?_).symm
  · intro assign2 _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (funext fun j ↦ ?_)⟩
    dsimp only [colOf, liftAssign]
    by_cases hj : g.1 j = m
    · simp only [hj, ↓reduceDIte]; split_ifs <;> simp_all
    · simp [hj, hgm' j]
  · intro a₁ _ a₂ _ heq
    apply Subtype.ext; funext u
    have h1 := congrFun (congrArg Subtype.val heq) (eJ u).1
    dsimp only [liftAssign] at h1
    have hsub : eJ.symm ⟨(eJ u).1, (eJ u).2⟩ = u := Equiv.symm_apply_apply eJ u
    simp only [(eJ u).2, ↓reduceDIte, hsub] at h1
    rcases h01 (a₁.1 u) with h1v | h1v <;> rcases h01 (a₂.1 u) with h2v | h2v <;>
      simp [h1v, h2v, hmne, hmne.symm] at h1 ⊢
  · intro assign hmem
    have hval : ∀ j : Fin r, (if assign.1 j = m' then m else assign.1 j) = g.1 j :=
      fun j ↦ congrFun (congrArg Subtype.val (Finset.mem_filter.mp hmem).2) j
    let a2 : WeightAssign idx2 :=
      ⟨fun u ↦ if assign.1 (eJ u).1 = m then 0 else 1, fun c ↦ by
        fin_cases c
        · dsimp only [idx2]
          refine (Finset.card_bij (fun u _ ↦ (eJ u).1)
            (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (Finset.mem_filter.mp hu).2; by_contra h; simp [h] at this⟩)
            (fun _ _ _ _ h ↦ eJ.injective (Subtype.ext h))
            (fun j hj ↦ by
              have hjm : assign.1 j = m := (Finset.mem_filter.mp hj).2
              have hgm : g.1 j = m := by rw [← hval j]; simp [hjm, hmne]
              exact ⟨eJ.symm ⟨j, hgm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hjm]⟩,
                by simp⟩)).trans (assign.2 m)
        · dsimp only [idx2]
          refine (Finset.card_bij (fun u _ ↦ (eJ u).1)
            (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have h1 := (Finset.mem_filter.mp hu).2
              have hnm : assign.1 (eJ u).1 ≠ m := fun hm0 ↦ by simp [hm0] at h1
              have hv := hval (eJ u).1; rw [(eJ u).2] at hv
              by_contra hnm'; simp [hnm', hnm] at hv⟩)
            (fun _ _ _ _ h ↦ eJ.injective (Subtype.ext h))
            (fun j hj ↦ by
              have hjm' : assign.1 j = m' := (Finset.mem_filter.mp hj).2
              have hgm : g.1 j = m := by rw [← hval j]; simp [hjm']
              exact ⟨eJ.symm ⟨j, hgm⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hjm', hmne.symm]⟩,
                by simp⟩)).trans (assign.2 m')⟩
    refine ⟨a2, Finset.mem_univ _, Subtype.ext (funext fun j ↦ ?_)⟩
    dsimp only [liftAssign, a2]
    by_cases hj : g.1 j = m
    · simp only [hj, ↓reduceDIte, Equiv.apply_symm_apply]
      have hv := hval j; rw [hj] at hv
      by_cases hjm' : assign.1 j = m'
      · simp [hjm', hmne.symm]
      · simp only [hjm', ↓reduceIte] at hv; simp [hv]
    · simp only [hj, ↓reduceDIte]
      have hv := hval j
      by_cases hjm' : assign.1 j = m'
      · simp [hjm'] at hv; exact absurd hv.symm hj
      · simpa [hjm'] using hv.symm
  · intro assign2 _
    set assign := liftAssign assign2
    have hsf : (∏ j : Fin r, weightSiteFactor μ (assign.1 j) (t j) z) =
        (∏ j ∈ Finset.univ.filter (fun j ↦ g.1 j ≠ m), weightSiteFactor μ (g.1 j) (t j) z) *
        (∏ j ∈ Finset.univ.filter (fun j ↦ g.1 j = m),
          (∏ i' ∈ Finset.univ.filter (fun i' : Fin n ↦ i' < m), (1 - μ i' * (t j / z i'))) *
          (∏ i'' ∈ Finset.univ.filter (fun i'' : Fin n ↦ m' < i''), (μ i'' - t j / z i''))) *
        (∏ u : Fin s, weightSiteFactor ![μ m, μ m'] (assign2.1 u) (tJ u) ![z m, z m']) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin r ↦ g.1 j ≠ m),
        show Finset.univ.filter (fun j : Fin r ↦ ¬ g.1 j ≠ m) =
          Finset.univ.filter (fun j ↦ g.1 j = m) by ext j; simp, mul_assoc]
      refine congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun j hj ↦ by simp [assign, liftAssign, (Finset.mem_filter.mp hj).2])
        ?_
      rw [← Finset.prod_attach (Finset.univ.filter (fun j ↦ g.1 j = m)),
        ← Finset.prod_attach (Finset.univ.filter (fun j ↦ g.1 j = m))]
      have hpa : ∀ F : { j : Fin r // g.1 j = m } → ℂ,
          (∏ x ∈ (Finset.univ.filter (fun j ↦ g.1 j = m)).attach,
            F ⟨x.1, (Finset.mem_filter.mp x.2).2⟩) = ∏ u : Fin s, F (eJ u) := fun F ↦ by
        refine (Finset.prod_bij (fun u _ ↦ ⟨(eJ u).1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (eJ u).2⟩⟩) (fun _ _ ↦ Finset.mem_attach _ _)
          (fun _ _ _ _ h ↦ eJ.injective (Subtype.ext (congrArg (fun x ↦ x.1) h)))
          (fun x _ ↦ ⟨eJ.symm ⟨x.1, (Finset.mem_filter.mp x.2).2⟩, Finset.mem_univ _,
            Subtype.ext (by simp)⟩) (fun _ _ ↦ rfl)).symm
      rw [hpa (fun x ↦ weightSiteFactor μ (assign.1 x.1) (t x.1) z),
        hpa (fun x ↦ (∏ i' ∈ Finset.univ.filter (fun i' : Fin n ↦ i' < m),
            (1 - μ i' * (t x.1 / z i'))) *
          (∏ i'' ∈ Finset.univ.filter (fun i'' : Fin n ↦ m' < i''), (μ i'' - t x.1 / z i''))),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      have hsub : eJ.symm ⟨(eJ u).1, (eJ u).2⟩ = u := Equiv.symm_apply_apply eJ u
      have hflt_m_gt : Finset.univ.filter (fun i'' : Fin n ↦ m < i'') =
          insert m' (Finset.univ.filter (fun i'' : Fin n ↦ m' < i'')) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, Fin.ext_iff]; omega
      have hflt_m'_lt : Finset.univ.filter (fun i' : Fin n ↦ i' < m') =
          insert m (Finset.univ.filter (fun i' : Fin n ↦ i' < m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, Fin.ext_iff]; omega
      have hm'_not : m' ∉ Finset.univ.filter (fun i'' : Fin n ↦ m' < i'') := by simp
      have hm_not : m ∉ Finset.univ.filter (fun i' : Fin n ↦ i' < m) := by simp
      dsimp only [assign, liftAssign, tJ]
      simp only [(eJ u).2, ↓reduceDIte, hsub]
      rcases h01 (assign2.1 u) with h2v | h2v
      · rw [h2v, weightSiteFactor_def, weightSiteFactor_def]
        simp only [↓reduceIte, hflt_m_gt, Finset.prod_insert hm'_not,
          show Finset.univ.filter (fun i' : Fin 2 ↦ i' < 0) = ∅ by decide,
          show Finset.univ.filter (fun i'' : Fin 2 ↦ (0 : Fin 2) < i'') = {1} by decide,
          Finset.prod_empty, Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_one]; ring
      · rw [h2v, weightSiteFactor_def, weightSiteFactor_def]
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hflt_m'_lt,
          Finset.prod_insert hm_not,
          show Finset.univ.filter (fun i' : Fin 2 ↦ i' < (1 : Fin 2)) = {0} by decide,
          show Finset.univ.filter (fun i'' : Fin 2 ↦ (1 : Fin 2) < i'') = ∅ by decide,
          Finset.prod_empty, Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_one]; ring
    have hpair : (∏ u : Fin r, ∏ v ∈ Finset.univ.filter (fun v ↦ assign.1 u < assign.1 v),
          (1 - q ^ 2 * (t u / t v)) / (1 - t u / t v)) =
        (∏ u : Fin r, ∏ v ∈ Finset.univ.filter (fun v ↦ g.1 u < g.1 v),
          (1 - q ^ 2 * (t u / t v)) / (1 - t u / t v)) *
        (∏ a : Fin s, ∏ b ∈ Finset.univ.filter (fun b : Fin s ↦ assign2.1 a < assign2.1 b),
          (1 - q ^ 2 * (tJ a / tJ b)) / (1 - tJ a / tJ b)) := by
      have hdisj : ∀ u : Fin r, Disjoint (Finset.univ.filter (fun v ↦ g.1 u < g.1 v))
          (Finset.univ.filter (fun v ↦ g.1 u = m ∧ g.1 v = m ∧ assign.1 u < assign.1 v)) :=
        fun u ↦ Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by
          rw [h2.1, h2.2.1] at h1; exact lt_irrefl _ h1
      have hunion : ∀ u : Fin r, Finset.univ.filter (fun v ↦ assign.1 u < assign.1 v) =
          Finset.univ.filter (fun v ↦ g.1 u < g.1 v) ∪
            Finset.univ.filter (fun v ↦ g.1 u = m ∧ g.1 v = m ∧ assign.1 u < assign.1 v) :=
        fun u ↦ by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          by_cases hu : g.1 u = m <;> by_cases hv : g.1 v = m
          · simp [hu, hv]
          · dsimp only [assign, liftAssign]
            simp only [hu, hv, ↓reduceDIte, false_and, and_false, or_false]
            split_ifs
            · rfl
            · exact (hlt_iff (g.1 v) hv (hgm' v)).2.symm
          · dsimp only [assign, liftAssign]
            simp only [hu, hv, ↓reduceDIte, false_and, or_false]
            split_ifs
            · rfl
            · exact (hlt_iff (g.1 u) hu (hgm' u)).1.symm
          · dsimp only [assign, liftAssign]; simp [hu, hv]
      simp_rw [hunion, Finset.prod_union (hdisj _), Finset.prod_mul_distrib]; congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : Fin r ↦ g.1 u = m)]
      have h1 : (∏ u ∈ Finset.univ.filter (fun u : Fin r ↦ g.1 u ≠ m),
          ∏ v ∈ Finset.univ.filter (fun v ↦ g.1 u = m ∧ g.1 v = m ∧ assign.1 u < assign.1 v),
            (1 - q ^ 2 * (t u / t v)) / (1 - t u / t v)) = 1 :=
        Finset.prod_eq_one fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
      rw [h1, mul_one]; symm
      refine Finset.prod_bij (fun a _ ↦ (eJ a).1)
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eJ a).2⟩)
        (fun _ _ _ _ h ↦ eJ.injective (Subtype.ext h))
        (fun u hu ↦ ⟨eJ.symm ⟨u, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, by simp⟩)
        (fun a _ ↦ ?_)
      refine Finset.prod_bij (fun b _ ↦ (eJ b).1)
        (fun b hb ↦ by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eJ a).2, (eJ b).2, ?_⟩
          have hlt2 := (Finset.mem_filter.mp hb).2
          have hsa : eJ.symm ⟨(eJ a).1, (eJ a).2⟩ = a := Equiv.symm_apply_apply eJ a
          have hsb : eJ.symm ⟨(eJ b).1, (eJ b).2⟩ = b := Equiv.symm_apply_apply eJ b
          dsimp only [assign, liftAssign]; simp only [(eJ a).2, (eJ b).2, ↓reduceDIte, hsa, hsb]
          rcases h01 (assign2.1 a) with ha | ha <;> rcases h01 (assign2.1 b) with hb' | hb' <;>
            simp_all)
        (fun _ _ _ _ h ↦ eJ.injective (Subtype.ext h))
        (fun v hv ↦ by
          obtain ⟨_, hgv, hlt⟩ := (Finset.mem_filter.mp hv).2
          refine ⟨eJ.symm ⟨v, hgv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          have hsa : eJ.symm ⟨(eJ a).1, (eJ a).2⟩ = a := Equiv.symm_apply_apply eJ a
          dsimp only [assign, liftAssign] at hlt
          simp only [(eJ a).2, hgv, ↓reduceDIte, hsa] at hlt
          rcases h01 (assign2.1 a) with ha | ha <;>
            rcases h01 (assign2.1 (eJ.symm ⟨v, hgv⟩)) with hb' | hb'
          · simp [ha, hb'] at hlt
          · rw [ha, hb']; decide
          · rw [ha, hb'] at hlt
            simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hlt
            exact absurd hlt (not_lt_of_gt hmm')
          · simp [ha, hb'] at hlt)
        (fun _ _ ↦ rfl)
    dsimp only [adjOuterFactor]; rw [hpre, hsf, hpair]; ring

/-- Adjacent `n`-site `R`-matrix intertwining of the weight function `weightVec`. -/
theorem rMatrixOnWeight_adj_weightVec (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) {z : Fin n → ℂ}
    (hz : ∀ j, z j ≠ 0) {t : Fin r → ℂ} (ht0 : ∀ j, t j ≠ 0) (hinj : Function.Injective t)
    (m : Fin n) (hm : m.1 + 1 < n)
    (hd : rMatrixDenom q (μ m) (μ ⟨m.1 + 1, hm⟩) (z m / z ⟨m.1 + 1, hm⟩) r ≠ 0) :
    let m' : Fin n := ⟨m.1 + 1, hm⟩
    let σ : Equiv.Perm (Fin n) := Equiv.swap m m'
    rMatrixOnWeight hq hμ r m m' (Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self m.1)))
        (z m / z m') (weightVec q μ t z) =
      permWeightSpace hq hμ r σ (weightVec q (μ ∘ σ) t (z ∘ σ)) := by
  intro m' σ
  have hadj : m'.1 = m.1 + 1 := rfl
  have hne : m ≠ m' := Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self m.1))
  apply (weightSpaceBasis hq hμ r).repr.injective; ext idx
  rw [weightSpaceBasis_repr_permWeightSpace,
    weightSpaceBasis_repr_weightVec (μ := μ ∘ σ) hq (fun j ↦ hμ (σ j)), Equiv.symm_swap]
  have hvec : weightVec q μ t z =
      ∑ j : WeightIdx n r, weightCoeffPart q μ j t z • weightSpaceBasis hq hμ r j := by
    rw [weightVec_def]; exact Finset.sum_congr rfl fun j _ ↦ by congr 1; apply Subtype.ext; simp
  rw [hvec, map_sum, map_sum, Finset.sum_apply']
  simp_rw [map_smul, Finsupp.smul_apply, smul_eq_mul, weightSpaceBasis_repr_rMatrixOnWeight]
  set s := idx.1 m + idx.1 m'
  set idxCol := collapseIdx idx m m' hne
  have hs_le : s ≤ r := by
    have hm'_mem : m' ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m'⟩
    have h1 := Finset.add_sum_erase Finset.univ idx.1 (Finset.mem_univ m)
    have h2 := Finset.add_sum_erase (Finset.univ.erase m) idx.1 hm'_mem
    have h3 := idx.2; omega
  have hcol_sw : idxCol = collapseIdx (permWeightIdx σ idx) m m' hne := by
    apply Subtype.ext; funext i; dsimp only [idxCol, collapseIdx]
    by_cases him' : i = m'
    · subst him'; simp
    · by_cases him : i = m
      · subst him; simp [Function.update_of_ne him', σ, add_comm]
      · simp [Function.update_of_ne him', Function.update_of_ne him, σ,
          Equiv.swap_apply_of_ne_of_ne him him']
  have hlhs_eq : (∑ j : WeightIdx n r, weightCoeffPart q μ j t z *
        if ∀ i : Fin n, i ≠ m → i ≠ m' → idx.1 i = j.1 i then
          rMatrixEntry q (μ m) (μ m') (z m / z m') (j.1 m) (j.1 m') (idx.1 m) (idx.1 m')
        else 0) =
      ∑ a ∈ (Finset.range (s + 1)).attach,
        weightCoeffPart q μ ⟨Function.update (Function.update idx.1 m a.1) m' (s - a.1),
            (sum_update_pair_eq idx.1 hne
              (Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp a.2)))).trans idx.2⟩ t z *
          rMatrixEntry q (μ m) (μ m') (z m / z m') a.1 (s - a.1) (idx.1 m) (idx.1 m') := by
    have hneg0 : ∑ j ∈ Finset.univ.filter (fun j : WeightIdx n r ↦
        ¬ ∀ i : Fin n, i ≠ m → i ≠ m' → idx.1 i = j.1 i),
        weightCoeffPart q μ j t z *
          (if ∀ i : Fin n, i ≠ m → i ≠ m' → idx.1 i = j.1 i then
            rMatrixEntry q (μ m) (μ m') (z m / z m') (j.1 m) (j.1 m') (idx.1 m) (idx.1 m')
          else 0) = 0 := Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : WeightIdx n r ↦ ∀ i : Fin n, i ≠ m → i ≠ m' → idx.1 i = j.1 i), hneg0, add_zero]
    refine (Finset.sum_bij (fun a _ ↦
        (⟨Function.update (Function.update idx.1 m a.1) m' (s - a.1),
          (sum_update_pair_eq idx.1 hne
            (Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp a.2)))).trans idx.2⟩ :
          WeightIdx n r))
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i him him' ↦ by
        simp [Function.update_of_ne him', Function.update_of_ne him]⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext (by
        have hm1 := congrFun (congrArg Subtype.val heq) m
        simpa [Function.update_of_ne hne] using hm1))
      (fun j hj ↦ by
        have hrest := (Finset.mem_filter.mp hj).2
        have hsumj : j.1 m + j.1 m' = s :=
          pair_sum_eq_of_rest_eq hne (j.2.trans idx.2.symm) fun i him him' ↦ (hrest i him him').symm
        refine ⟨⟨j.1 m, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _,
          Subtype.ext (funext fun i ↦ ?_)⟩
        by_cases him' : i = m'
        · subst him'; simp; omega
        · by_cases him : i = m
          · subst him; simp [him']
          · simp [Function.update_of_ne him', Function.update_of_ne him, hrest i him him'])
      (fun a _ ↦ by
        have hok : ∀ i : Fin n, i ≠ m → i ≠ m' →
            idx.1 i = Function.update (Function.update idx.1 m a.1) m' (s - a.1) i :=
          fun i him him' ↦ by simp [Function.update_of_ne him', Function.update_of_ne him]
        simp only [Function.update_of_ne hne, Function.update_self]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hok h])).symm
  rw [hlhs_eq, weightCoeffPart_adj_split q (μ ∘ σ) hadj hcol_sw t (z ∘ σ)]
  have hcol_a : ∀ a : { a // a ∈ Finset.range (s + 1) },
      idxCol = collapseIdx ⟨Function.update (Function.update idx.1 m a.1) m' (s - a.1),
        (sum_update_pair_eq idx.1 hne
          (Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp a.2)))).trans idx.2⟩
        m m' hne := by
    intro a; apply Subtype.ext; funext i; dsimp only [idxCol, collapseIdx]
    have ha_s : a.1 + (s - a.1) = s := Nat.add_sub_of_le
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp a.2))
    by_cases him' : i = m'
    · subst him'; simp
    · by_cases him : i = m
      · subst him; simp [Function.update_of_ne hne, ha_s, s]
      · simp [Function.update_of_ne him', Function.update_of_ne him]
  have hs_col : idxCol.1 m = s := by simp [idxCol, collapseIdx, Function.update_of_ne hne, s]
  have hstep : ∀ a : { a // a ∈ Finset.range (s + 1) },
      weightCoeffPart q μ ⟨Function.update (Function.update idx.1 m a.1) m' (s - a.1),
          (sum_update_pair_eq idx.1 hne
            (Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp a.2)))).trans idx.2⟩ t z *
        rMatrixEntry q (μ m) (μ m') (z m / z m') a.1 (s - a.1) (idx.1 m) (idx.1 m') =
      ∑ g : WeightAssign idxCol, adjOuterFactor q μ idxCol m m' t z g *
        (let eJ : Fin (idxCol.1 m) ≃ { j : Fin r // g.1 j = m } :=
           (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact g.2 m)).symm
         weightCoeffPart q ![μ m, μ m']
           ⟨![a.1, s - a.1], by
             rw [Fin.sum_univ_two, hs_col]
             exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp a.2))⟩
           (fun u : Fin (idxCol.1 m) ↦ t (eJ u).1) ![z m, z m'] *
         rMatrixEntry q (μ m) (μ m') (z m / z m') a.1 (s - a.1) (idx.1 m) (idx.1 m')) := by
    intro a
    rw [weightCoeffPart_adj_split q μ hadj (hcol_a a) t z, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [Function.update_of_ne hne, Function.update_self, mul_assoc]
  rw [Finset.sum_congr rfl (fun a _ ↦ hstep a), Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Finset.mul_sum, adjOuterFactor_swap q μ idxCol hadj (by simp [idxCol, collapseIdx]) t z g]
  congr 1
  set eJ : Fin (idxCol.1 m) ≃ { j : Fin r // g.1 j = m } :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact g.2 m)).symm
  let tJ : Fin (idxCol.1 m) → ℂ := fun u ↦ t (eJ u).1
  have htJ0 : ∀ u, tJ u ≠ 0 := fun u ↦ ht0 (eJ u).1
  have htJinj : Function.Injective tJ := fun _ _ h ↦ eJ.injective (Subtype.ext (hinj h))
  have hds : rMatrixDenom q (μ m) (μ m') (z m / z m') (idxCol.1 m) ≠ 0 :=
    rMatrixDenom_ne_zero_of_le (by omega) hd
  have hpair := congrArg (fun v ↦ (vermaPairBasis hq (hμ m) (hμ m')).repr v (idx.1 m, idx.1 m'))
    (rMatrix_weightVecPair hq (hμ m) (hμ m') (hz m) (hz m') htJ0 htJinj hds)
  have hlhs_pair : (vermaPairBasis hq (hμ m) (hμ m')).repr
        (rMatrix hq (hμ m) (hμ m') (z m / z m') (weightVecPair q (μ m) (μ m') tJ (z m) (z m')))
        (idx.1 m, idx.1 m') =
      ∑ a ∈ (Finset.range (s + 1)).attach,
        weightCoeffPart q ![μ m, μ m']
          ⟨![a.1, s - a.1], by
            rw [Fin.sum_univ_two, hs_col]
            exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp a.2))⟩
          tJ ![z m, z m'] *
        rMatrixEntry q (μ m) (μ m') (z m / z m') a.1 (s - a.1) (idx.1 m) (idx.1 m') := by
    rw [weightVecPair_def, map_sum, map_sum, Finset.sum_apply']
    refine (Finset.sum_bij (fun (a : { a // a ∈ Finset.range (s + 1) }) _ ↦
        (⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩ : Fin (idxCol.1 m + 1)))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (congrArg Fin.val h))
      (fun a _ ↦ ⟨⟨a.1, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, rfl⟩)
      (fun a _ ↦ ?_)).symm
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, vermaPairBasis_repr_rMatrix, hs_col]
  have hrhs_pair : (vermaPairBasis hq (hμ m) (hμ m')).repr
        (TensorProduct.comm ℂ (VermaModule q (μ m')) (VermaModule q (μ m))
          (weightVecPair q (μ m') (μ m) tJ (z m') (z m))) (idx.1 m, idx.1 m') =
      weightCoeffPart q ![μ m', μ m]
        ⟨![idx.1 m', idx.1 m], by simp [Fin.sum_univ_two, hs_col, s]; omega⟩ tJ ![z m', z m] := by
    rw [weightVecPair_def, map_sum, map_sum, Finset.sum_apply']
    let b0 : Fin (idxCol.1 m + 1) := ⟨idx.1 m', by omega⟩
    rw [Finset.sum_eq_single b0]
    · have hsub : idxCol.1 m - b0.1 = idx.1 m := by dsimp [b0]; omega
      simp only [map_smul, TensorProduct.comm_tmul, Finsupp.smul_apply, smul_eq_mul,
        ← vermaPairBasis_apply hq (hμ m) (hμ m'), Module.Basis.repr_self, Finsupp.single_apply,
        hsub, b0, ↓reduceIte, mul_one]
    · intro b _ hbne
      have hneq : (idxCol.1 m - b.1, b.1) ≠ (idx.1 m, idx.1 m') := fun h ↦
        hbne (Fin.ext (congrArg Prod.snd h))
      simp only [map_smul, TensorProduct.comm_tmul, Finsupp.smul_apply, smul_eq_mul,
        ← vermaPairBasis_apply hq (hμ m) (hμ m'), Module.Basis.repr_self, Finsupp.single_apply,
        hneq, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ b0) h
  rw [hlhs_pair, hrhs_pair] at hpair
  refine hpair.trans ?_
  have hμ_sw : ![(μ ∘ σ) m, (μ ∘ σ) m'] = ![μ m', μ m] := by ext i; fin_cases i <;> simp [σ]
  have hz_sw : ![(z ∘ σ) m, (z ∘ σ) m'] = ![z m', z m] := by ext i; fin_cases i <;> simp [σ]
  have hm_sw : ![(permWeightIdx σ idx).1 m, (permWeightIdx σ idx).1 m'] = ![idx.1 m', idx.1 m] := by
    ext i; fin_cases i <;> simp [σ]
  simp only [hμ_sw, hz_sw, hm_sw, tJ, eJ]

end PermAndIntertwining

end

end Papers.arxiv_2609_17742
