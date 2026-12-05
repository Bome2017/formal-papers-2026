module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Yuan Li, "Quantum bootstrap product
   codes", arXiv:2601.22363 (v1), https://arxiv.org/abs/2601.22363. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22363.FractonAdaptedBasis

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Logical Dimension and Check Ranks of `(p, p - 1, 0)` Fracton QBP Codes

Formalizes the exact check ranks and logical dimension `k = p * (L ^ (p - 1) - (L - 1) ^ (p - 1))`
of `(p, p - 1, 0)` fracton QBP codes built from `p` copies of `rep1DCode L`
(`arXiv:2601.22363v1`, `QBP20260129.tex:182, 265`) under standard Lean axioms:

1. Constructs the explicit logical representative complement `hRepGlobal` / `hRepSubspace` of
   dimension `p * (L ^ (p - 1) - (L - 1) ^ (p - 1))`;
2. Proves the direct-sum splitting `zNormalizerCode = zStabilizerCode ⊔ hRepSubspace` with
   `Disjoint` summands and exact `logicalDim = p * (L ^ (p - 1) - (L - 1) ^ (p - 1))`;
3. Computes exact boundary ranks `rank hX = (L - 1) ^ p + p * (L - 1) ^ (p - 1)` and
   `rank hZ = p * L ^ (p - 1) * (L - 1) - (L - 1) ^ p`.

## Main declarations

* `Papers.arxiv_2601_22363.hRepGlobal`, `hRepSubspace`, `finrank_hRepGlobal`,
  `finrank_hRepSubspace`.
* `Papers.arxiv_2601_22363.ker_qbpBoundary1_eq_imD2_sup_hRepGlobal`, `disjoint_imD2_hRepGlobal`,
  `zNormalizerCode_eq_zStabilizerCode_sup_hRep`, `disjoint_zStabilizerCode_hRepSubspace`,
  `fractonQBPCode_logicalDim`.
* `Papers.arxiv_2601_22363.finrank_range_qbpBoundary1_rep1D`, `rank_hX_fractonQBPCode`,
  `finrank_iSup_fractonBranch_rep1D`, `rank_hZ_fractonQBPCode`.

## Source correspondence

* `QBP20260129.tex:182, 265`: exact logical dimension `k = p(L^(p-1) - (L-1)^(p-1))` and check
  ranks for `(p, p - 1, 0)` QBP codes built from `C^{1D}`.
-/

public section

namespace Papers.arxiv_2601_22363

open Finset Module QuantumCoding

/-! ### 1. Logical Representative Subspace `H_rep(m)` and Exact Dimension -/

section LogicalComplement

private abbrev hRepIdx (p L : ℕ) (m : Fin p → Fin L) : Type :=
  {jb : Fin p × (Fin p → Fin L) // jb.2 jb.1 = m jb.1 ∧ ∃ i ≠ jb.1, jb.2 i = m i}

/-- Explicit logical representative complement `H_rep(m)` inside `tpChainGroup (p - 1)`. -/
noncomputable def hRepGlobal (p L : ℕ) [NeZero L] (m : Fin p → Fin L) (hp : 2 ≤ p) :
    Submodule (ZMod 2)
      (tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)) :=
  Submodule.span (ZMod 2)
    (Set.range fun jb : hRepIdx p L m ↦ adaptedEBasis L m hp jb.1)

/-- Definitional unfolding of `hRepGlobal`. -/
theorem hRepGlobal_def (p L : ℕ) [NeZero L] (m : Fin p → Fin L) (hp : 2 ≤ p) :
    hRepGlobal p L m hp =
      Submodule.span (ZMod 2)
        (Set.range fun jb :
            {jb : Fin p × (Fin p → Fin L) // jb.2 jb.1 = m jb.1 ∧ ∃ i ≠ jb.1, jb.2 i = m i} ↦
          adaptedEBasis L m hp jb.1) :=
  (rfl)

/-- Explicit logical representative complement `H_rep(m)` in `TPBasisIdx ... (p - 1) → ZMod 2`. -/
noncomputable def hRepSubspace (p L : ℕ) [NeZero L] (m : Fin p → Fin L) (hp : 2 ≤ p) :
    TauCeti.LinearCode (ZMod 2)
      (TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)) :=
  (hRepGlobal p L m hp).map
    (tpChainGroupEquiv (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)).toLinearMap

/-- Definitional unfolding of `hRepSubspace`. -/
theorem hRepSubspace_def (p L : ℕ) [NeZero L] (m : Fin p → Fin L) (hp : 2 ≤ p) :
    hRepSubspace p L m hp =
      (hRepGlobal p L m hp).map
        (tpChainGroupEquiv (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)).toLinearMap :=
  (rfl)

/-- Characterization of membership in `hRepGlobal p L m hp` via `adaptedEBasis` coordinates. -/
theorem mem_hRepGlobal_iff {p L : ℕ} [NeZero L] (m : Fin p → Fin L) (hp : 2 ≤ p)
    (v : tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)) :
    v ∈ hRepGlobal p L m hp ↔
      ∀ j b, ¬ (b j = m j ∧ ∃ i ≠ j, b i = m i) →
        (adaptedEBasis L m hp).repr v (j, b) = 0 := by
  classical
  have hs : hRepGlobal p L m hp =
      Submodule.span (ZMod 2) ((adaptedEBasis L m hp) ''
        {jb : Fin p × (Fin p → Fin L) | jb.2 jb.1 = m jb.1 ∧ ∃ i ≠ jb.1, jb.2 i = m i}) := by
    rw [hRepGlobal]
    congr 1; ext y
    simp only [Set.mem_range, Subtype.exists, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, h, hy⟩ ↦ ⟨x, h, hy⟩, fun ⟨x, h, hy⟩ ↦ ⟨x, h, hy⟩⟩
  rw [hs, Basis.mem_span_image (adaptedEBasis L m hp)]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, ne_eq,
    Set.mem_ofPred_eq, Prod.forall]
  constructor
  · intro h j b hnot
    by_contra hnz
    exact hnot (h j b hnz)
  · intro h j b hnz
    by_contra hnot
    exact hnz (h j b hnot)

private lemma card_fun_avoid_eq {α : Type*} [Fintype α] [DecidableEq α] {L : ℕ}
    (m : α → Fin L) :
    Fintype.card {f : α → Fin L // ∀ i, f i ≠ m i} = (L - 1) ^ Fintype.card α := by
  classical
  let e : {f : α → Fin L // ∀ i, f i ≠ m i} ≃ Π i : α, {u : Fin L // u ≠ m i} :=
    { toFun := fun f i ↦ ⟨f.1 i, f.2 i⟩
      invFun := fun g ↦ ⟨fun i ↦ (g i).1, fun i ↦ (g i).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  have hterm : ∀ i : α, Fintype.card {u : Fin L // u ≠ m i} = L - 1 := fun i ↦ by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have : Fintype.card {u : Fin L // u = m i} = 1 := by rw [Fintype.card_subtype_eq]
    rw [this]
  simp_rw [hterm, Finset.prod_const, Finset.card_univ]

private lemma card_fun_fix_eq {p L : ℕ} (m : Fin p → Fin L) (j : Fin p) :
    Fintype.card {b : Fin p → Fin L // b j = m j} = L ^ (p - 1) := by
  classical
  let e : {b : Fin p → Fin L // b j = m j} ≃ (↑(Finset.univ.erase j) → Fin L) :=
    { toFun := fun b i ↦ b.1 i.1
      invFun := fun f ↦
        ⟨fun i ↦ if hi : i = j then m j
          else f ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩, by simp⟩
      left_inv := fun b ↦ Subtype.ext (funext fun i ↦ by
        by_cases hi : i = j
        · subst hi; simp [b.2]
        · simp [hi])
      right_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        simp [hij] }
  rw [Fintype.card_congr e, Fintype.card_pi]
  simp [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j)]

private lemma card_fun_fix_avoid_eq {p L : ℕ} (m : Fin p → Fin L) (j : Fin p) :
    Fintype.card {b : Fin p → Fin L // b j = m j ∧ ∀ i ≠ j, b i ≠ m i} = (L - 1) ^ (p - 1) := by
  classical
  let e : {b : Fin p → Fin L // b j = m j ∧ ∀ i ≠ j, b i ≠ m i} ≃
      {f : ↑(Finset.univ.erase j) → Fin L // ∀ i, f i ≠ m i.1} :=
    { toFun := fun b ↦ ⟨fun i ↦ b.1 i.1, fun i ↦ b.2.2 i.1 (Finset.ne_of_mem_erase i.2)⟩
      invFun := fun f ↦
        ⟨fun i ↦ if hi : i = j then m j else
            f.1 ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩,
          by simp,
          fun i hi ↦ by simpa [hi] using f.2 ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩⟩
      left_inv := fun b ↦ Subtype.ext (funext fun i ↦ by
        by_cases hi : i = j
        · subst hi; simp [b.2.1]
        · simp [hi])
      right_inv := fun f ↦ Subtype.ext (funext fun ⟨i, hi⟩ ↦ by
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        simp [hij]) }
  rw [Fintype.card_congr e, card_fun_avoid_eq, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]

/-- Dimension of `hRepGlobal p L m hp` is `p * (L ^ (p - 1) - (L - 1) ^ (p - 1))`. -/
theorem finrank_hRepGlobal (p L : ℕ) [NeZero L] (m : Fin p → Fin L) (hp : 2 ≤ p) :
    Module.finrank (ZMod 2) (hRepGlobal p L m hp) =
      p * (L ^ (p - 1) - (L - 1) ^ (p - 1)) := by
  classical
  rw [hRepGlobal]
  change Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range (⇑(adaptedEBasis L m hp) ∘ Subtype.val))) = _
  rw [finrank_span_eq_card
    ((adaptedEBasis L m hp).linearIndependent.comp Subtype.val Subtype.val_injective)]
  let e : hRepIdx p L m ≃
      Σ j : Fin p, {b : Fin p → Fin L // b j = m j ∧ ∃ i ≠ j, b i = m i} :=
    { toFun := fun ⟨⟨j, b⟩, h⟩ ↦ ⟨j, ⟨b, h⟩⟩
      invFun := fun ⟨j, ⟨b, h⟩⟩ ↦ ⟨⟨j, b⟩, h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hfiber : ∀ j : Fin p,
      Fintype.card {b : Fin p → Fin L // b j = m j ∧ ∃ i ≠ j, b i = m i} =
        L ^ (p - 1) - (L - 1) ^ (p - 1) := fun j ↦ by
    let s1 : Finset (Fin p → Fin L) := Finset.univ.filter fun b ↦ b j = m j
    let s2 : Finset (Fin p → Fin L) :=
      Finset.univ.filter fun b ↦ b j = m j ∧ ∀ i ≠ j, b i ≠ m i
    have hs21 : s2 ⊆ s1 := fun b hb ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.1⟩
    have hdiff : s1 \ s2 = Finset.univ.filter fun b ↦ b j = m j ∧ ∃ i ≠ j, b i = m i := by
      ext b
      simp only [s1, s2, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        by_contra hno
        push Not at hno
        exact h2 ⟨h1, hno⟩
      · rintro ⟨h1, i, hij, him⟩
        exact ⟨h1, fun ⟨_, hall⟩ ↦ hall i hij him⟩
    have hc1 : s1.card = L ^ (p - 1) := by
      simpa [s1, Fintype.card_subtype] using card_fun_fix_eq m j
    have hc2 : s2.card = (L - 1) ^ (p - 1) := by
      simpa [s2, Fintype.card_subtype] using card_fun_fix_avoid_eq m j
    have hcd : (s1 \ s2).card = s1.card - s2.card := Finset.card_sdiff_of_subset hs21
    rw [hdiff, hc1, hc2] at hcd
    simpa [Fintype.card_subtype] using hcd
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Dimension of `hRepSubspace p L m hp` is `p * (L ^ (p - 1) - (L - 1) ^ (p - 1))`. -/
theorem finrank_hRepSubspace (p L : ℕ) [NeZero L] (m : Fin p → Fin L) (hp : 2 ≤ p) :
    Module.finrank (ZMod 2) (hRepSubspace p L m hp) =
      p * (L ^ (p - 1) - (L - 1) ^ (p - 1)) := by
  rw [hRepSubspace_def,
    (Submodule.equivMapOfInjective _ (LinearEquiv.injective _) _).symm.finrank_eq,
    finrank_hRepGlobal]

end LogicalComplement

/-! ### 2. Kernel / Image Characterization, Direct-Sum Splitting, and Exact Ranks -/

section HomologyAndRanks

/-- Coordinate characterization of `ker ∂₁` in the pivot-adapted basis `adaptedEBasis`. -/
theorem mem_ker_qbpBoundary1_iff {p L : ℕ} [NeZero L] (m : Fin p → Fin L) (hp : 2 ≤ p)
    (v : tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)) :
    v ∈ LinearMap.ker (qbpBoundary1 (fun _ : Fin p ↦ rep1DCode L) (p - 1) 0 (Nat.zero_le _)) ↔
      (∀ j b, b j = m j → (∀ i ≠ j, b i ≠ m i) → (adaptedEBasis L m hp).repr v (j, b) = 0) ∧
        (∀ b, (∀ i, b i ≠ m i) → ∑ j : Fin p, (adaptedEBasis L m hp).repr v (j, b) = 0) := by
  let d1 := qbpBoundary1 (fun _ : Fin p ↦ rep1DCode L) (p - 1) 0 (Nat.zero_le _)
  have hv_exp : d1 v = ∑ b : Fin p → Fin L,
      (∑ j : Fin p, if (∀ i ≠ j, b i ≠ m i) then (adaptedEBasis L m hp).repr v (j, b) else 0) •
        adaptedCBasis L m b := by
    conv_lhs =>
      rw [← (adaptedEBasis L m hp).sum_repr v, Fintype.sum_prod_type_right, map_sum]
    dsimp only [d1]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, qbpBoundary1_adaptedEBasis]
    by_cases h : ∀ i : Fin p, i ≠ j → b i ≠ m i <;> simp [h]
  have hker_coeff : v ∈ LinearMap.ker d1 ↔ ∀ b : Fin p → Fin L,
      ∑ j : Fin p,
        (if (∀ i ≠ j, b i ≠ m i) then (adaptedEBasis L m hp).repr v (j, b) else 0) = 0 := by
    rw [LinearMap.mem_ker, hv_exp]
    constructor
    · intro h0 b
      have hrep := congrArg (fun u ↦ (adaptedCBasis L m).coord b u) h0
      rw [map_sum, map_zero, Finset.sum_eq_single b] at hrep
      · rwa [map_smul, Module.Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
          ite_eq_left rfl, smul_eq_mul, mul_one] at hrep
      · intro b' _ hbb'
        rw [map_smul, Module.Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
          ite_eq_right hbb', smul_eq_mul, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    · intro h
      exact Finset.sum_eq_zero fun b _ ↦ by rw [h b, zero_smul]
  rw [hker_coeff]
  constructor
  · intro h
    refine ⟨fun j b hbj hall ↦ ?_, fun b hall ↦ ?_⟩
    · have hb := h b
      rw [Finset.sum_eq_single j] at hb
      · rwa [ite_eq_left hall] at hb
      · intro j' _ hj'j
        have hfalse : ¬ (∀ i ≠ j', b i ≠ m i) := fun h' ↦ h' j hj'j.symm hbj
        simp [hfalse]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    · have hb := h b
      have hterm : ∀ j : Fin p, (if (∀ i ≠ j, b i ≠ m i) then
          (adaptedEBasis L m hp).repr v (j, b) else 0) =
          (adaptedEBasis L m hp).repr v (j, b) := fun j ↦
        ite_eq_left_iff.mpr fun hnot ↦ absurd (fun i _ ↦ hall i) hnot
      simp_rw [hterm] at hb
      exact hb
  · rintro ⟨h1, h2⟩ b
    by_cases hall : ∀ i, b i ≠ m i
    · have hterm : ∀ j : Fin p, (if (∀ i ≠ j, b i ≠ m i) then
          (adaptedEBasis L m hp).repr v (j, b) else 0) =
          (adaptedEBasis L m hp).repr v (j, b) := fun j ↦
        ite_eq_left_iff.mpr fun hnot ↦ absurd (fun i _ ↦ hall i) hnot
      simp_rw [hterm]
      exact h2 b hall
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      by_cases hother : ∀ i ≠ j₀, b i ≠ m i
      · rw [Finset.sum_eq_single j₀]
        · simp [h1 j₀ b hj₀ hother]
        · intro j' _ hj'
          have hfalse : ¬ (∀ i ≠ j', b i ≠ m i) := fun h' ↦ h' j₀ hj'.symm hj₀
          simp [hfalse]
        · intro hm; exact absurd (Finset.mem_univ j₀) hm
      · push Not at hother
        obtain ⟨i₀, hi₀j, hi₀m⟩ := hother
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hjj₀ : j = j₀
        · subst hjj₀
          have hfalse : ¬ (∀ i ≠ j, b i ≠ m i) := fun h' ↦ h' i₀ hi₀j hi₀m
          simp [hfalse]
        · have hfalse : ¬ (∀ i ≠ j, b i ≠ m i) := fun h' ↦ h' j₀ (Ne.symm hjj₀) hj₀
          simp [hfalse]

/-- Coordinate characterization of `im ∂₂` in the pivot-adapted basis `adaptedEBasis`. -/
theorem mem_imD2_iff {p L : ℕ} [NeZero L] (m : Fin p → Fin L) (hp : 2 ≤ p)
    (v : tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)) :
    v ∈ (⨆ l : FractonBranchIdx p (p - 1),
        LinearMap.range ((fractonBranches p (p - 1) l).branchMap (fun _ : Fin p ↦ rep1DCode L))) ↔
      (∀ j b, b j = m j → (adaptedEBasis L m hp).repr v (j, b) = 0) ∧
        (∀ b, (∀ i, b i ≠ m i) → ∑ j : Fin p, (adaptedEBasis L m hp).repr v (j, b) = 0) := by
  let C := fun _ : Fin p ↦ rep1DCode L
  let imD2 : Submodule (ZMod 2)
      (tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)) :=
    ⨆ l : FractonBranchIdx p (p - 1), LinearMap.range ((fractonBranches p (p - 1) l).branchMap C)
  let Good : Submodule (ZMod 2)
      (tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)) :=
    { carrier := {w | (∀ j b, b j = m j → (adaptedEBasis L m hp).repr w (j, b) = 0) ∧
        (∀ b, (∀ i, b i ≠ m i) → ∑ j : Fin p, (adaptedEBasis L m hp).repr w (j, b) = 0)}
      zero_mem' := ⟨fun _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩
      add_mem' := fun ha hb ↦
        ⟨fun j b h ↦ by simp [ha.1 j b h, hb.1 j b h],
         fun b h ↦ by simp [Finset.sum_add_distrib, ha.2 b h, hb.2 b h]⟩
      smul_mem' := fun r _ ha ↦
        ⟨fun j b h ↦ by simp [ha.1 j b h],
         fun b h ↦ by simp [← Finset.mul_sum, ha.2 b h]⟩ }
  constructor
  · intro hv
    have him_le : imD2 ≤ Good := by
      refine iSup_le fun l ↦ ?_
      have hsupp : (fractonBranches p (p - 1) l).support = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [fractonBranches_support, l.1.2, Fintype.card_fin]; omega)
      have hcard_u : (Finset.univ : Finset (Fin p)).card = (p - 1) + 1 := by simp; omega
      let a : Fin p := fractonPivot l.1.2
      let a' : Fin p := l.2.1
      let br := fractonBranch hcard_u (Finset.mem_univ a) (Finset.mem_univ a')
      rintro _ ⟨u, rfl⟩
      have hu_mem : (u : GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)) ∈
          sectorSubmodule (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) Finset.univ := by
        rw [← hsupp, ← BootstrapBranch.domain_def]; exact u.2
      let u₀ : sectorSubmodule (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) Finset.univ :=
        ⟨u.1, hu_mem⟩
      have hu_sum : (u : GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)) =
          ∑ b : Fin p → Fin L, (adaptedTopBasis L m).repr u₀ b •
            (adaptedTopBasis L m b : GlobalSpace _ _) := by
        have h := congrArg Subtype.val ((adaptedTopBasis L m).sum_repr u₀).symm
        simp only [u₀, Submodule.coe_sum, Submodule.coe_smul_of_tower] at h
        exact h
      have hbr_eq : (fractonBranches p (p - 1) l).branchMap C u =
          ∑ b : Fin p → Fin L, (adaptedTopBasis L m).repr u₀ b •
            ((if b a ≠ m a then adaptedEBasis L m hp (a, b) else 0) +
              (if b a' ≠ m a' then adaptedEBasis L m hp (a', b) else 0)) := by
        apply Subtype.ext
        rw [BootstrapBranch.coe_branchMap_apply, fractonBranches_poly, hu_sum, map_sum,
          Submodule.coe_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [map_smul, Submodule.coe_smul_of_tower]
        congr 1
        have hbr_b := congrArg Subtype.val (branchMap_adaptedTopBasis m hp a a' b)
        rw [BootstrapBranch.coe_branchMap_apply, fractonBranch_poly] at hbr_b
        exact hbr_b
      rw [hbr_eq]
      refine Good.sum_mem fun b _ ↦ Good.smul_mem _ ?_
      refine ⟨fun j b₀ hbm ↦ ?_, fun b₀ hall ↦ ?_⟩
      · have h1 : (adaptedEBasis L m hp).repr
            (if b a ≠ m a then adaptedEBasis L m hp (a, b) else 0) (j, b₀) = 0 := by
          by_cases hba : b a ≠ m a
          · rw [ite_eq_left hba, Basis.repr_self, Finsupp.single_apply]
            split_ifs with hpair
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
              exact absurd hbm hba
            · rfl
          · simp [hba]
        have h2 : (adaptedEBasis L m hp).repr
            (if b a' ≠ m a' then adaptedEBasis L m hp (a', b) else 0) (j, b₀) = 0 := by
          by_cases hba' : b a' ≠ m a'
          · rw [ite_eq_left hba', Basis.repr_self, Finsupp.single_apply]
            split_ifs with hpair
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
              exact absurd hbm hba'
            · rfl
          · simp [hba']
        rw [map_add, Finsupp.add_apply, h1, h2, add_zero]
      · have hsum_single : ∀ c : Fin p,
            ∑ j : Fin p, (adaptedEBasis L m hp).repr
              (if b c ≠ m c then adaptedEBasis L m hp (c, b) else 0) (j, b₀) =
              if b = b₀ then 1 else 0 := fun c ↦ by
          by_cases hbb₀ : b = b₀
          · subst hbb₀
            have hbc : b c ≠ m c := hall c
            rw [ite_eq_left hbc, ite_eq_left rfl]
            simp [Basis.repr_self, Finsupp.single_apply]
          · by_cases hbc : b c ≠ m c
            · rw [ite_eq_left hbc, ite_eq_right hbb₀]
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              rw [Basis.repr_self, Finsupp.single_apply]
              simp [hbb₀]
            · simp [hbc, hbb₀]
        simp only [map_add, Finsupp.add_apply, Finset.sum_add_distrib]
        rw [hsum_single a, hsum_single a']
        by_cases hbb₀ : b = b₀
        · simp only [hbb₀, ↓reduceIte]; decide
        · simp only [hbb₀, ↓reduceIte, add_zero]
    exact him_le hv
  · rintro ⟨h1, h2⟩
    have hcard_u : (Finset.univ : Finset (Fin p)).card = (p - 1) + 1 := by simp; omega
    have hbr_mem : ∀ (a a' : Fin p) (b : Fin p → Fin L),
        (if b a ≠ m a then adaptedEBasis L m hp (a, b) else 0) +
          (if b a' ≠ m a' then adaptedEBasis L m hp (a', b) else 0) ∈ imD2 := by
      intro a a' b
      let br := fractonBranch hcard_u (Finset.mem_univ a) (Finset.mem_univ a')
      have hbr_eq : br = branchOfSol (by simp; omega : p - 1 < (Finset.univ : Finset (Fin p)).card)
          (fractonBranch_mem_solSpace hcard_u (Finset.mem_univ a) (Finset.mem_univ a')) :=
        BootstrapBranch.ext (by dsimp only [br]; rw [branchOfSol_support, fractonBranch_support])
          (by rw [branchOfSol_poly])
      have hle : LinearMap.range (br.branchMap C) ≤ imD2 := by
        rw [hbr_eq]
        exact solSpace_branch_range_le_fractonQBPComplex C
          (by simp; omega : p - 1 < (Finset.univ : Finset (Fin p)).card)
          (fractonBranch_mem_solSpace hcard_u (Finset.mem_univ a) (Finset.mem_univ a'))
      let vtop : br.domain (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) :=
        ⟨(adaptedTopBasis L m b : GlobalSpace _ _), by
          rw [BootstrapBranch.domain_def, fractonBranch_support]
          exact (adaptedTopBasis L m b).2⟩
      rw [← branchMap_adaptedTopBasis m hp a a' b]
      exact hle ⟨vtop, rfl⟩
    rw [← (adaptedEBasis L m hp).sum_repr v, Fintype.sum_prod_type_right]
    refine imD2.sum_mem fun b _ ↦ ?_
    by_cases hall : ∀ i, b i ≠ m i
    · have hi₀ : ∃ i₀ : Fin p, True := ⟨⟨0, by omega⟩, trivial⟩
      obtain ⟨i₀, _⟩ := hi₀
      have hsum0 := h2 b hall
      have hi₀_eq : (adaptedEBasis L m hp).repr v (i₀, b) =
          ∑ j ∈ Finset.univ.erase i₀, (adaptedEBasis L m hp).repr v (j, b) := by
        have hsp := Finset.add_sum_erase Finset.univ
          (fun j ↦ (adaptedEBasis L m hp).repr v (j, b)) (Finset.mem_univ i₀)
        rw [hsum0] at hsp
        have hneg : -(∑ j ∈ Finset.univ.erase i₀, (adaptedEBasis L m hp).repr v (j, b)) =
            ∑ j ∈ Finset.univ.erase i₀, (adaptedEBasis L m hp).repr v (j, b) := by
          rw [← neg_one_smul (ZMod 2), show (-1 : ZMod 2) = 1 by decide, one_smul]
        exact (eq_neg_of_add_eq_zero_left hsp).trans hneg
      have hrewrite : ∑ j : Fin p,
          (adaptedEBasis L m hp).repr v (j, b) • adaptedEBasis L m hp (j, b) =
          ∑ j ∈ Finset.univ.erase i₀, (adaptedEBasis L m hp).repr v (j, b) •
            (adaptedEBasis L m hp (i₀, b) + adaptedEBasis L m hp (j, b)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀_eq, Finset.sum_smul]
        simp_rw [smul_add, Finset.sum_add_distrib]
      rw [hrewrite]
      refine imD2.sum_mem fun j _ ↦ imD2.smul_mem _ ?_
      have hpair := hbr_mem i₀ j b
      simpa [hall i₀, hall j] using hpair
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      refine imD2.sum_mem fun j _ ↦ ?_
      by_cases hbj : b j = m j
      · rw [h1 j b hbj, zero_smul]; exact imD2.zero_mem
      · refine imD2.smul_mem _ ?_
        have hpair := hbr_mem j i₀ b
        simpa [hbj, hi₀] using hpair

/-- Explicit splitting `ker ∂₁ = im ∂₂ ⊔ H_rep(m)` in `tpChainGroup (p - 1)`. -/
theorem ker_qbpBoundary1_eq_imD2_sup_hRepGlobal (p L : ℕ) [NeZero L] (m : Fin p → Fin L)
    (hp : 2 ≤ p) :
    LinearMap.ker (qbpBoundary1 (fun _ : Fin p ↦ rep1DCode L) (p - 1) 0 (Nat.zero_le _)) =
      (⨆ l : FractonBranchIdx p (p - 1),
          LinearMap.range ((fractonBranches p (p - 1) l).branchMap (fun _ : Fin p ↦ rep1DCode L))) ⊔
        hRepGlobal p L m hp := by
  let C := fun _ : Fin p ↦ rep1DCode L
  let imD2 := ⨆ l : FractonBranchIdx p (p - 1),
    LinearMap.range ((fractonBranches p (p - 1) l).branchMap C)
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro v hv
    rw [mem_ker_qbpBoundary1_iff m hp] at hv
    let h : tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1) :=
      ∑ jb : Fin p × (Fin p → Fin L),
        (if jb.2 jb.1 = m jb.1 ∧ ∃ i ≠ jb.1, jb.2 i = m i then
          (adaptedEBasis L m hp).repr v jb else 0) • adaptedEBasis L m hp jb
    have hh_repr : ∀ jb', (adaptedEBasis L m hp).repr h jb' =
        if jb'.2 jb'.1 = m jb'.1 ∧ ∃ i ≠ jb'.1, jb'.2 i = m i then
          (adaptedEBasis L m hp).repr v jb' else 0 := by
      intro jb'
      dsimp only [h]
      rw [← Module.Basis.coord_apply, map_sum, Finset.sum_eq_single jb']
      · rw [map_smul, Module.Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
          ite_eq_left rfl, smul_eq_mul, mul_one]
      · intro c _ hne
        rw [map_smul, Module.Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
          ite_eq_right hne, smul_eq_mul, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ jb') hm
    have hh_mem : h ∈ hRepGlobal p L m hp := by
      rw [mem_hRepGlobal_iff]
      intro j b hnot
      rw [hh_repr (j, b), ite_eq_right hnot]
    have hs_mem : v - h ∈ imD2 := by
      rw [mem_imD2_iff m hp]
      have hrepr : ∀ j b, (adaptedEBasis L m hp).repr (v - h) (j, b) =
          if b j = m j ∧ ∃ i ≠ j, b i = m i then 0 else (adaptedEBasis L m hp).repr v (j, b) := by
        intro j b
        rw [map_sub, Finsupp.sub_apply, hh_repr (j, b)]
        split_ifs <;> simp
      refine ⟨fun j b hbj ↦ ?_, fun b hall ↦ ?_⟩
      · rw [hrepr j b]
        by_cases hex : ∃ i ≠ j, b i = m i
        · simp [hbj, hex]
        · push Not at hex
          simp [hbj, hv.1 j b hbj hex]
      · have hterm : ∀ j : Fin p, (adaptedEBasis L m hp).repr (v - h) (j, b) =
            (adaptedEBasis L m hp).repr v (j, b) := fun j ↦ by
          rw [hrepr j b, ite_eq_right_iff.mpr fun ⟨hbj, _⟩ ↦ absurd hbj (hall j)]
        simp_rw [hterm]
        exact hv.2 b hall
    rw [← sub_add_cancel v h]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hs_mem) (Submodule.mem_sup_right hh_mem)
  · intro v hv
    rw [mem_imD2_iff m hp] at hv
    rw [mem_ker_qbpBoundary1_iff m hp]
    exact ⟨fun j b hbj _ ↦ hv.1 j b hbj, hv.2⟩
  · intro v hv
    rw [mem_hRepGlobal_iff] at hv
    rw [mem_ker_qbpBoundary1_iff m hp]
    refine ⟨fun j b hbj hall ↦ hv j b fun ⟨_, i, hij, him⟩ ↦ hall i hij him, fun b hall ↦ ?_⟩
    exact Finset.sum_eq_zero fun j _ ↦ hv j b fun ⟨hbj, _⟩ ↦ hall j hbj

/-- Disjointness of `im ∂₂` and `H_rep(m)` inside `tpChainGroup (p - 1)`. -/
theorem disjoint_imD2_hRepGlobal (p L : ℕ) [NeZero L] (m : Fin p → Fin L) (hp : 2 ≤ p) :
    Disjoint
      (⨆ l : FractonBranchIdx p (p - 1),
        LinearMap.range ((fractonBranches p (p - 1) l).branchMap (fun _ : Fin p ↦ rep1DCode L)))
      (hRepGlobal p L m hp) := by
  rw [Submodule.disjoint_def]
  intro v hvD hvH
  rw [mem_imD2_iff m hp] at hvD
  rw [mem_hRepGlobal_iff] at hvH
  apply (adaptedEBasis L m hp).repr.injective
  rw [map_zero]
  ext ⟨j, b⟩
  simp only [Finsupp.zero_apply]
  by_cases hbj : b j = m j
  · exact hvD.1 j b hbj
  · exact hvH j b fun ⟨hbj', _⟩ ↦ hbj hbj'

/-- Identification of `(fractonQBPCode p L).zNormalizerCode` as the `tpChainGroupEquiv` image of
`LinearMap.ker ∂₁`. -/
theorem zNormalizerCode_fractonQBPCode_eq_map (p L : ℕ) [NeZero L] :
    (fractonQBPCode p L).zNormalizerCode =
      (LinearMap.ker (qbpBoundary1 (fun _ : Fin p ↦ rep1DCode L) (p - 1) 0 (Nat.zero_le _))).map
        (tpChainGroupEquiv (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)).toLinearMap :=
  by
  rw [fractonQBPCode_def, ForkComplex.toCSSCode_zNormalizerCode]
  ext y
  simp only [fractonQBPComplex_d1, LinearMap.mem_ker, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.map_eq_zero_iff, Submodule.mem_map,
    tpChainGroupEquiv_def]
  constructor
  · intro hy
    exact ⟨(tpChainGroupBasis (p - 1)).equivFun.symm y, hy,
      (tpChainGroupBasis (p - 1)).equivFun.apply_symm_apply y⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx

/-- Direct-sum decomposition `zNormalizerCode = zStabilizerCode ⊔ hRepSubspace p L m hp`. -/
theorem zNormalizerCode_eq_zStabilizerCode_sup_hRep (p L : ℕ) [NeZero L]
    (m : Fin p → Fin L) (hp : 2 ≤ p) :
    (fractonQBPCode p L).zNormalizerCode =
      (fractonQBPCode p L).zStabilizerCode ⊔ hRepSubspace p L m hp := by
  rw [zNormalizerCode_fractonQBPCode_eq_map, fractonQBPCode_def,
    zStabilizerCode_fractonQBPComplex_eq_map, hRepSubspace_def,
    ker_qbpBoundary1_eq_imD2_sup_hRepGlobal p L m hp, Submodule.map_sup, tpChainGroupEquiv_def]

/-- Disjointness of `zStabilizerCode` and `hRepSubspace p L m hp`. -/
theorem disjoint_zStabilizerCode_hRepSubspace (p L : ℕ) [NeZero L]
    (m : Fin p → Fin L) (hp : 2 ≤ p) :
    Disjoint (fractonQBPCode p L).zStabilizerCode (hRepSubspace p L m hp) := by
  rw [fractonQBPCode_def, zStabilizerCode_fractonQBPComplex_eq_map, hRepSubspace_def,
    ← tpChainGroupEquiv_def, Submodule.disjoint_def]
  intro y hyS hyH
  rcases Submodule.mem_map.mp hyS with ⟨xS, hxS, rfl⟩
  rcases Submodule.mem_map.mp hyH with ⟨xH, hxH, hx_eq⟩
  have hxeq : xS = xH := (tpChainGroupEquiv _ _ (p - 1)).injective hx_eq.symm
  have h0 : xS = 0 := (Submodule.disjoint_def.mp (disjoint_imD2_hRepGlobal p L m hp)) xS hxS
    (hxeq ▸ hxH)
  simp [h0]

private noncomputable def rank_complement_equiv {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (S H N : Submodule K V) (_hS : S ≤ N) (hsup : N = S ⊔ H)
    (hdisj : Disjoint S H) :
    H ≃ₗ[K] (N ⧸ S.comap N.subtype) := by
  let V' := S.comap N.subtype
  have hHle : H ≤ N := hsup ▸ le_sup_right
  let f : H →ₗ[K] (N ⧸ V') :=
    { toFun := fun x ↦ V'.mkQ ⟨x.1, hHle x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine LinearEquiv.ofBijective f ⟨fun x y hxy ↦ ?_, fun q' ↦ ?_⟩
  · have hdiff : (⟨x.1 - y.1, hHle (H.sub_mem x.2 y.2)⟩ : N) ∈ V' := by
      rw [← Submodule.Quotient.mk_eq_zero, ← V'.mkQ_apply (⟨x.1 - y.1, _⟩ : N)]
      change f (x - y) = 0
      rw [map_sub, hxy, sub_self]
    exact Subtype.ext (sub_eq_zero.mp
      ((Submodule.disjoint_def.mp hdisj) _ hdiff (H.sub_mem x.2 y.2)))
  · obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective V' q'
    obtain ⟨s, hs, h, hh, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ hx)
    refine ⟨⟨h, hh⟩, Eq.symm ?_⟩
    change Submodule.Quotient.mk (p := V') ⟨s + h, hx⟩ =
      Submodule.Quotient.mk (p := V') ⟨h, hHle hh⟩
    rw [Submodule.Quotient.eq]
    change s + h - h ∈ S
    simpa using hs

/-- **Exact logical dimension**:
`(fractonQBPCode p L).logicalDim = p * (L ^ (p - 1) - (L - 1) ^ (p - 1))` (`2 ≤ p`, `NeZero L`). -/
theorem fractonQBPCode_logicalDim (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    (fractonQBPCode p L).logicalDim = p * (L ^ (p - 1) - (L - 1) ^ (p - 1)) := by
  let m : Fin p → Fin L := fun _ ↦ 0
  have hC := fractonQBPCode_commutes p L
  rw [hC.logicalDim_eq_finrank_quotient]
  have heq := rank_complement_equiv (fractonQBPCode p L).zStabilizerCode
    (hRepSubspace p L m hp) (fractonQBPCode p L).zNormalizerCode
    hC.zStabilizerCode_le_zNormalizerCode
    (zNormalizerCode_eq_zStabilizerCode_sup_hRep p L m hp)
    (disjoint_zStabilizerCode_hRepSubspace p L m hp)
  rw [← heq.finrank_eq, finrank_hRepSubspace]

private lemma card_filter_le_one_eq (p L : ℕ) (_hp : 1 ≤ p) (m : Fin p → Fin L) :
    Fintype.card {b : Fin p → Fin L // (Finset.univ.filter fun i ↦ b i = m i).card ≤ 1} =
      (L - 1) ^ p + p * (L - 1) ^ (p - 1) := by
  classical
  let e : {b : Fin p → Fin L // (Finset.univ.filter fun i ↦ b i = m i).card ≤ 1} ≃
      {b : Fin p → Fin L // ∀ i, b i ≠ m i} ⊕
        Σ j : Fin p, {b : Fin p → Fin L // b j = m j ∧ ∀ i ≠ j, b i ≠ m i} :=
    { toFun := fun ⟨b, hb⟩ ↦
        if h0 : (Finset.univ.filter fun i ↦ b i = m i).card = 0 then
          .inl ⟨b, fun i ↦ by
            have hmem : i ∉ Finset.univ.filter fun i ↦ b i = m i := by
              rw [Finset.card_eq_zero.mp h0]; simp
            simpa using hmem⟩
        else
          let s := Finset.univ.filter fun i ↦ b i = m i
          have hs_pos : 0 < s.card := Nat.pos_of_ne_zero h0
          let j := s.min' (Finset.card_pos.mp hs_pos)
          .inr ⟨j, ⟨b, (Finset.mem_filter.mp (s.min'_mem _)).2, fun i hij ↦ by
            have hs1 : s.card = 1 := le_antisymm hb hs_pos
            obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hs1
            have hjk : j = k := by
              have hj_mem : j ∈ s := s.min'_mem (Finset.card_pos.mp hs_pos)
              rwa [hk, Finset.mem_singleton] at hj_mem
            intro him
            have him_mem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, him⟩
            rw [hk, Finset.mem_singleton] at him_mem
            exact hij (him_mem.trans hjk.symm)⟩⟩
      invFun := Sum.elim
        (fun b ↦ ⟨b.1, by
          have : (Finset.univ.filter fun i ↦ b.1 i = m i) = ∅ := by
            ext i; simp [b.2 i]
          simp [this]⟩)
        (fun ⟨j, b⟩ ↦ ⟨b.1, by
          have : (Finset.univ.filter fun i ↦ b.1 i = m i) = {j} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h ↦ by_contra fun hij ↦ b.2.2 i hij h, fun h ↦ h ▸ b.2.1⟩
          simp [this]⟩)
      left_inv := fun ⟨b, hb⟩ ↦ by
        dsimp only
        split_ifs with h0
        · rfl
        · rfl
      right_inv := by
        rintro (b | ⟨j, b⟩)
        · have hf : (Finset.univ.filter fun i ↦ b.1 i = m i) = ∅ := by
            ext i; simp [b.2 i]
          have h0 : (Finset.univ.filter fun i ↦ b.1 i = m i).card = 0 := by rw [hf]; rfl
          dsimp only [Sum.elim_inl]
          rw [dite_eq_left h0]
        · have hf : (Finset.univ.filter fun i ↦ b.1 i = m i) = {j} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h ↦ by_contra fun hij ↦ b.2.2 i hij h, fun h ↦ h ▸ b.2.1⟩
          have h1 : (Finset.univ.filter fun i ↦ b.1 i = m i).card = 1 := by rw [hf]; rfl
          have hne0 : (Finset.univ.filter fun i ↦ b.1 i = m i).card ≠ 0 := by omega
          dsimp only [Sum.elim_inr]
          rw [dite_eq_right hne0]
          have hmin : (Finset.univ.filter fun i ↦ b.1 i = m i).min'
              (Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)) = j := by
            simp only [hf, Finset.min'_singleton]
          have hsig : ∀ (j₀ : Fin p) (hj₀ : b.1 j₀ = m j₀ ∧ ∀ i ≠ j₀, b.1 i ≠ m i),
              j₀ = j → (⟨j₀, ⟨b.1, hj₀⟩⟩ :
                Σ k : Fin p, {b' : Fin p → Fin L // b' k = m k ∧ ∀ i ≠ k, b' i ≠ m i}) =
                ⟨j, b⟩ := by
            rintro j₀ hj₀ rfl; rfl
          exact congrArg Sum.inr (hsig _ _ hmin) }
  have hc0 : Fintype.card {b : Fin p → Fin L // ∀ i, b i ≠ m i} = (L - 1) ^ p := by
    convert card_fun_avoid_eq m
    simp
  have hcj : ∀ j : Fin p,
      Fintype.card {b : Fin p → Fin L // b j = m j ∧ ∀ i ≠ j, b i ≠ m i} = (L - 1) ^ (p - 1) :=
    fun j ↦ by convert card_fun_fix_avoid_eq m j
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sigma, hc0]
  simp_rw [hcj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Exact rank of the `∂₁` boundary map of `fractonQBPCode p L`:
`(L - 1) ^ p + p * (L - 1) ^ (p - 1)`. -/
theorem finrank_range_qbpBoundary1_rep1D (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    Module.finrank (ZMod 2)
        (LinearMap.range (qbpBoundary1 (fun _ : Fin p ↦ rep1DCode L) (p - 1) 0 (Nat.zero_le _))) =
      (L - 1) ^ p + p * (L - 1) ^ (p - 1) := by
  classical
  let m : Fin p → Fin L := fun _ ↦ 0
  let d1 := qbpBoundary1 (fun _ : Fin p ↦ rep1DCode L) (p - 1) 0 (Nat.zero_le _)
  let S := {b : Fin p → Fin L // (Finset.univ.filter fun i ↦ b i = m i).card ≤ 1}
  have hr : LinearMap.range d1 =
      Submodule.span (ZMod 2) (Set.range fun b : S ↦ adaptedCBasis L m b.1) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [← (adaptedEBasis L m hp).sum_repr v, map_sum]
      refine Submodule.sum_mem _ fun ⟨j, b⟩ _ ↦ ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      rw [show d1 (adaptedEBasis L m hp (j, b)) =
          if (∀ i : Fin p, i ≠ j → b i ≠ m i) then adaptedCBasis L m b else 0 from
        qbpBoundary1_adaptedEBasis m hp j b]
      by_cases hall : ∀ i : Fin p, i ≠ j → b i ≠ m i
      · rw [ite_eq_left hall]
        have hsub : (Finset.univ.filter fun i ↦ b i = m i) ⊆ {j} := fun i hi ↦
          Finset.mem_singleton.mpr (by_contra fun hij ↦ hall i hij (Finset.mem_filter.mp hi).2)
        have hcard : (Finset.univ.filter fun i ↦ b i = m i).card ≤ 1 :=
          (Finset.card_le_card hsub).trans (by simp)
        exact Submodule.subset_span ⟨⟨b, hcard⟩, rfl⟩
      · simp [hall]
    · rw [Submodule.span_le]
      rintro _ ⟨⟨b, hb⟩, rfl⟩
      by_cases h0 : (Finset.univ.filter fun i ↦ b i = m i).card = 0
      · have hall : ∀ i : Fin p, b i ≠ m i := fun i ↦ by
          have hi : i ∉ Finset.univ.filter fun i ↦ b i = m i := by
            rw [Finset.card_eq_zero.mp h0]; simp
          simpa using hi
        let j₀ : Fin p := ⟨0, by omega⟩
        refine ⟨adaptedEBasis L m hp (j₀, b), ?_⟩
        rw [show d1 (adaptedEBasis L m hp (j₀, b)) =
            if (∀ i : Fin p, i ≠ j₀ → b i ≠ m i) then adaptedCBasis L m b else 0 from
          qbpBoundary1_adaptedEBasis m hp j₀ b]
        rw [ite_eq_left fun i _ ↦ hall i]
      · have h1 : (Finset.univ.filter fun i ↦ b i = m i).card = 1 := by omega
        obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
        have hall : ∀ i : Fin p, i ≠ j₀ → b i ≠ m i := fun i hij him ↦ by
          have hi : i ∈ Finset.univ.filter fun i ↦ b i = m i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, him⟩
          rw [hj₀, Finset.mem_singleton] at hi
          exact hij hi
        refine ⟨adaptedEBasis L m hp (j₀, b), ?_⟩
        rw [show d1 (adaptedEBasis L m hp (j₀, b)) =
            if (∀ i : Fin p, i ≠ j₀ → b i ≠ m i) then adaptedCBasis L m b else 0 from
          qbpBoundary1_adaptedEBasis m hp j₀ b]
        rw [ite_eq_left hall]
  rw [hr]
  change Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range (⇑(adaptedCBasis L m) ∘ Subtype.val))) = _
  rw [finrank_span_eq_card
      ((adaptedCBasis L m).linearIndependent.comp Subtype.val Subtype.val_injective),
    card_filter_le_one_eq p L (by omega) m]

/-- Exact `X`-check matrix rank of `fractonQBPCode p L`:
`(L - 1) ^ p + p * (L - 1) ^ (p - 1)`. -/
theorem rank_hX_fractonQBPCode (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    (fractonQBPCode p L).hX.rank = (L - 1) ^ p + p * (L - 1) ^ (p - 1) := by
  let d1 := qbpBoundary1 (fun _ : Fin p ↦ rep1DCode L) (p - 1) 0 (Nat.zero_le _)
  have : Module.Finite (ZMod 2)
      (qbpQubitSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)) :=
    Module.Finite.of_basis (adaptedEBasis L (fun _ ↦ 0) hp)
  have hsum := LinearMap.finrank_range_add_finrank_ker d1
  have hdom : Module.finrank (ZMod 2)
      (qbpQubitSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)) = p * L ^ p := by
    rw [finrank_tpChainGroup_uniform, Nat.choose_symm (by omega : 1 ≤ p), Nat.choose_one_right]
  have hker : Module.finrank (ZMod 2) (LinearMap.ker d1) =
      Module.finrank (ZMod 2) (fractonQBPCode p L).zNormalizerCode := by
    rw [zNormalizerCode_fractonQBPCode_eq_map]
    exact (Submodule.equivMapOfInjective _ (LinearEquiv.injective _) _).finrank_eq
  have hzn : Module.finrank (ZMod 2) (fractonQBPCode p L).zNormalizerCode =
      p * L ^ p - (fractonQBPCode p L).hX.rank := by
    rw [CSSCode.zNormalizerCode_def, Matrix.finrank_checkedBy, card_fractonQBPCode_qubits p L hp]
  have hle : (fractonQBPCode p L).hX.rank ≤ p * L ^ p := by
    simpa [card_fractonQBPCode_qubits p L hp] using
      Matrix.rank_le_card_width (fractonQBPCode p L).hX
  have hrng := finrank_range_qbpBoundary1_rep1D p L hp
  rw [hdom, hker, hzn, hrng] at hsum
  omega

/-- Exact `Z`-stabilizer space `⨆ l, range (fractonBranches p (p - 1) l).branchMap` rank:
`p * L ^ (p - 1) * (L - 1) - (L - 1) ^ p`. -/
theorem finrank_iSup_fractonBranch_rep1D (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    Module.finrank (ZMod 2)
        ((⨆ l : FractonBranchIdx p (p - 1),
          LinearMap.range ((fractonBranches p (p - 1) l).branchMap (fun _ : Fin p ↦ rep1DCode L)) :
          Submodule (ZMod 2) _)) =
      p * L ^ (p - 1) * (L - 1) - (L - 1) ^ p := by
  have hC := fractonQBPCode_commutes p L
  have hdim := fractonQBPCode_logicalDim p L hp
  rw [CSSCode.logicalDim_def, card_fractonQBPCode_qubits p L hp,
    rank_hX_fractonQBPCode p L hp] at hdim
  have hle := hC.rank_hX_add_rank_hZ_le_card
  rw [card_fractonQBPCode_qubits p L hp, rank_hX_fractonQBPCode p L hp] at hle
  have hZ : (fractonQBPCode p L).hZ.rank =
      Module.finrank (ZMod 2)
        ((⨆ l : FractonBranchIdx p (p - 1),
          LinearMap.range ((fractonBranches p (p - 1) l).branchMap (fun _ : Fin p ↦ rep1DCode L)) :
          Submodule (ZMod 2) _)) := by
    rw [← Matrix.finrank_generatedBy, ← CSSCode.zStabilizerCode_def, fractonQBPCode_def,
      zStabilizerCode_fractonQBPComplex_eq_map]
    exact (Submodule.equivMapOfInjective _ (LinearEquiv.injective _) _).symm.finrank_eq
  rw [← hZ]
  have hL_pos : 1 ≤ L := NeZero.one_le
  have hpow_le : (L - 1) ^ (p - 1) ≤ L ^ (p - 1) := Nat.pow_le_pow_left (Nat.sub_le L 1) _
  have hLp : p * L ^ p = p * L ^ (p - 1) * L := by
    conv_lhs =>
      rhs
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.pow_succ]
    ring
  have hmul1 : p * (L ^ (p - 1) - (L - 1) ^ (p - 1)) =
      p * L ^ (p - 1) - p * (L - 1) ^ (p - 1) := Nat.mul_sub _ _ _
  have hmul2 : p * L ^ (p - 1) * (L - 1) = p * L ^ (p - 1) * L - p * L ^ (p - 1) := by
    rw [Nat.mul_sub, mul_one]
  have hp_pow : p * (L - 1) ^ (p - 1) ≤ p * L ^ (p - 1) := Nat.mul_le_mul_left p hpow_le
  have hLp_ge : p * L ^ (p - 1) ≤ p * L ^ (p - 1) * L := by
    calc p * L ^ (p - 1) = p * L ^ (p - 1) * 1 := (mul_one _).symm
      _ ≤ p * L ^ (p - 1) * L := Nat.mul_le_mul_left _ hL_pos
  have hsub_le : (L - 1) ^ p ≤ p * L ^ (p - 1) * (L - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, Nat.pow_succ]
    calc (L - 1) ^ (p - 1) * (L - 1) ≤ L ^ (p - 1) * (L - 1) :=
          Nat.mul_le_mul_right _ hpow_le
      _ ≤ p * (L ^ (p - 1) * (L - 1)) := Nat.le_mul_of_pos_left _ (by omega)
      _ = p * L ^ (p - 1) * (L - 1) := by ring
  rw [hLp, hmul1] at hdim
  rw [hLp] at hle
  rw [hmul2] at hsub_le ⊢
  omega

/-- Exact `Z`-check matrix rank of `fractonQBPCode p L`:
`p * L ^ (p - 1) * (L - 1) - (L - 1) ^ p`. -/
theorem rank_hZ_fractonQBPCode (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    (fractonQBPCode p L).hZ.rank = p * L ^ (p - 1) * (L - 1) - (L - 1) ^ p := by
  rw [← Matrix.finrank_generatedBy, ← CSSCode.zStabilizerCode_def, fractonQBPCode_def,
    zStabilizerCode_fractonQBPComplex_eq_map,
    (Submodule.equivMapOfInjective _ (LinearEquiv.injective _) _).symm.finrank_eq]
  exact finrank_iSup_fractonBranch_rep1D p L hp

end HomologyAndRanks

end Papers.arxiv_2601_22363
