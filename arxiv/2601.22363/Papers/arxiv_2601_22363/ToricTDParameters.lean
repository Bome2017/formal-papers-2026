module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Yuan Li, "Quantum bootstrap product
   codes", arXiv:2601.22363 (v1), https://arxiv.org/abs/2601.22363. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22363.TetraDigitDuality
public import Papers.arxiv_2601_22363.Toric4DCode

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# General `(p, q, 0)` QBP Adapted Basis and Exact Logical Dimension

Formalizes the pivot-adapted basis splitting for general `(p, q, 0)` QBP codes built from `p`
copies of `rep1DCode L` and computes the exact logical qubit dimension
`Nat.choose p q * (L ^ q - (L - 1) ^ q)` for `(qbpPQ0Code p q L)` and the dual
`[p - q - 1, p - q, p - q + 1, p]` TD code (`arXiv:2601.22363v1`, `QBP20260129.tex:265`) under
standard Lean axioms (see `ToricTDDistance.lean` for exact distances and `[D - 2, D - 1, D, D]`
parameters).

## Main declarations

* `Papers.«arxiv-2601.22363».adaptedQBasis`, `adaptedSectorBasis`, `qbpBoundary1_adaptedQBasis`,
  `branchMap_adaptedSectorBasis`.
* `Papers.«arxiv-2601.22363».hRepQGlobal`, `hRepQSubspace`, `mem_hRepQGlobal_iff`,
  `finrank_hRepQGlobal`, `finrank_hRepQSubspace`, `mem_ker_qbpBoundary1_Q_iff`, `mem_imD2Q_iff`,
  `ker_qbpBoundary1_Q_eq_imD2_sup_hRep`, `disjoint_imD2Q_hRepQGlobal`.
* `Papers.«arxiv-2601.22363».zNormalizerCode_qbpPQ0Code_eq_map`,
  `zNormalizerCode_qbpPQ0Code_eq_zStabilizer_sup_hRep`, `disjoint_qbpPQ0Code_zStabilizer_hRepQ`,
  `qbpPQ0Code_logicalDim`, `tdCode_step_one_logicalDim`.

## Source correspondence

* `QBP20260129.tex:265`: general `(p, q, 0)` QBP and dual `[p - q - 1, p - q, p - q + 1, p]` TD.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2601_22363

open Finset Matrix Module PiTensorProduct SimpleGraph QuantumCoding
open scoped TensorProduct

/-! ### 1. General `(p, q, 0)` QBP Adapted Basis and Exact Homology Splitting -/

section GeneralPQ0Dimension

private def tpBasisIdxCardEquiv (p q L : ℕ) :
    {S : Finset (Fin p) // S.card = q} × (Fin p → Fin L) ≃
      TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q where
  toFun Sb := ⟨fun i ↦ if i ∈ Sb.1.1 then .inl (Sb.2 i) else .inr (Sb.2 i), by
    have hbs : bitSupport (fun i ↦ if i ∈ Sb.1.1 then (.inl (Sb.2 i) : Fin L ⊕ Fin L)
        else .inr (Sb.2 i)) = Sb.1.1 := by
      ext i; rw [mem_bitSupport_iff]; by_cases hi : i ∈ Sb.1.1 <;> simp [hi]
    rw [hbs, Sb.1.2]⟩
  invFun x := (⟨bitSupport x.1, x.2⟩, fun i ↦ (x.1 i).elim id id)
  left_inv := fun ⟨⟨S, hS⟩, b⟩ ↦ by
    have hbs : bitSupport (fun i ↦ if i ∈ S then (.inl (b i) : Fin L ⊕ Fin L)
        else .inr (b i)) = S := by
      ext i; rw [mem_bitSupport_iff]; by_cases hi : i ∈ S <;> simp [hi]
    exact Prod.ext (Subtype.ext hbs) (funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi])
  right_inv x := Subtype.ext (funext fun i ↦ by
    cases hxi : x.1 i with
    | inl b => simp [(mem_bitSupport_iff x.1 i).mpr ⟨b, hxi⟩, hxi]
    | inr c =>
      have hi : i ∉ bitSupport x.1 := fun hm ↦ by
        obtain ⟨_, hb⟩ := (mem_bitSupport_iff x.1 i).mp hm; rw [hxi] at hb; cases hb
      simp [hi, hxi])

/-- Pivot-adapted basis of `tpChainGroup q` indexed by `q`-subsets `S` and `b : Fin p → Fin L`. -/
noncomputable def adaptedQBasis (p q L : ℕ) [NeZero L] (m : Fin p → Fin L) :
    Basis ({S : Finset (Fin p) // S.card = q} × (Fin p → Fin L)) (ZMod 2)
      (tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q) :=
  (adaptedTPBasis L m q).reindex (tpBasisIdxCardEquiv p q L).symm

@[simp]
theorem coe_adaptedQBasis_apply (p q L : ℕ) [NeZero L] (m : Fin p → Fin L)
    (Sb : {S : Finset (Fin p) // S.card = q} × (Fin p → Fin L)) :
    (adaptedQBasis p q L m Sb :
        GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)) =
      adaptedGlobalBasis L m (fun i ↦ if i ∈ Sb.1.1 then .inl (Sb.2 i) else .inr (Sb.2 i)) := by
  rw [adaptedQBasis, Module.Basis.reindex_apply, Equiv.symm_symm, coe_adaptedTPBasis_apply]; rfl

private lemma sectorVec_inj {p L : ℕ} (I : Finset (Fin p)) :
    Function.Injective (fun b : Fin p → Fin L ↦
      fun i ↦ if i ∈ I then (.inl (b i) : Fin L ⊕ Fin L) else .inr (b i)) := fun _ _ h ↦
  funext fun i ↦ by
    have hi := congrFun h i
    by_cases hm : i ∈ I
    · simp only [ite_eq_left hm, Sum.inl.injEq] at hi; exact hi
    · simp only [ite_eq_right hm, Sum.inr.injEq] at hi; exact hi

private lemma span_adaptedGlobalBasis_sector {p L : ℕ} [NeZero L] (m : Fin p → Fin L)
    (I : Finset (Fin p)) :
    Submodule.span (ZMod 2) (Set.range fun b : Fin p → Fin L ↦
        adaptedGlobalBasis L m (fun i ↦ if i ∈ I then .inl (b i) else .inr (b i))) =
      sectorSubmodule (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) I := by
  have : Module.Finite (ZMod 2)
      (GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)) :=
    Module.Finite.of_basis globalBasis
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨b, rfl⟩; dsimp only; rw [adaptedGlobalBasis_apply]
    exact tprod_mem_sectorSubmodule I _ (fun i hi ↦ by simp [hi]) (fun j hj ↦ by simp [hj])
  · change Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
        (Set.range (⇑(adaptedGlobalBasis L m) ∘ fun b : Fin p → Fin L ↦
          fun i ↦ if i ∈ I then (.inl (b i) : Fin L ⊕ Fin L) else .inr (b i)))) =
      Module.finrank (ZMod 2)
        (sectorSubmodule (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) I)
    rw [finrank_span_eq_card ((adaptedGlobalBasis L m).linearIndependent.comp _
      (sectorVec_inj I)), finrank_sectorSubmodule]; simp [Fintype.card_pi]

/-- Pivot-adapted basis of `sectorSubmodule I` indexed by `b : Fin p → Fin L`. -/
noncomputable def adaptedSectorBasis {p : ℕ} (L : ℕ) [NeZero L] (m : Fin p → Fin L)
    (I : Finset (Fin p)) :
    Basis (Fin p → Fin L) (ZMod 2)
      (sectorSubmodule (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) I) :=
  (Basis.span ((adaptedGlobalBasis L m).linearIndependent.comp _ (sectorVec_inj I))).map
    (LinearEquiv.ofEq _ _ (span_adaptedGlobalBasis_sector m I))

@[simp]
theorem coe_adaptedSectorBasis_apply {p L : ℕ} [NeZero L] (m : Fin p → Fin L)
    (I : Finset (Fin p)) (b : Fin p → Fin L) :
    (adaptedSectorBasis L m I b :
        GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)) =
      adaptedGlobalBasis L m (fun i ↦ if i ∈ I then .inl (b i) else .inr (b i)) := by
  rw [adaptedSectorBasis, Module.Basis.coe_map, Function.comp_apply, LinearEquiv.coe_ofEq_apply]
  exact congrArg Subtype.val
    (Basis.span_apply ((adaptedGlobalBasis L m).linearIndependent.comp _ (sectorVec_inj I)) b)

/-- Action of `qbpBoundary1` (`(p, q, 0)`) on `adaptedQBasis p q L m (S, b)`. -/
theorem qbpBoundary1_adaptedQBasis {p q L : ℕ} [NeZero L] (m : Fin p → Fin L)
    (S : {S : Finset (Fin p) // S.card = q}) (b : Fin p → Fin L) :
    qbpBoundary1 (fun _ : Fin p ↦ rep1DCode L) q 0 (Nat.zero_le q) (adaptedQBasis p q L m (S, b)) =
      if (∀ i ∈ S.1, b i ≠ m i) then adaptedCBasis L m b else 0 := by
  classical
  apply Subtype.ext
  rw [coe_qbpBoundary1_apply, coe_adaptedQBasis_apply, qbpBoundary1Poly_def, Nat.sub_zero,
    elemSym_def, map_sum, LinearMap.sum_apply]
  let x : Fin p → Fin L ⊕ Fin L := fun i ↦ if i ∈ S.1 then .inl (b i) else .inr (b i)
  have hsingle : ∀ T ∈ (Finset.univ : Finset (Fin p)).powersetCard q,
      polyRep (fun _ : Fin p ↦ rep1DCode L) (monomial T) (adaptedGlobalBasis L m x) =
        if T = S.1 then
          (if (∀ i ∈ S.1, b i ≠ m i) then (adaptedCBasis L m b : GlobalSpace _ _) else 0)
        else 0 := fun T hT ↦ by
    rw [polyRep_monomial, adaptedGlobalBasis_apply, monomialOp_tprod]
    rcases Finset.mem_powersetCard.mp hT with ⟨_, hTc⟩
    by_cases hTS : T = S.1
    · subst hTS; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      by_cases hall : ∀ i ∈ S.1, b i ≠ m i
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h, coe_adaptedCBasis_apply,
          adaptedGlobalBasis_apply]
        refine congrArg (PiTensorProduct.tprod (ZMod 2)) (funext fun i ↦ ?_)
        by_cases hiS : i ∈ S.1
        · simp only [x, hiS, ↓reduceIte, extDiff_adaptedLocalBasis_inl]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (hall i hiS)
        · simp only [x, hiS, ↓reduceIte]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]; push Not at hall
        obtain ⟨i₀, hi₀S, hi₀m⟩ := hall
        rw [PiTensorProduct.tprod_eq_tprodCoeff_one]
        exact PiTensorProduct.zero_tprodCoeff' (1 : ZMod 2) _ i₀ (by
          simp only [x, hi₀S, ↓reduceIte, extDiff_adaptedLocalBasis_inl, hi₀m])
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hTS]
      obtain ⟨j, hjT, hjS⟩ : ∃ j ∈ T, j ∉ S.1 := by
        by_contra hno; push Not at hno
        exact hTS (Finset.eq_of_subset_of_card_le hno (by rw [hTc, S.2]))
      rw [PiTensorProduct.tprod_eq_tprodCoeff_one]
      exact PiTensorProduct.zero_tprodCoeff' (1 : ZMod 2) _ j (by
        simp only [x, hjT, hjS, ↓reduceIte, extDiff_adaptedLocalBasis_inr])
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦
    absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩) h]
  by_cases hall : ∀ i ∈ S.1, b i ≠ m i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h, ite_eq_left_iff.mpr fun h ↦ absurd hall h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall,
      ite_eq_right_iff.mpr fun h ↦ absurd h hall, Submodule.coe_zero]

private lemma monomialOp_singleton_adaptedSector {p q L : ℕ} [NeZero L] (m : Fin p → Fin L)
    {I : Finset (Fin p)} (hI : I.card = q + 1) {a : Fin p} (ha : a ∈ I) (b : Fin p → Fin L) :
    monomialOp (fun _ : Fin p ↦ rep1DCode L) {a}
        (adaptedSectorBasis L m I b : GlobalSpace _ _) =
      if b a ≠ m a then (adaptedQBasis p q L m
          (⟨I.erase a, by rw [Finset.card_erase_of_mem ha, hI, Nat.add_sub_cancel]⟩, b) :
          GlobalSpace _ _) else 0 := by
  rw [coe_adaptedSectorBasis_apply, adaptedGlobalBasis_apply, monomialOp_tprod]
  by_cases hba : b a = m a
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd hba h, PiTensorProduct.tprod_eq_tprodCoeff_one]
    exact PiTensorProduct.zero_tprodCoeff' (1 : ZMod 2) _ a (by
      simp only [Finset.mem_singleton, ha, ↓reduceIte, extDiff_adaptedLocalBasis_inl, hba])
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hba h, coe_adaptedQBasis_apply, adaptedGlobalBasis_apply]
    exact congrArg (PiTensorProduct.tprod (ZMod 2)) (funext fun i ↦ by
      by_cases hia : i = a
      · subst hia
        simp only [Finset.mem_singleton, ↓reduceIte, ite_eq_left ha, extDiff_adaptedLocalBasis_inl,
          ite_eq_right hba, Finset.notMem_erase]
      · simp [hia, Finset.mem_erase])

/-- Action of `fractonBranch` on `adaptedSectorBasis L m I b`. -/
theorem branchMap_adaptedSectorBasis {p q L : ℕ} [NeZero L] (m : Fin p → Fin L)
    {I : Finset (Fin p)} (hI : I.card = q + 1) {a a' : Fin p} (ha : a ∈ I) (ha' : a' ∈ I)
    (b : Fin p → Fin L) :
    ((fractonBranch hI ha ha').branchMap (fun _ : Fin p ↦ rep1DCode L)
        ⟨(adaptedSectorBasis L m I b : GlobalSpace _ _), by
          rw [BootstrapBranch.domain_def, fractonBranch_support]
          exact (adaptedSectorBasis L m I b).2⟩ :
        tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q) =
      (if b a ≠ m a then adaptedQBasis p q L m
          (⟨I.erase a, by rw [Finset.card_erase_of_mem ha, hI, Nat.add_sub_cancel]⟩, b) else 0) +
        (if b a' ≠ m a' then adaptedQBasis p q L m
          (⟨I.erase a', by rw [Finset.card_erase_of_mem ha', hI, Nat.add_sub_cancel]⟩, b)
        else 0) := by
  apply Subtype.ext
  rw [BootstrapBranch.coe_branchMap_apply, fractonBranch_poly, map_add, LinearMap.add_apply,
    polyRep_delta, polyRep_delta, Submodule.coe_add,
    monomialOp_singleton_adaptedSector m hI ha b, monomialOp_singleton_adaptedSector m hI ha' b]
  by_cases ha1 : b a ≠ m a <;> by_cases ha2 : b a' ≠ m a' <;> simp [ha1, ha2]

private abbrev hRepQIdx (p q L : ℕ) (m : Fin p → Fin L) : Type :=
  {Sb : {S : Finset (Fin p) // S.card = q} × (Fin p → Fin L) //
    (∀ j ∉ Sb.1.1, Sb.2 j = m j) ∧ ∃ i ∈ Sb.1.1, Sb.2 i = m i}

/-- Explicit logical representative complement `H_rep(m)` inside `tpChainGroup q`. -/
noncomputable def hRepQGlobal (p q L : ℕ) [NeZero L] (m : Fin p → Fin L) :
    Submodule (ZMod 2)
      (tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q) :=
  Submodule.span (ZMod 2) (Set.range fun Sb : hRepQIdx p q L m ↦ adaptedQBasis p q L m Sb.1)

/-- Definitional unfolding of `hRepQGlobal`. -/
theorem hRepQGlobal_def (p q L : ℕ) [NeZero L] (m : Fin p → Fin L) :
    hRepQGlobal p q L m = Submodule.span (ZMod 2)
      (Set.range fun Sb : {Sb : {S : Finset (Fin p) // S.card = q} × (Fin p → Fin L) //
          (∀ j ∉ Sb.1.1, Sb.2 j = m j) ∧ ∃ i ∈ Sb.1.1, Sb.2 i = m i} ↦
        adaptedQBasis p q L m Sb.1) := (rfl)

/-- Explicit logical representative complement `H_rep(m)` in `TPBasisIdx ... q → ZMod 2`. -/
noncomputable def hRepQSubspace (p q L : ℕ) [NeZero L] (m : Fin p → Fin L) :
    TauCeti.LinearCode (ZMod 2)
      (TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q) :=
  (hRepQGlobal p q L m).map
    (tpChainGroupEquiv (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q).toLinearMap

/-- Definitional unfolding of `hRepQSubspace`. -/
theorem hRepQSubspace_def (p q L : ℕ) [NeZero L] (m : Fin p → Fin L) :
    hRepQSubspace p q L m = (hRepQGlobal p q L m).map
      (tpChainGroupEquiv (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q).toLinearMap := (rfl)

/-- Membership characterization of `hRepQGlobal p q L m` via `adaptedQBasis` coordinates. -/
theorem mem_hRepQGlobal_iff {p q L : ℕ} [NeZero L] (m : Fin p → Fin L)
    (v : tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q) :
    v ∈ hRepQGlobal p q L m ↔
      ∀ S b, ¬ ((∀ j ∉ S.1, b j = m j) ∧ ∃ i ∈ S.1, b i = m i) →
        (adaptedQBasis p q L m).repr v (S, b) = 0 := by
  classical
  have hs : hRepQGlobal p q L m = Submodule.span (ZMod 2) ((adaptedQBasis p q L m) ''
      {Sb | (∀ j ∉ Sb.1.1, Sb.2 j = m j) ∧ ∃ i ∈ Sb.1.1, Sb.2 i = m i}) := by
    rw [hRepQGlobal]; congr 1; ext y
    simp only [Set.mem_range, Subtype.exists, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, h, hy⟩ ↦ ⟨x, h, hy⟩, fun ⟨x, h, hy⟩ ↦ ⟨x, h, hy⟩⟩
  rw [hs, Basis.mem_span_image (adaptedQBasis p q L m)]
  refine ⟨fun h S b hn ↦ by_contra fun hnz ↦ hn (h (Finsupp.mem_support_iff.mpr hnz)),
    fun h ⟨S, b⟩ hnz ↦ by_contra fun hn ↦ (Finsupp.mem_support_iff.mp hnz) (h S b hn)⟩

/-- Exact dimension of `hRepQGlobal`: `Nat.choose p q * (L ^ q - (L - 1) ^ q)`. -/
theorem finrank_hRepQGlobal (p q L : ℕ) [NeZero L] (m : Fin p → Fin L) :
    Module.finrank (ZMod 2) (hRepQGlobal p q L m) = Nat.choose p q * (L ^ q - (L - 1) ^ q) := by
  classical
  rw [hRepQGlobal]
  change Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range (⇑(adaptedQBasis p q L m) ∘ Subtype.val))) = _
  rw [finrank_span_eq_card
    ((adaptedQBasis p q L m).linearIndependent.comp Subtype.val Subtype.val_injective)]
  let e : hRepQIdx p q L m ≃
      Σ S : {S : Finset (Fin p) // S.card = q}, {f : ↑S.1 → Fin L // ∃ i : ↑S.1, f i = m i.1} :=
    { toFun := fun ⟨⟨S, b⟩, h⟩ ↦ ⟨S, ⟨fun i ↦ b i.1,
        let ⟨i, hi, him⟩ := h.2; ⟨⟨i, hi⟩, him⟩⟩⟩
      invFun := fun ⟨S, f⟩ ↦ ⟨⟨S, fun i ↦ if hi : i ∈ S.1 then f.1 ⟨i, hi⟩ else m i⟩,
        ⟨fun j hj ↦ by simp [hj], let ⟨⟨i, hi⟩, him⟩ := f.2; ⟨i, hi, by simp [hi, him]⟩⟩⟩
      left_inv := fun ⟨⟨S, b⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl (funext fun i ↦ by
        by_cases hi : i ∈ S.1
        · simp [hi]
        · dsimp only; rw [dite_eq_right hi]; exact (h.1 i hi).symm))
      right_inv := fun ⟨S, f⟩ ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun ⟨i, hi⟩ ↦ by
        simp [hi]))) }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hfib : ∀ S : {S : Finset (Fin p) // S.card = q},
      Fintype.card {f : ↑S.1 → Fin L // ∃ i : ↑S.1, f i = m i.1} = L ^ q - (L - 1) ^ q := fun S ↦ by
    let ec : {f : ↑S.1 → Fin L // ¬ ∃ i : ↑S.1, f i = m i.1} ≃
        Π i : ↑S.1, {u : Fin L // u ≠ m i.1} :=
      { toFun := fun ⟨f, hf⟩ i ↦ ⟨f i, fun h ↦ hf ⟨i, h⟩⟩
        invFun := fun g ↦ ⟨fun i ↦ (g i).1, fun ⟨i, hi⟩ ↦ (g i).2 hi⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hle : Fintype.card {f : ↑S.1 → Fin L // ∃ i : ↑S.1, f i = m i.1} ≤ L ^ q :=
      (Fintype.card_subtype_le _).trans (by
        rw [Fintype.card_fun, Fintype.card_coe, S.2, Fintype.card_fin])
    have hc : Fintype.card {f : ↑S.1 → Fin L // ∃ i : ↑S.1, f i = m i.1} +
        Fintype.card (Π i : ↑S.1, {u : Fin L // u ≠ m i.1}) = L ^ q := by
      have hp := Fintype.card_subtype_compl (fun f : ↑S.1 → Fin L ↦ ∃ i : ↑S.1, f i = m i.1)
      rw [Fintype.card_congr ec, Fintype.card_fun, Fintype.card_coe, S.2, Fintype.card_fin] at hp
      omega
    have hcomp : ∀ i : ↑S.1, Fintype.card {u : Fin L // u ≠ m i.1} = L - 1 := fun i ↦ by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    rw [Fintype.card_pi] at hc
    simp_rw [hcomp, Finset.prod_const, Finset.card_univ, Fintype.card_coe, S.2] at hc
    omega
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin,
    smul_eq_mul]

/-- Exact dimension of `hRepQSubspace`: `Nat.choose p q * (L ^ q - (L - 1) ^ q)`. -/
theorem finrank_hRepQSubspace (p q L : ℕ) [NeZero L] (m : Fin p → Fin L) :
    Module.finrank (ZMod 2) (hRepQSubspace p q L m) = Nat.choose p q * (L ^ q - (L - 1) ^ q) := by
  rw [hRepQSubspace_def,
    (Submodule.equivMapOfInjective _ (LinearEquiv.injective _) _).symm.finrank_eq,
    finrank_hRepQGlobal]

private def avoidSet {p L : ℕ} (m b : Fin p → Fin L) : Finset (Fin p) :=
  Finset.univ.filter fun i ↦ b i ≠ m i

private lemma mem_avoidSet_iff {p L : ℕ} {m b : Fin p → Fin L} {i : Fin p} :
    i ∈ avoidSet m b ↔ b i ≠ m i := by simp [avoidSet]

private noncomputable def avoidSumLin {p q L : ℕ} [NeZero L] (m b : Fin p → Fin L) :
    tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ S : {S : Finset (Fin p) // S.card = q},
    if S.1 ⊆ avoidSet m b then (adaptedQBasis p q L m).repr v (S, b) else 0
  map_add' u v := by
    classical
    simp only [map_add, Finsupp.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
  map_smul' r v := by
    classical
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp

/-- Coordinate characterization of `ker ∂₁` (`(p, q, 0)`) in `adaptedQBasis p q L m`. -/
theorem mem_ker_qbpBoundary1_Q_iff {p q L : ℕ} [NeZero L] (m : Fin p → Fin L)
    (v : tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q) :
    v ∈ LinearMap.ker (qbpBoundary1 (fun _ : Fin p ↦ rep1DCode L) q 0 (Nat.zero_le q)) ↔
      (∀ (S : {S : Finset (Fin p) // S.card = q}) (b : Fin p → Fin L),
        S.1 = (Finset.univ.filter fun i : Fin p ↦ b i ≠ m i) →
          (adaptedQBasis p q L m).repr v (S, b) = 0) ∧
      (∀ b : Fin p → Fin L, q < (Finset.univ.filter fun i : Fin p ↦ b i ≠ m i).card →
        ∑ S : {S : Finset (Fin p) // S.card = q},
          (if S.1 ⊆ (Finset.univ.filter fun i : Fin p ↦ b i ≠ m i) then
            (adaptedQBasis p q L m).repr v (S, b) else 0) = 0) := by
  classical
  change _ ↔ (∀ (S : {S : Finset (Fin p) // S.card = q}) (b : Fin p → Fin L),
      S.1 = avoidSet m b → (adaptedQBasis p q L m).repr v (S, b) = 0) ∧
    (∀ b : Fin p → Fin L, q < (avoidSet m b).card → avoidSumLin m b v = 0)
  let d1 := qbpBoundary1 (fun _ : Fin p ↦ rep1DCode L) q 0 (Nat.zero_le q)
  have hd1_b : ∀ b : Fin p → Fin L,
      (adaptedCBasis L m).repr (d1 v) b = avoidSumLin m b v := fun b ↦ by
    change _ = ∑ S : {S : Finset (Fin p) // S.card = q},
      if S.1 ⊆ avoidSet m b then (adaptedQBasis p q L m).repr v (S, b) else 0
    conv_lhs => rw [← (adaptedQBasis p q L m).sum_repr v, Fintype.sum_prod_type_right,
      ← Module.Basis.coord_apply, map_sum, map_sum]
    rw [Finset.sum_eq_single b]
    · dsimp only [d1]
      simp_rw [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply,
        qbpBoundary1_adaptedQBasis]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hsub : S.1 ⊆ avoidSet m b
      · have hall : ∀ i ∈ S.1, b i ≠ m i := fun i hi ↦ mem_avoidSet_iff.mp (hsub hi)
        rw [ite_eq_left hall, ite_eq_left hsub, Basis.repr_self, Finsupp.single_apply,
          ite_eq_left rfl, mul_one]
      · have nhall : ¬ ∀ i ∈ S.1, b i ≠ m i := fun h ↦ hsub fun i hi ↦ mem_avoidSet_iff.mpr (h i hi)
        rw [ite_eq_right nhall, ite_eq_right hsub, LinearEquiv.map_zero,
          Finsupp.zero_apply, mul_zero]
    · intro b' _ hbb'
      dsimp only [d1]
      simp_rw [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply,
        qbpBoundary1_adaptedQBasis]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      split_ifs
      · rw [Basis.repr_self, Finsupp.single_apply, ite_eq_right hbb', mul_zero]
      · rw [LinearEquiv.map_zero, Finsupp.zero_apply, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ b) hm
  have hker : v ∈ LinearMap.ker d1 ↔ ∀ b, avoidSumLin m b v = 0 := by
    rw [LinearMap.mem_ker, ← (adaptedCBasis L m).repr.map_eq_zero_iff, Finsupp.ext_iff]
    simp_rw [hd1_b, Finsupp.zero_apply]
  rw [hker]
  refine ⟨fun h ↦ ⟨fun S b hSeq ↦ ?_, fun b _ ↦ h b⟩, fun ⟨h1, h2⟩ b ↦ ?_⟩
  · have hb : ∑ S' : {S : Finset (Fin p) // S.card = q},
        (if S'.1 ⊆ avoidSet m b then (adaptedQBasis p q L m).repr v (S', b) else 0) = 0 := h b
    rw [Finset.sum_eq_single S] at hb
    · simpa [hSeq] using hb
    · intro S' _ hne
      have hn : ¬ S'.1 ⊆ avoidSet m b := fun hs ↦
        hne (Subtype.ext (Finset.eq_of_subset_of_card_le (hSeq ▸ hs) (by rw [S.2, S'.2])))
      simp [hn]
    · intro hm; exact absurd (Finset.mem_univ S) hm
  · change ∑ S : {S : Finset (Fin p) // S.card = q},
      (if S.1 ⊆ avoidSet m b then (adaptedQBasis p q L m).repr v (S, b) else 0) = 0
    rcases lt_trichotomy (avoidSet m b).card q with hlt | heq | hgt
    · exact Finset.sum_eq_zero fun S _ ↦ by
        have hn : ¬ S.1 ⊆ avoidSet m b := fun hs ↦
          by have := Finset.card_le_card hs; rw [S.2] at this; omega
        simp [hn]
    · exact Finset.sum_eq_zero fun S _ ↦ by
        by_cases hs : S.1 ⊆ avoidSet m b
        · simp [hs, h1 S b (Finset.eq_of_subset_of_card_le hs (by rw [S.2, heq]))]
        · simp [hs]
    · exact h2 b hgt

private lemma zmod2_add_cancel_tp {p q L : ℕ}
    (x y z : tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q) :
    (x + y) + (y + z) = x + z := by
  have hy : y + y = 0 := by
    rw [← one_smul (ZMod 2) y, ← add_smul, show (1 + 1 : ZMod 2) = 0 by decide, zero_smul]
  rw [add_assoc, ← add_assoc y y z, hy, zero_add]

private lemma map_subtype_of_subset_finp {p : ℕ} {B s : Finset (Fin p)} (hsB : s ⊆ B) :
    (s.subtype (· ∈ B)).map (Function.Embedding.subtype _) = s := by
  ext x; simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
    Subtype.exists]
  exact ⟨fun ⟨a, _, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x, hsB hx, hx, rfl⟩⟩

/-- Coordinate characterization of `im ∂₂` (`(p, q, 0)`) in `adaptedQBasis p q L m`. -/
theorem mem_imD2Q_iff {p q L : ℕ} [NeZero L] (m : Fin p → Fin L) (_hq : 1 ≤ q)
    (v : tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q) :
    v ∈ (⨆ l : FractonBranchIdx p q,
        LinearMap.range ((fractonBranches p q l).branchMap (fun _ : Fin p ↦ rep1DCode L))) ↔
      (∀ S b, (∀ j ∉ S.1, b j = m j) → (adaptedQBasis p q L m).repr v (S, b) = 0) ∧
      (∀ b : Fin p → Fin L, q < (Finset.univ.filter fun i : Fin p ↦ b i ≠ m i).card →
        ∑ S : {S : Finset (Fin p) // S.card = q},
          (if S.1 ⊆ (Finset.univ.filter fun i : Fin p ↦ b i ≠ m i) then
            (adaptedQBasis p q L m).repr v (S, b) else 0) = 0) := by
  classical
  let C := fun _ : Fin p ↦ rep1DCode L
  let imD2 := ⨆ l : FractonBranchIdx p q, LinearMap.range ((fractonBranches p q l).branchMap C)
  let Good : Submodule (ZMod 2) _ :=
    (⨅ (S : {S : Finset (Fin p) // S.card = q}) (b : Fin p → Fin L) (_ : ∀ j ∉ S.1, b j = m j),
      LinearMap.ker ((adaptedQBasis p q L m).coord (S, b))) ⊓
    (⨅ (b : Fin p → Fin L) (_ : q < (avoidSet m b).card),
      LinearMap.ker (avoidSumLin (p := p) (q := q) m b))
  have hGood : ∀ w, w ∈ Good ↔
      (∀ S b, (∀ j ∉ S.1, b j = m j) → (adaptedQBasis p q L m).repr w (S, b) = 0) ∧
      (∀ b : Fin p → Fin L, q < (avoidSet m b).card → avoidSumLin m b w = 0) := fun w ↦ by
    simp [Good, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  change _ ↔ (∀ S b, (∀ j ∉ S.1, b j = m j) → (adaptedQBasis p q L m).repr v (S, b) = 0) ∧
    (∀ b : Fin p → Fin L, q < (avoidSet m b).card → avoidSumLin m b v = 0)
  rw [← hGood v]
  constructor
  · intro hv
    have hle : imD2 ≤ Good := by
      refine iSup_le fun ⟨⟨I, hI⟩, j⟩ ↦ ?_
      rintro _ ⟨u, rfl⟩
      let a := fractonPivot hI; let a' := j.1
      have haI : a ∈ I := fractonPivot_mem hI; have ha'I : a' ∈ I := (Finset.mem_sdiff.mp j.2).1
      have hu_mem : u.1 ∈ sectorSubmodule (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) I :=
        (congrArg (fun S : Submodule (ZMod 2) _ ↦ u.1 ∈ S)
          ((BootstrapBranch.domain_def _ _ _).trans
            (congrArg (sectorSubmodule (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L))
              (fractonBranches_support p q ⟨⟨I, hI⟩, j⟩)))).mp u.2
      let u₀ : sectorSubmodule (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) I := ⟨u.1, hu_mem⟩
      have hu_sum : u.1 = ∑ b, (adaptedSectorBasis L m I).repr u₀ b •
          (adaptedSectorBasis L m I b : GlobalSpace _ _) := by
        have h := (congrArg Subtype.val ((adaptedSectorBasis L m I).sum_repr u₀)).symm
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h
        exact h
      have hbr_eq : (fractonBranches p q ⟨⟨I, hI⟩, j⟩).branchMap C u =
          ∑ b : Fin p → Fin L, (adaptedSectorBasis L m I).repr u₀ b •
            ((if b a ≠ m a then adaptedQBasis p q L m
                (⟨I.erase a, by rw [Finset.card_erase_of_mem haI, hI, Nat.add_sub_cancel]⟩, b)
              else 0) +
             (if b a' ≠ m a' then adaptedQBasis p q L m
                (⟨I.erase a', by rw [Finset.card_erase_of_mem ha'I, hI, Nat.add_sub_cancel]⟩, b)
              else 0)) := Subtype.ext <| by
        rw [BootstrapBranch.coe_branchMap_apply, fractonBranches_poly, hu_sum, map_sum,
          Submodule.coe_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [map_smul, Submodule.coe_smul_of_tower]
        exact congrArg (_ • ·) <| by
          simpa [BootstrapBranch.coe_branchMap_apply, fractonBranch_poly] using
            congrArg Subtype.val (branchMap_adaptedSectorBasis m hI haI ha'I b)
      rw [hbr_eq]
      refine Good.sum_mem fun b _ ↦ Good.smul_mem _
        ((hGood _).mpr ⟨fun S b₀ hfix ↦ ?_, fun b₀ _ ↦ ?_⟩)
      · have ht : ∀ {c : Fin p} (hc : c ∈ I), (adaptedQBasis p q L m).repr
            (if b c ≠ m c then adaptedQBasis p q L m
              (⟨I.erase c, by rw [Finset.card_erase_of_mem hc, hI, Nat.add_sub_cancel]⟩, b) else 0)
            (S, b₀) = 0 := fun {c} hc ↦ by
          by_cases hbc : b c ≠ m c
          · rw [ite_eq_left hbc, Basis.repr_self, Finsupp.single_apply]
            split_ifs with hp
            · obtain ⟨hSeq, rfl⟩ := Prod.mk.inj hp
              exact absurd (hfix c (congrArg Subtype.val hSeq ▸ Finset.notMem_erase c I)) hbc
            · rfl
          · simp [hbc]
        rw [map_add, Finsupp.add_apply, ht haI, ht ha'I, add_zero]
      · have hs : ∀ {c : Fin p} (hc : c ∈ I), avoidSumLin m b₀
            (if b c ≠ m c then adaptedQBasis p q L m
                (⟨I.erase c, by rw [Finset.card_erase_of_mem hc, hI, Nat.add_sub_cancel]⟩, b)
              else 0) =
            if b = b₀ ∧ I ⊆ avoidSet m b₀ then 1 else 0 := fun {c} hc ↦ by
          change ∑ S : {S : Finset (Fin p) // S.card = q}, _ = _
          by_cases hcond : b = b₀ ∧ I ⊆ avoidSet m b₀
          · rcases hcond with ⟨rfl, hIB⟩
            have hbc : b c ≠ m c := mem_avoidSet_iff.mp (hIB hc)
            let Sc : {S : Finset (Fin p) // S.card = q} :=
              ⟨I.erase c, by rw [Finset.card_erase_of_mem hc, hI, Nat.add_sub_cancel]⟩
            rw [ite_eq_left hbc, ite_eq_left ⟨rfl, hIB⟩, Finset.sum_eq_single Sc]
            · rw [ite_eq_left ((Finset.erase_subset c I).trans hIB), Basis.repr_self,
                Finsupp.single_eq_same]
            · intro S _ hne
              by_cases h1 : S.1 ⊆ avoidSet m b
              · rw [ite_eq_left h1, Basis.repr_self, Finsupp.single_apply,
                  ite_eq_right (fun hp ↦ hne (Prod.mk.inj hp).1.symm)]
              · exact ite_eq_right h1
            · intro hm; exact absurd (Finset.mem_univ Sc) hm
          · rw [ite_eq_right hcond]
            refine Finset.sum_eq_zero fun S _ ↦ ?_
            split_ifs with hsub hbc
            · rw [Basis.repr_self, Finsupp.single_apply]; split_ifs with hp
              · obtain ⟨hSeq, rfl⟩ := Prod.mk.inj hp
                have hIB : I ⊆ avoidSet m b := fun x hx ↦ if hxc : x = c then
                  hxc ▸ mem_avoidSet_iff.mpr hbc else
                  ((congrArg Subtype.val hSeq).symm ▸ hsub) (Finset.mem_erase.mpr ⟨hxc, hx⟩)
                exact absurd ⟨rfl, hIB⟩ hcond
              · rfl
            · simp
            · rfl
        rw [map_add, hs haI, hs ha'I]; split_ifs <;> simp [CharTwo.add_self_eq_zero]
    exact hle hv
  · intro hv; obtain ⟨h1, h2⟩ := (hGood v).mp hv
    have hbr_mem : ∀ {I : Finset (Fin p)} (hI : I.card = q + 1) {a a' : Fin p} (ha : a ∈ I)
        (ha' : a' ∈ I) (b : Fin p → Fin L),
        (if b a ≠ m a then adaptedQBasis p q L m
            (⟨I.erase a, by rw [Finset.card_erase_of_mem ha, hI, Nat.add_sub_cancel]⟩, b) else 0) +
        (if b a' ≠ m a' then adaptedQBasis p q L m
            (⟨I.erase a', by rw [Finset.card_erase_of_mem ha', hI, Nat.add_sub_cancel]⟩, b)
          else 0) ∈ imD2 := fun {I} hI {a} {a'} ha ha' b ↦ by
      let br := fractonBranch hI ha ha'
      have hbr_eq : br = branchOfSol (by omega : q < I.card)
          (fractonBranch_mem_solSpace hI ha ha') :=
        BootstrapBranch.ext (by simp [br]) (by simp [br])
      rw [← branchMap_adaptedSectorBasis m hI ha ha' b]
      exact (hbr_eq ▸ solSpace_branch_range_le_fractonQBPComplex C (by omega : q < I.card)
        (fractonBranch_mem_solSpace hI ha ha')) ⟨_, rfl⟩
    have hadj_mem : ∀ (b : Fin p → Fin L) (S₁ S₂ : {S : Finset (Fin p) // S.card = q}),
        S₁.1 ⊆ avoidSet m b → S₂.1 ⊆ avoidSet m b →
        adaptedQBasis p q L m (S₁, b) + adaptedQBasis p q L m (S₂, b) ∈ imD2 := by
      intro b S₁ S₂ hS₁ hS₂
      let B := avoidSet m b; let emb : ↑B ↪ Fin p := Function.Embedding.subtype _
      obtain ⟨w⟩ := preconnected_johnsonGraph (↑B) q
        ⟨S₁.1.subtype (· ∈ B), by rw [← Finset.card_map emb, map_subtype_of_subset_finp hS₁, S₁.2]⟩
        ⟨S₂.1.subtype (· ∈ B), by rw [← Finset.card_map emb, map_subtype_of_subset_finp hS₂, S₂.2]⟩
      have hwalk : ∀ {u v : {u : Finset ↑B // u.card = q}}, (johnsonGraph (↑B) q).Walk u v →
          adaptedQBasis p q L m (⟨u.1.map emb, by rw [Finset.card_map, u.2]⟩, b) +
          adaptedQBasis p q L m (⟨v.1.map emb, by rw [Finset.card_map, v.2]⟩, b) ∈ imD2 := by
        intro u v w'; induction w' with
        | @nil x =>
          rw [← one_smul (ZMod 2) (adaptedQBasis p q L m _), ← add_smul,
            show (1 + 1 : ZMod 2) = 0 by decide, zero_smul]; exact imD2.zero_mem
        | @cons x y z hadj _ ih =>
          rw [← zmod2_add_cancel_tp
            (adaptedQBasis p q L m (⟨x.1.map emb, by rw [Finset.card_map, x.2]⟩, b))
            (adaptedQBasis p q L m (⟨y.1.map emb, by rw [Finset.card_map, y.2]⟩, b))
            (adaptedQBasis p q L m (⟨z.1.map emb, by rw [Finset.card_map, z.2]⟩, b))]
          refine imD2.add_mem ?_ ih
          let U := x.1.map emb; let V := y.1.map emb
          have hUc : U.card = q := by rw [Finset.card_map, x.2]
          have hVc : V.card = q := by rw [Finset.card_map, y.2]
          have hUB : U ⊆ B := fun t ht ↦ by obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp ht; exact r.2
          have hVB : V ⊆ B := fun t ht ↦ by obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp ht; exact r.2
          have hint : (U ∩ V).card + 1 = q := by
            rw [← Finset.map_inter, Finset.card_map]; exact (johnsonGraph_adj q x y).mp hadj
          have hIc : (U ∪ V).card = q + 1 := by
            have := Finset.card_union_add_card_inter U V; omega
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by
            rw [Finset.card_sdiff_of_subset Finset.subset_union_left]; omega :
              ((U ∪ V) \ U).card = 1)
          obtain ⟨a', ha'⟩ := Finset.card_eq_one.mp (by
            rw [Finset.card_sdiff_of_subset Finset.subset_union_right]; omega :
              ((U ∪ V) \ V).card = 1)
          have haUV := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).1
          have ha'UV := (Finset.mem_sdiff.mp (ha' ▸ Finset.mem_singleton_self a')).1
          have hUa : (U ∪ V).erase a = U := by
            rw [← Finset.sdiff_singleton_eq_erase, ← ha, Finset.sdiff_sdiff_eq_self
              Finset.subset_union_left]
          have hVa' : (U ∪ V).erase a' = V := by
            rw [← Finset.sdiff_singleton_eq_erase, ← ha', Finset.sdiff_sdiff_eq_self
              Finset.subset_union_right]
          have hbm := hbr_mem hIc haUV ha'UV b
          rw [ite_eq_left (mem_avoidSet_iff.mp ((Finset.union_subset hUB hVB) haUV)),
            ite_eq_left (mem_avoidSet_iff.mp ((Finset.union_subset hUB hVB) ha'UV))] at hbm
          convert hbm using 2
          · exact congrArg (adaptedQBasis p q L m) (Prod.ext (Subtype.ext hUa.symm) rfl)
          · exact congrArg (adaptedQBasis p q L m) (Prod.ext (Subtype.ext hVa'.symm) rfl)
      convert hwalk w using 2 <;> exact congrArg (adaptedQBasis p q L m)
        (Prod.ext (Subtype.ext (map_subtype_of_subset_finp ‹_›).symm) rfl)
    rw [← (adaptedQBasis p q L m).sum_repr v, Fintype.sum_prod_type_right]
    refine imD2.sum_mem fun b _ ↦ ?_
    let B := avoidSet m b
    rw [← Finset.sum_filter_not_add_sum_filter Finset.univ
      (fun S : {S : Finset (Fin p) // S.card = q} ↦ S.1 ⊆ B)]
    refine imD2.add_mem (imD2.sum_mem fun S hS ↦ ?_) ?_
    · obtain ⟨i, hiS, hiB⟩ := Finset.not_subset.mp (Finset.mem_filter.mp hS).2
      have him : b i = m i := by_contra fun hne ↦ hiB (mem_avoidSet_iff.mpr hne)
      by_cases hfix : ∀ j ∉ S.1, b j = m j
      · rw [h1 S b hfix, zero_smul]; exact imD2.zero_mem
      · push Not at hfix; obtain ⟨j, hjS, hjm⟩ := hfix
        have hI : (insert j S.1).card = q + 1 := by rw [Finset.card_insert_of_notMem hjS, S.2]
        have hbm := hbr_mem hI (Finset.mem_insert_self j S.1) (Finset.mem_insert_of_mem hiS) b
        rw [ite_eq_left hjm, ite_eq_right (not_not.mpr him), add_zero] at hbm
        exact imD2.smul_mem _ (by
          convert hbm using 2; exact Prod.ext (Subtype.ext (Finset.erase_insert hjS).symm) rfl)
    · rcases le_or_gt B.card q with hle | hgt
      · refine imD2.sum_mem fun S hS ↦ ?_
        have hSeq : S.1 = B := Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp hS).2
          (by rw [S.2]; exact hle)
        rw [h1 S b fun j hj ↦ by_contra fun hne ↦ (hSeq ▸ hj) (mem_avoidSet_iff.mpr hne),
          zero_smul]
        exact imD2.zero_mem
      · obtain ⟨T₀, hT₀⟩ := Finset.exists_subset_card_eq (by omega : q ≤ B.card)
        let S₀ : {S : Finset (Fin p) // S.card = q} := ⟨T₀, hT₀.2⟩
        let F := Finset.univ.filter fun S : {S : Finset (Fin p) // S.card = q} ↦ S.1 ⊆ B
        have hS₀F : S₀ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀.1⟩
        have hsum0 : ∑ S ∈ F, (adaptedQBasis p q L m).repr v (S, b) = 0 := by
          dsimp only [avoidSumLin] at h2
          simpa [F, B, Finset.sum_filter] using h2 b hgt
        have hS₀_eq : (adaptedQBasis p q L m).repr v (S₀, b) =
            ∑ S ∈ F.erase S₀, (adaptedQBasis p q L m).repr v (S, b) := by
          have hsp := Finset.add_sum_erase F (fun S ↦ (adaptedQBasis p q L m).repr v (S, b)) hS₀F
          rw [hsum0] at hsp
          exact (eq_neg_of_add_eq_zero_left hsp).trans <| by
            rw [← neg_one_smul (ZMod 2), show (-1 : ZMod 2) = 1 by decide, one_smul]
        have hrw : ∑ S ∈ F, (adaptedQBasis p q L m).repr v (S, b) • adaptedQBasis p q L m (S, b) =
            ∑ S ∈ F.erase S₀, (adaptedQBasis p q L m).repr v (S, b) •
              (adaptedQBasis p q L m (S₀, b) + adaptedQBasis p q L m (S, b)) := by
          rw [← Finset.add_sum_erase F _ hS₀F, hS₀_eq, Finset.sum_smul]
          simp_rw [smul_add, Finset.sum_add_distrib]
        change ∑ S ∈ F, _ ∈ imD2; rw [hrw]
        exact imD2.sum_mem fun S hS ↦ imD2.smul_mem _
          (hadj_mem b S₀ S hT₀.1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hS)).2)

/-- Direct-sum splitting `ker ∂₁ = im ∂₂ ⊔ hRepQGlobal` inside `tpChainGroup q` (`1 ≤ q`). -/
theorem ker_qbpBoundary1_Q_eq_imD2_sup_hRep (p q L : ℕ) [NeZero L] (m : Fin p → Fin L)
    (hq : 1 ≤ q) :
    LinearMap.ker (qbpBoundary1 (fun _ : Fin p ↦ rep1DCode L) q 0 (Nat.zero_le q)) =
      (⨆ l : FractonBranchIdx p q,
          LinearMap.range ((fractonBranches p q l).branchMap (fun _ : Fin p ↦ rep1DCode L))) ⊔
        hRepQGlobal p q L m := by
  let C := fun _ : Fin p ↦ rep1DCode L
  let imD2 := ⨆ l : FractonBranchIdx p q, LinearMap.range ((fractonBranches p q l).branchMap C)
  refine le_antisymm (fun v hv ↦ ?_) (sup_le (fun v hv ↦ ?_) (fun v hv ↦ ?_))
  · rw [mem_ker_qbpBoundary1_Q_iff m] at hv
    let h := ∑ Sb : {S : Finset (Fin p) // S.card = q} × (Fin p → Fin L),
      (if (∀ j ∉ Sb.1.1, Sb.2 j = m j) ∧ ∃ i ∈ Sb.1.1, Sb.2 i = m i then
        (adaptedQBasis p q L m).repr v Sb else 0) • adaptedQBasis p q L m Sb
    have hh_repr : ∀ Sb', (adaptedQBasis p q L m).repr h Sb' =
        if (∀ j ∉ Sb'.1.1, Sb'.2 j = m j) ∧ ∃ i ∈ Sb'.1.1, Sb'.2 i = m i then
          (adaptedQBasis p q L m).repr v Sb' else 0 := fun Sb' ↦ by
      dsimp only [h]; rw [← Module.Basis.coord_apply, map_sum, Finset.sum_eq_single Sb']
      · split_ifs <;> simp
      · intro c _ hne; split_ifs <;> simp [hne.symm]
      · intro hm; exact absurd (Finset.mem_univ Sb') hm
    have hh_mem : h ∈ hRepQGlobal p q L m := (mem_hRepQGlobal_iff m h).mpr fun S b hn ↦ by
      rw [hh_repr (S, b), ite_eq_right_iff.mpr fun h' ↦ absurd h' hn]
    have hs_mem : v - h ∈ imD2 := (mem_imD2Q_iff m hq (v - h)).mpr ⟨fun S b hfix ↦ by
      rw [map_sub, Finsupp.sub_apply, hh_repr (S, b)]
      by_cases hex : ∃ i ∈ S.1, b i = m i
      · rw [ite_eq_left ⟨hfix, hex⟩, sub_self]
      · push Not at hex
        have hSeq : S.1 = Finset.univ.filter fun i : Fin p ↦ b i ≠ m i := le_antisymm
          (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hex i hi)
          (fun i hi ↦ by_contra fun hn ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact hi (hfix i hn))
        have hneg : ¬ ((∀ j ∉ S.1, b j = m j) ∧ ∃ i ∈ S.1, b i = m i) := fun ⟨_, i, hi, him⟩ ↦
          hex i hi him
        rw [ite_eq_right hneg, hv.1 S b hSeq, sub_zero], fun b hgt ↦ by
      have hterm : ∀ S : {S : Finset (Fin p) // S.card = q},
          (if S.1 ⊆ (Finset.univ.filter fun i : Fin p ↦ b i ≠ m i) then
            (adaptedQBasis p q L m).repr (v - h) (S, b) else 0) =
          (if S.1 ⊆ (Finset.univ.filter fun i : Fin p ↦ b i ≠ m i) then
            (adaptedQBasis p q L m).repr v (S, b) else 0) := fun S ↦ by
        by_cases hsub : S.1 ⊆ Finset.univ.filter fun i : Fin p ↦ b i ≠ m i
        · have hall : ∀ i ∈ S.1, b i ≠ m i := fun i hi ↦ by
            have := hsub hi
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
          have hneg : ¬ ((∀ j ∉ S.1, b j = m j) ∧ ∃ i ∈ S.1, b i = m i) :=
            fun ⟨_, i, hi, him⟩ ↦ hall i hi him
          rw [ite_eq_left hsub, ite_eq_left hsub, map_sub, Finsupp.sub_apply, hh_repr (S, b),
            ite_eq_right hneg, sub_zero]
        · rw [ite_eq_right hsub, ite_eq_right hsub]
      simp_rw [hterm]; exact hv.2 b hgt⟩
    rw [← sub_add_cancel v h]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hs_mem) (Submodule.mem_sup_right hh_mem)
  · rw [mem_imD2Q_iff m hq] at hv; rw [mem_ker_qbpBoundary1_Q_iff m]
    exact ⟨fun S b hSeq ↦ hv.1 S b fun j hj ↦ by_contra fun hn ↦
      hj (hSeq ▸ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hn), hv.2⟩
  · rw [mem_hRepQGlobal_iff] at hv; rw [mem_ker_qbpBoundary1_Q_iff m]
    refine ⟨fun S b hSeq ↦ hv S b fun ⟨_, i, hiS, him⟩ ↦ by
        have hiF : i ∈ Finset.univ.filter fun i : Fin p ↦ b i ≠ m i := hSeq ▸ hiS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiF
        exact hiF him,
      fun b _ ↦ Finset.sum_eq_zero fun S _ ↦ ?_⟩
    split_ifs with hsub
    · exact hv S b fun ⟨_, i, hiS, him⟩ ↦ by
        have hiF : i ∈ Finset.univ.filter fun i : Fin p ↦ b i ≠ m i := hsub hiS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiF
        exact hiF him
    · rfl

/-- Disjointness of `im ∂₂` and `hRepQGlobal p q L m` inside `tpChainGroup q`. -/
theorem disjoint_imD2Q_hRepQGlobal (p q L : ℕ) [NeZero L] (m : Fin p → Fin L) (hq : 1 ≤ q) :
    Disjoint
      (⨆ l : FractonBranchIdx p q,
        LinearMap.range ((fractonBranches p q l).branchMap (fun _ : Fin p ↦ rep1DCode L)))
      (hRepQGlobal p q L m) := by
  rw [Submodule.disjoint_def]; intro v hvD hvH
  rw [mem_imD2Q_iff m hq] at hvD; rw [mem_hRepQGlobal_iff] at hvH
  apply (adaptedQBasis p q L m).repr.injective; rw [map_zero]; ext ⟨S, b⟩
  simp only [Finsupp.zero_apply]
  by_cases hfix : ∀ j ∉ S.1, b j = m j
  · exact hvD.1 S b hfix
  · exact hvH S b fun ⟨h1, _⟩ ↦ hfix h1

/-- Identification of `(qbpPQ0Code p q L).zNormalizerCode` as the `tpChainGroupEquiv` image of
`LinearMap.ker ∂₁`. -/
theorem zNormalizerCode_qbpPQ0Code_eq_map (p q L : ℕ) [NeZero L] :
    (qbpPQ0Code p q L).zNormalizerCode =
      (LinearMap.ker (qbpBoundary1 (fun _ : Fin p ↦ rep1DCode L) q 0 (Nat.zero_le q))).map
        (tpChainGroupEquiv (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) q).toLinearMap := by
  rw [qbpPQ0Code_def, ForkComplex.toCSSCode_zNormalizerCode]; ext y
  simp only [fractonQBPComplex_d1, LinearMap.mem_ker, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.map_eq_zero_iff, Submodule.mem_map,
    ← tpChainGroupEquiv_def]
  exact ⟨fun hy ↦ ⟨(tpChainGroupEquiv _ _ q).symm y, hy,
      (tpChainGroupEquiv _ _ q).apply_symm_apply y⟩,
    fun ⟨x, hx, he⟩ ↦ by rw [← he]; simpa using hx⟩

/-- Direct-sum splitting `zNormalizerCode = zStabilizerCode ⊔ hRepQSubspace p q L m`. -/
theorem zNormalizerCode_qbpPQ0Code_eq_zStabilizer_sup_hRep (p q L : ℕ) [NeZero L]
    (m : Fin p → Fin L) (hq : 1 ≤ q) :
    (qbpPQ0Code p q L).zNormalizerCode =
      (qbpPQ0Code p q L).zStabilizerCode ⊔ hRepQSubspace p q L m := by
  rw [zNormalizerCode_qbpPQ0Code_eq_map, qbpPQ0Code_def, zStabilizerCode_fractonQBPComplex_eq_map,
    hRepQSubspace_def, ker_qbpBoundary1_Q_eq_imD2_sup_hRep p q L m hq, Submodule.map_sup,
    tpChainGroupEquiv_def]

/-- Disjointness of `(qbpPQ0Code p q L).zStabilizerCode` and `hRepQSubspace p q L m`. -/
theorem disjoint_qbpPQ0Code_zStabilizer_hRepQ (p q L : ℕ) [NeZero L]
    (m : Fin p → Fin L) (hq : 1 ≤ q) :
    Disjoint (qbpPQ0Code p q L).zStabilizerCode (hRepQSubspace p q L m) := by
  rw [qbpPQ0Code_def, zStabilizerCode_fractonQBPComplex_eq_map, hRepQSubspace_def,
    ← tpChainGroupEquiv_def, Submodule.disjoint_def]
  rintro y ⟨xS, hxS, rfl⟩ ⟨xH, hxH, hx_eq⟩
  have h0 : xS = 0 := (Submodule.disjoint_def.mp (disjoint_imD2Q_hRepQGlobal p q L m hq)) xS hxS
    (((tpChainGroupEquiv _ _ q).injective hx_eq.symm) ▸ hxH)
  simp [h0]

private noncomputable def complQuotEquiv {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (S H N : Submodule K V) (hsup : N = S ⊔ H) (hdisj : Disjoint S H) :
    H ≃ₗ[K] (N ⧸ S.comap N.subtype) := by
  let V' := S.comap N.subtype; have hHle : H ≤ N := hsup ▸ le_sup_right
  refine LinearEquiv.ofBijective
    { toFun := fun x ↦ V'.mkQ ⟨x.1, hHle x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ⟨fun x y hxy ↦ Subtype.ext (sub_eq_zero.mp ((Submodule.disjoint_def.mp hdisj) _
      ((Submodule.Quotient.mk_eq_zero V').mp
        (show V'.mkQ ⟨x.1 - y.1, hHle (H.sub_mem x.2 y.2)⟩ = 0 from by
          change V'.mkQ (⟨x.1, hHle x.2⟩ - ⟨y.1, hHle y.2⟩) = 0
          rw [map_sub, sub_eq_zero]; exact hxy))
      (H.sub_mem x.2 y.2))),
    fun q' ↦ by
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective V' q'
      obtain ⟨s, hs, h, hh, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ hx)
      exact ⟨⟨h, hh⟩,
        ((Submodule.Quotient.eq V').mpr (by change s + h - h ∈ S; simpa using hs)).symm⟩⟩

/-- **Exact logical dimension of `(p, q, 0)` QBP code** (`1 ≤ q`, `NeZero L`):
`Nat.choose p q * (L ^ q - (L - 1) ^ q)` (`QBP20260129.tex:265`). -/
theorem qbpPQ0Code_logicalDim (p q L : ℕ) [NeZero L] (hq : 1 ≤ q) :
    (qbpPQ0Code p q L).logicalDim = Nat.choose p q * (L ^ q - (L - 1) ^ q) := by
  let m : Fin p → Fin L := fun _ ↦ 0
  rw [(qbpPQ0Code_commutes p q L).logicalDim_eq_finrank_quotient,
    ← (complQuotEquiv _ _ _ (zNormalizerCode_qbpPQ0Code_eq_zStabilizer_sup_hRep p q L m hq)
      (disjoint_qbpPQ0Code_zStabilizer_hRepQ p q L m hq)).finrank_eq, finrank_hRepQSubspace]

/-- **Exact logical dimension of dual `[p - q - 1, p - q, p - q + 1, p]` TD code** (`1 ≤ q < p`):
`Nat.choose p q * (L ^ q - (L - 1) ^ q)`. -/
theorem tdCode_step_one_logicalDim (p q L : ℕ) [NeZero L] (hq : 1 ≤ q) (hqp : q < p) :
    (tdCode p L (p - q - 1) (p - q) (p - q + 1)).logicalDim =
      Nat.choose p q * (L ^ q - (L - 1) ^ q) := by
  rw [tdCode_logicalDim_eq_qbpPQ0Code p q L _ _ _ hq hqp rfl rfl rfl,
    qbpPQ0Code_logicalDim p q L hq]

end GeneralPQ0Dimension

end Papers.arxiv_2601_22363
