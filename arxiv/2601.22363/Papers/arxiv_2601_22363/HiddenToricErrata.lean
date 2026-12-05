module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Yuan Li, "Quantum bootstrap product
   codes", arXiv:2601.22363 (v1), https://arxiv.org/abs/2601.22363. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.HypergraphProduct
public import Papers.arxiv_2601_22363.BootstrapFork
import Mathlib.Tactic.FinCases

/-!
# Errata, Sharp Repair, and Embedded 2D Toric Structure for `(p, q, 0)` Fork Branches

Literal restricted-boundary disproof, sharp repair, and embedded 2D hypergraph-product / toric
complex for *Quantum bootstrap product codes* (`arXiv:2601.22363v1`; `QBP20260129.tex:274`):
`hiddenToric_literal_identity_false`, `hiddenToric_repaired_identity`, `hiddenToricBranch`,
`embed2DSlice`, `qbpBoundary1_embed2DSlice`, and `hgp2DComplex`.
-/

public section
namespace Papers.arxiv_2601_22363
open Finset Matrix Module PiTensorProduct QuantumCoding
open scoped TensorProduct

/-! ### 1. Counterexamples, Witnesses, and the `q = 1` Case -/
section Errata
private lemma sum_powersetCard_pred_eq_sum_erase {p q : ℕ} {E : Type*} [AddCommMonoid E]
    (I : Finset (Fin p)) (hI : I.card = q + 1) (f : Finset (Fin p) → E) :
    ∑ S ∈ I.powersetCard q, f S = ∑ s ∈ I, f (I.erase s) := by
  symm; refine sum_bij (fun s _ ↦ I.erase s) (fun s hs ↦ mem_powersetCard.mpr ⟨erase_subset s I,
    by rw [card_erase_of_mem hs, hI]; omega⟩) (fun s₁ hs₁ _ _ h ↦ by_contra fun hne ↦
    notMem_erase s₁ I (h ▸ mem_erase.mpr ⟨hne, hs₁⟩)) (fun S hS ↦ ?_) fun _ _ ↦ rfl
  rcases mem_powersetCard.mp hS with ⟨hSI, hSc⟩
  obtain ⟨s, hs⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hSI, hI, hSc]; omega)
  have hsub := Finset.sdiff_sdiff_eq_self hSI; rw [hs] at hsub
  exact ⟨s, (mem_sdiff.mp (hs ▸ mem_singleton_self s)).1, by rw [← hsub, Finset.erase_eq]⟩

private lemma repaired_identity_aux (p q : ℕ) (I : Finset (Fin p)) (hI : I.card = q + 1)
    (a b : Fin p) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) :
    restrictPoly I (qbpBoundary1Poly p q 0) = (delta p a + delta p b) * monomial (I \ {a, b}) +
        delta p a * delta p b * ∑ r ∈ I \ {a, b}, monomial ((I \ {a, b}).erase r) ∧
      ∀ r ∈ I \ {a, b}, delta p a * delta p b * monomial ((I \ {a, b}).erase r) =
        monomial (I.erase r) := by
  classical
  let J := I \ {a, b}; have ⟨haJ, hbJ⟩ : a ∉ J ∧ b ∉ J := by simp [J]
  have hI_eq : insert a (insert b J) = I := by
    ext x; by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp [J, hxa, hxb, ha, hb]
  have hIa : I.erase a = insert b J := by rw [← hI_eq, erase_insert (by simp [hab, haJ])]
  have hIb : I.erase b = insert a J := by
    rw [← hI_eq, insert_comm, erase_insert (by simp [hab.symm, hbJ])]
  have hEr : ∀ r ∈ J, delta p a * delta p b * monomial (J.erase r) = monomial (I.erase r) := by
    intro r hr; have hrab := (mem_sdiff.mp hr).2
    rw [show I.erase r = insert a (insert b (J.erase r)) by rw [← hI_eq, erase_insert_of_ne
        (fun h ↦ hrab (by simp [h.symm])), erase_insert_of_ne (fun h ↦ hrab (by simp [h.symm]))],
      ← delta_mul_monomial_of_notMem (by simp [hab, haJ]),
      ← delta_mul_monomial_of_notMem (fun h ↦ hbJ (mem_of_mem_erase h)), ← mul_assoc]
  refine ⟨?_, hEr⟩; rw [restrictPoly_qbpBoundary1Poly, Nat.sub_zero, elemSym_def,
    sum_powersetCard_pred_eq_sum_erase I hI monomial, ← add_sum_erase I _ ha,
    ← add_sum_erase (I.erase a) _ (mem_erase.mpr ⟨hab.symm, hb⟩),
    show (I.erase a).erase b = J by rw [hIa, erase_insert hbJ], ← add_assoc, hIa,
    ← delta_mul_monomial_of_notMem hbJ, hIb, ← delta_mul_monomial_of_notMem haJ,
    ← sum_congr rfl hEr, ← mul_sum, add_comm (delta p b * monomial J), ← add_mul]

/-- Disproof of the literal restricted-boundary factorization for `2 ≤ q`. -/
theorem hiddenToric_literal_identity_false (p q : ℕ) (hq : 2 ≤ q) (I : Finset (Fin p))
    (hI : I.card = q + 1) (a b : Fin p) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) :
    restrictPoly I (qbpBoundary1Poly p q 0) ≠ (delta p a + delta p b) * monomial (I \ {a, b}) := by
  classical
  obtain ⟨r, hrJ⟩ := card_pos.mp (by rw [card_sdiff_of_subset
    (insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩), hI, card_pair hab]; omega)
  obtain ⟨hrep, hEr⟩ := repaired_identity_aux p q I hI a b ha hb hab; intro heq
  have h0 : ∑ r' ∈ I \ {a, b}, monomial (I.erase r') = 0 := by
    rw [← sum_congr rfl hEr, ← mul_sum]; exact add_eq_left.mp (hrep.symm.trans heq)
  have hc := congrArg (fun ξ ↦ polyCoeff ξ (I.erase r)) h0
  rw [polyCoeff_zero, polyCoeff_def, ← Basis.coord_apply, map_sum] at hc
  simp_rw [Basis.coord_apply, ← polyCoeff_def, polyCoeff_monomial] at hc
  rw [sum_eq_single r (fun r' hr' hne ↦ ite_eq_right_iff.mpr fun heq' ↦ False.elim (by
    have hm : r' ∈ I.erase r := mem_erase.mpr ⟨hne, (mem_sdiff.mp hr').1⟩
    rw [← heq'] at hm
    exact notMem_erase r' I hm)) (absurd hrJ)] at hc
  simp at hc

/-- Concrete `(3, 2, 0)` counterexample (`p = 3, q = 2, I = univ, a = 0, b = 1`). -/
theorem hiddenToric_xcube_counterexample :
    restrictPoly (Finset.univ : Finset (Fin 3)) (qbpBoundary1Poly 3 2 0) ≠
      (delta 3 0 + delta 3 1) * monomial ((Finset.univ : Finset (Fin 3)) \ {0, 1}) :=
  hiddenToric_literal_identity_false 3 2 (le_refl 2) univ (by decide) 0 1 (by decide) (by decide)
    (by decide)
/-- Non-vacuity witness for the hypotheses of `hiddenToric_literal_identity_false`. -/
theorem hiddenToric_hypotheses_nonvacuous : ∃ (p q : ℕ) (I : Finset (Fin p)) (a b : Fin p),
    2 ≤ q ∧ q < p ∧ I.card = q + 1 ∧ a ∈ I ∧ b ∈ I ∧ a ≠ b :=
  ⟨3, 2, univ, 0, 1, le_refl 2, by decide, by decide, by decide, by decide, by decide⟩
/-- The literal restricted-boundary factorization holds when `q = 1`. -/
theorem hiddenToric_literal_identity_eq_one (p : ℕ) (I : Finset (Fin p)) (hI : I.card = 2)
    (a b : Fin p) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) :
    restrictPoly I (qbpBoundary1Poly p 1 0) = (delta p a + delta p b) * monomial (I \ {a, b}) := by
  have hpair : ({a, b} : Finset (Fin p)) = I := eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩) (by rw [hI, card_pair hab])
  rw [restrictPoly_qbpBoundary1Poly, Nat.sub_zero, elemSym_one, show I \ {a, b} = ∅ by
    rw [← hpair, Finset.sdiff_self], monomial_empty, mul_one, ← hpair, sum_pair hab]
end Errata

/-! ### 2. Sharp Repair, Annihilation over `ZMod 2`, and Fork Branch -/
section SharpRepair
/-- Exact repaired formula for `restrictPoly I (qbpBoundary1Poly p q 0)`. -/
theorem hiddenToric_repaired_identity (p q : ℕ) (I : Finset (Fin p)) (hI : I.card = q + 1)
    (a b : Fin p) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) :
    restrictPoly I (qbpBoundary1Poly p q 0) = (delta p a + delta p b) * monomial (I \ {a, b}) +
      delta p a * delta p b * ∑ r ∈ I \ {a, b}, monomial ((I \ {a, b}).erase r) :=
  (repaired_identity_aux p q I hI a b ha hb hab).1
/-- Exact discrepancy for the `(3, 2, 0)` branch on `Finset.univ`. -/
theorem hiddenToric_xcube_discrepancy :
    restrictPoly (Finset.univ : Finset (Fin 3)) (qbpBoundary1Poly 3 2 0) =
      (delta 3 0 + delta 3 1) * monomial ((Finset.univ : Finset (Fin 3)) \ {0, 1}) +
        delta 3 0 * delta 3 1 := by
  rw [hiddenToric_repaired_identity 3 2 univ (by decide) 0 1 (by decide) (by decide) (by decide),
    show (Finset.univ : Finset (Fin 3)) \ {0, 1} = {2} by decide, sum_singleton, erase_singleton,
    monomial_empty, mul_one]
/-- `(delta p a + delta p b)` annihilates both summands of the repaired boundary polynomial. -/
theorem delta_add_mul_repaired_rhs (p : ℕ) (I : Finset (Fin p)) (a b : Fin p) :
    (delta p a + delta p b) * ((delta p a + delta p b) * monomial (I \ {a, b})) = 0 ∧
      (delta p a + delta p b) * (delta p a * delta p b *
        ∑ r ∈ I \ {a, b}, monomial ((I \ {a, b}).erase r)) = 0 := by
  have hsq : (delta p a + delta p b) * (delta p a + delta p b) = 0 := by
    rw [add_mul, mul_add, mul_add, delta_sq, delta_sq, zero_add, add_zero, delta_comm p b a,
      ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
  have hmul : (delta p a + delta p b) * (delta p a * delta p b) = 0 := by
    rw [add_mul, ← mul_assoc, delta_sq, zero_mul, zero_add, ← mul_assoc, delta_comm p b a,
      mul_assoc, delta_sq, mul_zero]
  exact ⟨by rw [← mul_assoc, hsq, zero_mul], by rw [← mul_assoc _ (delta p a * _), hmul, zero_mul]⟩
/-- Valid `(p, q, 0)` bootstrap branch `delta p a + delta p b` supported on `I`. -/
noncomputable def hiddenToricBranch (p q : ℕ) (I : Finset (Fin p)) (hI : I.card = q + 1)
    (a b : Fin p) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) : BootstrapBranch p q 0 where
  support := I; poly := delta p a + delta p b; support_card_gt := by omega
  mem_supportSubalg := Submodule.add_mem _
    (by simpa using (monomial_mem_supportSubalg_iff I {a}).mpr (singleton_subset_iff.mpr ha))
    (by simpa using (monomial_mem_supportSubalg_iff I {b}).mpr (singleton_subset_iff.mpr hb))
  mem_polyGrade := by
    rw [show I.card - q = 1 by omega]
    exact Submodule.add_mem _ (by simpa using monomial_mem_polyGrade ({a} : Finset (Fin p)))
      (by simpa using monomial_mem_polyGrade ({b} : Finset (Fin p)))
  bootstrap_eq := by
    rw [polyAlg_mul_comm, hiddenToric_repaired_identity p q I hI a b ha hb hab, mul_add]
    obtain ⟨h1, h2⟩ := delta_add_mul_repaired_rhs p I a b; rw [h1, h2, add_zero]
/-- Support of `hiddenToricBranch`. -/
@[simp] theorem hiddenToricBranch_support (p q : ℕ) (I : Finset (Fin p)) (hI : I.card = q + 1)
    (a b : Fin p) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) :
    (hiddenToricBranch p q I hI a b ha hb hab).support = I := (rfl)
/-- Polynomial of `hiddenToricBranch`. -/
@[simp] theorem hiddenToricBranch_poly (p q : ℕ) (I : Finset (Fin p)) (hI : I.card = q + 1)
    (a b : Fin p) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) :
    (hiddenToricBranch p q I hI a b ha hb hab).poly = delta p a + delta p b := (rfl)
end SharpRepair

/-! ### 3. Embedded 2D Toric / 2D HGP Complex Inside `(p, q, 0)` Branches -/
section Embedded2D
variable {p q : ℕ}
private lemma fin2_eq (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp
/-- Coordinate selector mapping `0 ↦ a` and `1 ↦ b` for the embedded 2D slice. -/
abbrev pairCoord (a b : Fin p) (k : Fin 2) : Fin p := match k.1 with | 0 => a | _ => b
/-- Bit index family of the 2D slice on coordinates `(a, b)`. -/
abbrev SliceBit (Bit : Fin p → Type*) (a b : Fin p) := fun k : Fin 2 ↦ Bit (pairCoord a b k)
/-- Check index family of the 2D slice on coordinates `(a, b)`. -/
abbrev SliceCheck (Check : Fin p → Type*) (a b : Fin p) := fun k : Fin 2 ↦ Check (pairCoord a b k)
/-- Pair of classical input codes `(C a, C b)` on the 2D slice. -/
abbrev pairCode {Bit Check : Fin p → Type*} (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (a b : Fin p) : Π k : Fin 2, ClassicalCode (SliceBit Bit a b k) (SliceCheck Check a b k) :=
  fun k ↦ C (pairCoord a b k)

section SliceCore
variable {Bit Check : Fin p → Type*}
private def pairLocal {a b : Fin p} (v₀ : LocalSpace (Bit a) (Check a))
    (v₁ : LocalSpace (Bit b) (Check b)) : Π k : Fin 2,
    LocalSpace (SliceBit Bit a b k) (SliceCheck Check a b k) | ⟨0, _⟩ => v₀ | ⟨_ + 1, _⟩ => v₁
private noncomputable def tprodFin2Lin (a b : Fin p) : LocalSpace (Bit a) (Check a) →ₗ[ZMod 2]
    LocalSpace (Bit b) (Check b) →ₗ[ZMod 2] GlobalSpace (SliceBit Bit a b) (SliceCheck Check a b) :=
  let h0 (x x₀ : LocalSpace (Bit a) (Check a)) (y : LocalSpace (Bit b) (Check b)) :
      pairLocal (a := a) (b := b) x y = Function.update (pairLocal x₀ y) 0 x :=
    funext fun k ↦ by rcases fin2_eq k with rfl | rfl <;> rfl
  let h1 (x : LocalSpace (Bit a) (Check a)) (y y₀ : LocalSpace (Bit b) (Check b)) :
      pairLocal (a := a) (b := b) x y = Function.update (pairLocal x y₀) 1 y :=
    funext fun k ↦ by rcases fin2_eq k with rfl | rfl <;> rfl
  LinearMap.mk₂ (ZMod 2) (fun v₀ v₁ ↦ PiTensorProduct.tprod (ZMod 2) (pairLocal v₀ v₁))
    (fun x₁ x₂ y ↦ by rw [h0 (x₁ + x₂) 0 y, h0 x₁ 0 y, h0 x₂ 0 y, MultilinearMap.map_update_add])
    (fun r x y ↦ by rw [h0 (r • x) 0 y, h0 x 0 y, MultilinearMap.map_update_smul]; rfl)
    (fun x y₁ y₂ ↦ by rw [h1 x (y₁ + y₂) 0, h1 x y₁ 0, h1 x y₂ 0, MultilinearMap.map_update_add])
    (fun r x y ↦ by rw [h1 x (r • y) 0, h1 x y 0, MultilinearMap.map_update_smul]; rfl)
private lemma tprodFin2Lin_eq_tprod {a b : Fin p}
    (u : Π k : Fin 2, LocalSpace (SliceBit Bit a b k) (SliceCheck Check a b k)) :
    tprodFin2Lin a b (u 0) (u 1) = ⨂ₜ[ZMod 2] k : Fin 2, u k :=
  congrArg (PiTensorProduct.tprod _) (funext fun k ↦ by rcases fin2_eq k with rfl | rfl <;> rfl)
private lemma embed2D_upd0 {a b : Fin p} (hab : a ≠ b) (bg : Π i, LocalSpace (Bit i) (Check i))
    [DecidableEq (Fin 2)] (u : Π k, LocalSpace (SliceBit Bit a b k) (SliceCheck Check a b k)) v :
    (fun i ↦ Function.update (Function.update bg a (Function.update u 0 v 0)) b
      (Function.update u 0 v 1) i) = Function.update (Function.update bg b (u 1)) a v := by
  rw [Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm, Function.update_comm hab]
/-- Embedding of the 2D space at `(a, b)` into `GlobalSpace` with fixed background `bg`. -/
noncomputable def embed2DWithBackground (a b : Fin p) (hab : a ≠ b)
    (bg : Π i : Fin p, LocalSpace (Bit i) (Check i)) :
    GlobalSpace (SliceBit Bit a b) (SliceCheck Check a b) →ₗ[ZMod 2] GlobalSpace Bit Check :=
  PiTensorProduct.lift
    { toFun := fun u ↦ ⨂ₜ[ZMod 2] i : Fin p, Function.update (Function.update bg a (u 0)) b (u 1) i
      map_update_add' := fun u k _ _ ↦ by
        rcases fin2_eq k with rfl | rfl
        · rw [embed2D_upd0 hab, embed2D_upd0 hab, embed2D_upd0 hab, MultilinearMap.map_update_add]
        · simp [MultilinearMap.map_update_add]
      map_update_smul' := fun u k _ _ ↦ by
        rcases fin2_eq k with rfl | rfl
        · rw [embed2D_upd0 hab, embed2D_upd0 hab, MultilinearMap.map_update_smul]
        · simp [MultilinearMap.map_update_smul] }
/-- Evaluation of `embed2DWithBackground` on pure 2D tensors. -/
@[simp] theorem embed2DWithBackground_tprod (a b : Fin p) (hab : a ≠ b)
    (bg : Π i : Fin p, LocalSpace (Bit i) (Check i))
    (u : Π k : Fin 2, LocalSpace (SliceBit Bit a b k) (SliceCheck Check a b k)) :
    embed2DWithBackground a b hab bg (⨂ₜ[ZMod 2] k : Fin 2, u k) =
      ⨂ₜ[ZMod 2] i : Fin p, Function.update (Function.update bg a (u 0)) b (u 1) i := by
  rw [embed2DWithBackground, PiTensorProduct.lift.tprod]; rfl
private lemma polyRep_delta_add_bg (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (a b : Fin p) (hab : a ≠ b) (bg : Π i : Fin p, LocalSpace (Bit i) (Check i))
    (v : GlobalSpace (SliceBit Bit a b) (SliceCheck Check a b)) :
    polyRep C (delta p a + delta p b) (embed2DWithBackground a b hab bg v) =
      embed2DWithBackground a b hab bg (tpBoundaryMap (pairCode C a b) v) := by
  have hs (k : Fin 2) : monomialOp C {pairCoord a b k} (embed2DWithBackground a b hab bg v) =
      embed2DWithBackground a b hab bg (monomialOp (pairCode C a b) {k} v) := by
    suffices h : (monomialOp C {pairCoord a b k}).comp (embed2DWithBackground a b hab bg) =
        (embed2DWithBackground a b hab bg).comp (monomialOp (pairCode C a b) {k}) from
      LinearMap.congr_fun h v
    refine PiTensorProduct.ext (MultilinearMap.ext fun u ↦ ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      embed2DWithBackground_tprod, monomialOp_tprod]
    refine congrArg (PiTensorProduct.tprod _) (funext fun i ↦ ?_); rcases fin2_eq k with rfl | rfl
    · change ite (i ∈ ({a} : Finset (Fin p))) _ _ = _
      by_cases hib : i = b <;> [ (rw [hib]; simp [hab.symm]);
        (by_cases hia : i = a <;> [ (rw [hia]; simp [hab]; rfl); simp [hia, hib] ]) ]
    · change ite (i ∈ ({b} : Finset (Fin p))) _ _ = _
      by_cases hib : i = b <;> [ (rw [hib]; simp; rfl);
        (by_cases hia : i = a <;> [ (rw [hia]; simp [hab]); simp [hia, hib] ]) ]
  rw [map_add, polyRep_delta, polyRep_delta, LinearMap.add_apply,
    show ({a} : Finset (Fin p)) = {pairCoord a b 0} from rfl, hs 0,
    show ({b} : Finset (Fin p)) = {pairCoord a b 1} from rfl, hs 1, ← map_add]
  congr 1; rw [tpBoundaryMap_def, tpBoundaryPoly_eq_sum_delta, Fin.sum_univ_two, map_add,
    polyRep_delta, polyRep_delta, LinearMap.add_apply]
private lemma exists_eval_one {B K : Type*} {w : LocalSpace B K} (hw : w ≠ 0) :
    ∃ f : LocalSpace B K →ₗ[ZMod 2] ZMod 2, f w = 1 := by
  have nz : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  by_cases h1 : w.1 ≠ 0
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp h1
    exact ⟨(LinearMap.proj b).comp (LinearMap.fst _ _ _), nz _ hb⟩
  · obtain ⟨c, hc⟩ := Function.ne_iff.mp fun h2 ↦ hw (Prod.ext (not_not.mp h1) h2)
    exact ⟨(LinearMap.proj c).comp (LinearMap.snd _ _ _), nz _ hc⟩
private lemma embed2DWithBackground_injective (a b : Fin p) (hab : a ≠ b)
    (bg : Π i : Fin p, LocalSpace (Bit i) (Check i))
    (hbg : ∀ i : Fin p, i ≠ a → i ≠ b → bg i ≠ 0) :
    Function.Injective (embed2DWithBackground a b hab bg) := by
  classical
  let inst0 : DecidableEq (Fin p) := inferInstance; let S := (univ.erase a).erase b
  have hS {k} (hk : k ∈ S) : k ≠ a ∧ k ≠ b :=
    ⟨(mem_erase.mp (mem_erase.mp hk).2).1, (mem_erase.mp hk).1⟩
  let φ (i : Fin p) : LocalSpace (Bit i) (Check i) →ₗ[ZMod 2] ZMod 2 :=
    if h : i ≠ a ∧ i ≠ b then Classical.choose (exists_eval_one (hbg i h.1 h.2)) else 0
  have hna (w : Π i, LocalSpace (Bit i) (Check i)) (k : Fin p) (hk : k ∉ S) (z) :
      ∏ i ∈ S, φ i (Function.update w k z i) = ∏ i ∈ S, φ i (w i) := prod_congr rfl fun i hi ↦
    congrArg (φ i) (Function.update_of_ne (ne_of_mem_of_not_mem hi hk) z w)
  have hin (w : Π i, LocalSpace (Bit i) (Check i)) (k : Fin p) (hk : k ∈ S) (z) :
      ∏ i ∈ S, φ i (Function.update w k z i) = φ k z * ∏ i ∈ S.erase k, φ i (w i) := by
    rw [← mul_prod_erase S _ hk, Function.update_self]; exact congrArg (φ k z * ·)
      (prod_congr rfl fun i hi ↦ congrArg (φ i) (Function.update_of_ne (mem_erase.mp hi).1 z w))
  let R : GlobalSpace Bit Check →ₗ[ZMod 2]
      GlobalSpace (SliceBit Bit a b) (SliceCheck Check a b) := PiTensorProduct.lift
    { toFun := fun w ↦ (∏ i ∈ S, φ i (w i)) • tprodFin2Lin a b (w a) (w b)
      map_update_add' := fun {inst} w k _ _ ↦ by
        cases Subsingleton.elim inst inst0; by_cases hkS : k ∈ S
        · simp_rw [hin _ _ hkS, Function.update_of_ne (hS hkS).1.symm,
            Function.update_of_ne (hS hkS).2.symm]; rw [map_add, add_mul, add_smul]
        · have hk : k = a ∨ k = b := by by_contra h; exact hkS (by simp_all [S])
          rcases hk with rfl | rfl <;> simp_rw [hna _ _ hkS, Function.update_self] <;>
            simp [hab, hab.symm, smul_add]
      map_update_smul' := fun {inst} w k _ _ ↦ by
        cases Subsingleton.elim inst inst0; by_cases hkS : k ∈ S
        · simp_rw [hin _ _ hkS, Function.update_of_ne (hS hkS).1.symm,
            Function.update_of_ne (hS hkS).2.symm, map_smul, smul_eq_mul, mul_assoc]
          rw [mul_smul]
          rfl
        · have hk : k = a ∨ k = b := by by_contra h; exact hkS (by simp_all [S])
          rcases hk with rfl | rfl <;> simp_rw [hna _ _ hkS, Function.update_self]
          · rw [Function.update_of_ne hab.symm, Function.update_of_ne hab.symm, map_smul,
              LinearMap.smul_apply, smul_comm]
            rfl
          · rw [Function.update_of_ne hab, Function.update_of_ne hab, map_smul, smul_comm]
            rfl }
  have hcomp : R.comp (embed2DWithBackground a b hab bg) = LinearMap.id := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun u ↦ ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
      embed2DWithBackground_tprod, R, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
    rw [Function.update_self, Function.update_of_ne hab, Function.update_self,
      prod_eq_one fun i hi ↦ ?_, one_smul, tprodFin2Lin_eq_tprod]
    rw [Function.update_of_ne (hS hi).2, Function.update_of_ne (hS hi).1]
    dsimp only [φ]; rw [dite_eq_left (hS hi)]
    exact Classical.choose_spec (exists_eval_one (hbg i (hS hi).1 (hS hi).2))
  exact Function.LeftInverse.injective (g := R) fun v ↦
    by simpa [LinearMap.comp_apply] using LinearMap.congr_fun hcomp v
private def sliceBg (I : Finset (Fin p)) (a b : Fin p) (b_fix : ∀ r ∈ I \ {a, b}, Bit r → ZMod 2)
    (c_fix : ∀ j ∉ I, Check j → ZMod 2) (i : Fin p) : LocalSpace (Bit i) (Check i) :=
  if hi : i ∈ I then if hir : i ∈ I \ {a, b} then (b_fix i hir, 0) else 0 else (0, c_fix i hi)
private def checkBg (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (I : Finset (Fin p))
    (a b : Fin p) (b_fix : ∀ r ∈ I \ {a, b}, Bit r → ZMod 2) (c_fix : ∀ j ∉ I, Check j → ZMod 2)
    (i : Fin p) : LocalSpace (Bit i) (Check i) :=
  if hi : i ∈ I then if hir : i ∈ I \ {a, b} then (0, (C i).δ (b_fix i hir)) else 0
  else (0, c_fix i hi)

/-- Embedding of the 2D tensor-product space at `(a, b)` into `GlobalSpace Bit Check`. -/
noncomputable def embed2DSlice (I : Finset (Fin p)) (a b : Fin p) (hab : a ≠ b)
    (b_fix : ∀ r ∈ I \ {a, b}, Bit r → ZMod 2) (c_fix : ∀ j ∉ I, Check j → ZMod 2) :
    GlobalSpace (SliceBit Bit a b) (SliceCheck Check a b) →ₗ[ZMod 2] GlobalSpace Bit Check :=
  embed2DWithBackground a b hab (sliceBg I a b b_fix c_fix)
/-- Check-background embedding of the 2D tensor-product space into `GlobalSpace Bit Check`. -/
noncomputable def embed2DCheckSlice (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (I : Finset (Fin p)) (a b : Fin p) (hab : a ≠ b) (b_fix : ∀ r ∈ I \ {a, b}, Bit r → ZMod 2)
    (c_fix : ∀ j ∉ I, Check j → ZMod 2) :
    GlobalSpace (SliceBit Bit a b) (SliceCheck Check a b) →ₗ[ZMod 2] GlobalSpace Bit Check :=
  embed2DWithBackground a b hab (checkBg C I a b b_fix c_fix)
/-- `embed2DSlice` is injective when fixed bit and check background components are nonzero. -/
theorem embed2DSlice_injective (I : Finset (Fin p)) (a b : Fin p) (hab : a ≠ b)
    (b_fix : ∀ r ∈ I \ {a, b}, Bit r → ZMod 2) (c_fix : ∀ j ∉ I, Check j → ZMod 2)
    (hb : ∀ r (hr : r ∈ I \ {a, b}), b_fix r hr ≠ 0) (hc : ∀ j (hj : j ∉ I), c_fix j hj ≠ 0) :
    Function.Injective (embed2DSlice I a b hab b_fix c_fix) := by
  refine embed2DWithBackground_injective a b hab _ fun i hia hib ↦ ?_; by_cases hi : i ∈ I
  · have hir : i ∈ I \ {a, b} := mem_sdiff.mpr ⟨hi, by simp [hia, hib]⟩
    simp only [sliceBg, hi, hir, dite_true]; exact fun h ↦ hb i hir (congrArg Prod.fst h)
  · simp only [sliceBg, hi, dite_false]; exact fun h ↦ hc i hi (congrArg Prod.snd h)
/-- `embed2DCheckSlice` is injective when syndrome and check background components are nonzero. -/
theorem embed2DCheckSlice_injective (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (I : Finset (Fin p)) (a b : Fin p) (hab : a ≠ b) (b_fix : ∀ r ∈ I \ {a, b}, Bit r → ZMod 2)
    (c_fix : ∀ j ∉ I, Check j → ZMod 2) (hb : ∀ r (hr : r ∈ I \ {a, b}), (C r).δ (b_fix r hr) ≠ 0)
    (hc : ∀ j (hj : j ∉ I), c_fix j hj ≠ 0) :
    Function.Injective (embed2DCheckSlice C I a b hab b_fix c_fix) := by
  refine embed2DWithBackground_injective a b hab _ fun i hia hib ↦ ?_; by_cases hi : i ∈ I
  · have hir : i ∈ I \ {a, b} := mem_sdiff.mpr ⟨hi, by simp [hia, hib]⟩
    simp only [checkBg, hi, hir, dite_true]; exact fun h ↦ hb i hir (congrArg Prod.snd h)
  · simp only [checkBg, hi, dite_false]; exact fun h ↦ hc i hi (congrArg Prod.snd h)
/-- Action of `monomialOp C (I \ {a, b})` maps `embed2DSlice` to `embed2DCheckSlice`. -/
theorem monomialOp_sdiff_embed2DSlice (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (I : Finset (Fin p)) (a b : Fin p) (hab : a ≠ b) (b_fix : ∀ r ∈ I \ {a, b}, Bit r → ZMod 2)
    (c_fix : ∀ j ∉ I, Check j → ZMod 2)
    (v : GlobalSpace (SliceBit Bit a b) (SliceCheck Check a b)) :
    monomialOp C (I \ {a, b}) (embed2DSlice I a b hab b_fix c_fix v) =
      embed2DCheckSlice C I a b hab b_fix c_fix v := by
  suffices h : (monomialOp C (I \ {a, b})).comp (embed2DSlice I a b hab b_fix c_fix) =
      embed2DCheckSlice C I a b hab b_fix c_fix from LinearMap.congr_fun h v
  refine PiTensorProduct.ext (MultilinearMap.ext fun u ↦ ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, embed2DSlice,
    embed2DCheckSlice, embed2DWithBackground_tprod, monomialOp_tprod]
  refine congrArg (PiTensorProduct.tprod _) (funext fun i ↦ ?_)
  have haS : a ∉ I \ {a, b} := fun h ↦ (mem_sdiff.mp h).2 (by simp)
  have hbS : b ∉ I \ {a, b} := fun h ↦ (mem_sdiff.mp h).2 (by simp)
  by_cases hib : i = b; · subst hib; simp [hbS]
  · by_cases hia : i = a; · subst hia; simp [hab, haS]
    · by_cases hi : i ∈ I
      · have hir : i ∈ I \ {a, b} := mem_sdiff.mpr ⟨hi, by simp [hia, hib]⟩
        simp [hia, hib, hi, hir, sliceBg, checkBg]
      · simp [hia, hib, hi, show i ∉ I \ {a, b} from fun h ↦ hi (mem_sdiff.mp h).1,
          sliceBg, checkBg]
private lemma embed2DSlice_mem_aux [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (I : Finset (Fin p)) (a b : Fin p) (hab : a ≠ b) (b_fix : ∀ r ∈ I \ {a, b}, Bit r → ZMod 2)
    (c_fix : ∀ j ∉ I, Check j → ZMod 2) (S₂ : Finset (Fin 2))
    {v : GlobalSpace (SliceBit Bit a b) (SliceCheck Check a b)}
    (hv : v ∈ sectorSubmodule (SliceBit Bit a b) (SliceCheck Check a b) S₂) :
    embed2DSlice I a b hab b_fix c_fix v ∈
      sectorSubmodule Bit Check ((I \ {a, b}) ∪ S₂.image (pairCoord a b)) := by
  classical
  rw [sectorSubmodule_def] at hv
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun _ _ _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ h1) hv
  rintro _ ⟨⟨x, hx⟩, rfl⟩; dsimp only; rw [globalBasis_apply, embed2DSlice,
    embed2DWithBackground_tprod]
  have h_inr (k : Fin 2) (hk : k ∉ S₂) : (localSpaceBasis _ _ (x k)).1 = 0 := by cases h : x k with
    | inl b' => exact absurd ((mem_bitSupport_iff x k).mpr ⟨b', h⟩) (hx.symm ▸ hk)
    | inr _ => rw [localSpaceBasis_inr]
  refine tprod_mem_sectorSubmodule _ _ (fun i hi ↦ ?_) (fun j hj ↦ ?_)
  · rcases mem_union.mp hi with hiS | hiIm
    · have hne : i ≠ a ∧ i ≠ b := by have := (mem_sdiff.mp hiS).2; simp_all
      simp [hne.1, hne.2, sliceBg, (mem_sdiff.mp hiS).1, hiS]
    · obtain ⟨k, hk, hik⟩ := mem_image.mp hiIm
      obtain ⟨b', hb'⟩ := (mem_bitSupport_iff x k).mp (hx.symm ▸ hk)
      rcases fin2_eq k with rfl | rfl <;> [change a = i at hik; change b = i at hik] <;>
        subst hik <;> simp [hab, hb']
  · rw [mem_union, not_or] at hj
    by_cases hjb : j = b; · subst hjb; simp [h_inr 1 fun h ↦ hj.2 (mem_image.mpr ⟨1, h, rfl⟩)]
    · by_cases hja : j = a
      · subst hja; simp [hjb, h_inr 0 fun h ↦ hj.2 (mem_image.mpr ⟨0, h, rfl⟩)]
      · simp [hjb, hja, sliceBg,
          show j ∉ I from fun h ↦ hj.1 (mem_sdiff.mpr ⟨h, by simp [hja, hjb]⟩)]
/-- `embed2DSlice` maps the 2D `C₂` space into `sectorSubmodule Bit Check I`. -/
theorem embed2DSlice_mem_sector_C2 [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (I : Finset (Fin p)) (a b : Fin p) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    (b_fix : ∀ r ∈ I \ {a, b}, Bit r → ZMod 2) (c_fix : ∀ j ∉ I, Check j → ZMod 2)
    {v : GlobalSpace (SliceBit Bit a b) (SliceCheck Check a b)}
    (hv : v ∈ tpChainGroup (SliceBit Bit a b) (SliceCheck Check a b) 2) :
    embed2DSlice I a b hab b_fix c_fix v ∈ sectorSubmodule Bit Check I := by
  have hv_sec : v ∈ sectorSubmodule (SliceBit Bit a b) (SliceCheck Check a b) univ := by
    rw [tpChainGroup_eq_iSup_sector] at hv
    simpa [show powersetCard 2 (univ : Finset (Fin 2)) = {univ} by decide] using hv
  have hm := embed2DSlice_mem_aux I a b hab b_fix c_fix univ hv_sec
  rwa [show (I \ {a, b}) ∪ (univ : Finset (Fin 2)).image (pairCoord a b) = I by
    rw [show (univ : Finset (Fin 2)) = {0, 1} by decide, image_insert, image_singleton]
    ext x; by_cases hx : x = a <;> by_cases hy : x = b <;> simp [hx, hy, ha, hb, pairCoord]] at hm
private lemma embed2DSlice_mem_sup_C1 [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (I : Finset (Fin p)) (a b : Fin p) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    (b_fix : ∀ r ∈ I \ {a, b}, Bit r → ZMod 2) (c_fix : ∀ j ∉ I, Check j → ZMod 2)
    {v : GlobalSpace (SliceBit Bit a b) (SliceCheck Check a b)}
    (hv : v ∈ tpChainGroup (SliceBit Bit a b) (SliceCheck Check a b) 1) :
    embed2DSlice I a b hab b_fix c_fix v ∈
      sectorSubmodule Bit Check (I.erase b) ⊔ sectorSubmodule Bit Check (I.erase a) := by
  rw [tpChainGroup_eq_iSup_sector, show powersetCard 1 (univ : Finset (Fin 2)) = {{0}, {1}}
    by decide, Finset.iSup_insert, Finset.iSup_singleton] at hv
  obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := Submodule.mem_sup.mp hv
  have hm0 := embed2DSlice_mem_aux I a b hab b_fix c_fix {0} hv₀
  have hm1 := embed2DSlice_mem_aux I a b hab b_fix c_fix {1} hv₁
  rw [show (I \ {a, b}) ∪ ({0} : Finset (Fin 2)).image (pairCoord a b) = I.erase b by
    ext x; by_cases hx : x = a <;> by_cases hy : x = b <;>
      simp [hx, hy, ha, hab, hab.symm, pairCoord]] at hm0
  rw [show (I \ {a, b}) ∪ ({1} : Finset (Fin 2)).image (pairCoord a b) = I.erase a by
    ext x; by_cases hx : x = a <;> by_cases hy : x = b <;>
      simp [hx, hy, hb, hab, hab.symm, pairCoord]] at hm1
  rw [map_add]; exact Submodule.add_mem _ (Submodule.mem_sup_left hm0) (Submodule.mem_sup_right hm1)
/-- `embed2DSlice` maps the 2D `C₁` space into `qbpQubitSpace Bit Check q`. -/
theorem embed2DSlice_mem_qbpQubitSpace [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (I : Finset (Fin p)) (hI : I.card = q + 1) (a b : Fin p) (ha : a ∈ I) (hb : b ∈ I)
    (hab : a ≠ b) (b_fix : ∀ r ∈ I \ {a, b}, Bit r → ZMod 2) (c_fix : ∀ j ∉ I, Check j → ZMod 2)
    {v : GlobalSpace (SliceBit Bit a b) (SliceCheck Check a b)}
    (hv : v ∈ tpChainGroup (SliceBit Bit a b) (SliceCheck Check a b) 1) :
    embed2DSlice I a b hab b_fix c_fix v ∈ qbpQubitSpace Bit Check q := by
  refine (?_ : sectorSubmodule Bit Check (I.erase b) ⊔ sectorSubmodule Bit Check (I.erase a) ≤
    tpChainGroup Bit Check q) (embed2DSlice_mem_sup_C1 I a b ha hb hab b_fix c_fix hv)
  rw [tpChainGroup_eq_iSup_sector]; exact sup_le
    (le_iSup₂_of_le (I.erase b) (mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_erase_of_mem hb, hI]; omega⟩) le_rfl)
    (le_iSup₂_of_le (I.erase a) (mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_erase_of_mem ha, hI]; omega⟩) le_rfl)
/-- Intertwining of `polyRep C (delta p a + delta p b)` with `embed2DSlice`. -/
theorem polyRep_delta_add_embed2DSlice (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (I : Finset (Fin p)) (a b : Fin p) (hab : a ≠ b) (b_fix : ∀ r ∈ I \ {a, b}, Bit r → ZMod 2)
    (c_fix : ∀ j ∉ I, Check j → ZMod 2)
    (v : GlobalSpace (SliceBit Bit a b) (SliceCheck Check a b)) :
    polyRep C (delta p a + delta p b) (embed2DSlice I a b hab b_fix c_fix v) =
      embed2DSlice I a b hab b_fix c_fix (tpBoundaryMap (pairCode C a b) v) :=
  polyRep_delta_add_bg C a b hab _ v
/-- Identification of `hiddenToricBranch.branchMap` on the 2D `C₂` slice with `tpBoundaryMap`. -/
theorem branchMap_embed2DSlice [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (I : Finset (Fin p)) (hI : I.card = q + 1)
    (a b : Fin p) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    (b_fix : ∀ r ∈ I \ {a, b}, Bit r → ZMod 2) (c_fix : ∀ j ∉ I, Check j → ZMod 2)
    {v : GlobalSpace (SliceBit Bit a b) (SliceCheck Check a b)}
    (hv : v ∈ tpChainGroup (SliceBit Bit a b) (SliceCheck Check a b) 2) :
    ((hiddenToricBranch p q I hI a b ha hb hab).branchMap C
      ⟨embed2DSlice I a b hab b_fix c_fix v, by
        rw [BootstrapBranch.domain, hiddenToricBranch_support]
        exact embed2DSlice_mem_sector_C2 I a b ha hb hab b_fix c_fix hv⟩ :
        GlobalSpace Bit Check) =
      embed2DSlice I a b hab b_fix c_fix (tpBoundaryMap (pairCode C a b) v) := by
  rw [BootstrapBranch.coe_branchMap_apply, hiddenToricBranch_poly, polyRep_delta_add_embed2DSlice]
/-- Vanishing of the `δ^a δ^b` correction terms on the embedded 2D `C₁` slice. -/
theorem polyRep_delta_mul_embed2DSlice_eq_zero [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (I : Finset (Fin p)) (a b : Fin p)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) (b_fix : ∀ r ∈ I \ {a, b}, Bit r → ZMod 2)
    (c_fix : ∀ j ∉ I, Check j → ZMod 2) {v : GlobalSpace (SliceBit Bit a b) (SliceCheck Check a b)}
    (hv : v ∈ tpChainGroup (SliceBit Bit a b) (SliceCheck Check a b) 1) :
    polyRep C (delta p a * delta p b * ∑ r ∈ I \ {a, b}, monomial ((I \ {a, b}).erase r))
      (embed2DSlice I a b hab b_fix c_fix v) = 0 := by
  obtain ⟨u₀, hu₀, u₁, hu₁, heq⟩ :=
    Submodule.mem_sup.mp (embed2DSlice_mem_sup_C1 I a b ha hb hab b_fix c_fix hv)
  have hmon : delta p a * delta p b = monomial ({a, b} : Finset (Fin p)) := by
    rw [← monomial_singleton a, ← monomial_singleton b, monomial_mul,
      ite_eq_left_iff.mpr fun h ↦ absurd (disjoint_singleton.mpr hab) h, insert_eq]
  have hpair : polyRep C (delta p a * delta p b) (embed2DSlice I a b hab b_fix c_fix v) = 0 := by
    rw [← heq, hmon, polyRep_monomial, map_add,
      monomialOp_eq_zero_on_sector_of_not_subset C (fun h ↦ notMem_erase b I (h (by simp))) hu₀,
      monomialOp_eq_zero_on_sector_of_not_subset C (fun h ↦ notMem_erase a I (h (by simp))) hu₁,
      add_zero]
  rw [polyAlg_mul_comm, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, hpair, map_zero]
/-- On the embedded 2D `C₁` slice, `polyRep C (restrictPoly I (qbpBoundary1Poly p q 0))` agrees
with `polyRep C ((delta p a + delta p b) * monomial (I \ {a, b}))`. -/
theorem polyRep_restrict_qbpBoundary1_eq_on_embed2DSlice [∀ i, Finite (Bit i)]
    [∀ i, Finite (Check i)] (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (I : Finset (Fin p)) (hI : I.card = q + 1) (a b : Fin p) (ha : a ∈ I) (hb : b ∈ I)
    (hab : a ≠ b) (b_fix : ∀ r ∈ I \ {a, b}, Bit r → ZMod 2) (c_fix : ∀ j ∉ I, Check j → ZMod 2)
    {v : GlobalSpace (SliceBit Bit a b) (SliceCheck Check a b)}
    (hv : v ∈ tpChainGroup (SliceBit Bit a b) (SliceCheck Check a b) 1) :
    polyRep C (restrictPoly I (qbpBoundary1Poly p q 0)) (embed2DSlice I a b hab b_fix c_fix v) =
      polyRep C ((delta p a + delta p b) * monomial (I \ {a, b}))
        (embed2DSlice I a b hab b_fix c_fix v) := by
  rw [hiddenToric_repaired_identity p q I hI a b ha hb hab, map_add, LinearMap.add_apply,
    polyRep_delta_mul_embed2DSlice_eq_zero C I a b ha hb hab b_fix c_fix hv, add_zero]
/-- Action of `qbpBoundary1` on the embedded 2D `C₁` slice intertwines with `tpBoundaryMap`. -/
theorem qbpBoundary1_embed2DSlice [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (I : Finset (Fin p)) (hI : I.card = q + 1)
    (a b : Fin p) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) (b_fix : ∀ r ∈ I \ {a, b}, Bit r → ZMod 2)
    (c_fix : ∀ j ∉ I, Check j → ZMod 2) {v : GlobalSpace (SliceBit Bit a b) (SliceCheck Check a b)}
    (hv : v ∈ tpChainGroup (SliceBit Bit a b) (SliceCheck Check a b) 1) :
    (qbpBoundary1 C q 0 (Nat.zero_le q) ⟨embed2DSlice I a b hab b_fix c_fix v,
        embed2DSlice_mem_qbpQubitSpace I hI a b ha hb hab b_fix c_fix hv⟩ :
        GlobalSpace Bit Check) =
      embed2DCheckSlice C I a b hab b_fix c_fix (tpBoundaryMap (pairCode C a b) v) := by
  rw [coe_qbpBoundary1_apply]
  obtain ⟨w₀, hw₀, w₁, hw₁, heq⟩ :=
    Submodule.mem_sup.mp (embed2DSlice_mem_sup_C1 I a b ha hb hab b_fix c_fix hv)
  have hres : polyRep C (qbpBoundary1Poly p q 0) (embed2DSlice I a b hab b_fix c_fix v) =
      polyRep C (restrictPoly I (qbpBoundary1Poly p q 0))
        (embed2DSlice I a b hab b_fix c_fix v) := by
    rw [← heq, map_add, map_add, polyRep_restrictPoly_on_sector C (erase_subset b I) _ hw₀,
      polyRep_restrictPoly_on_sector C (erase_subset a I) _ hw₁]
  rw [hres, polyRep_restrict_qbpBoundary1_eq_on_embed2DSlice C I hI a b ha hb hab b_fix c_fix hv,
    map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, polyRep_monomial,
    monomialOp_sdiff_embed2DSlice, embed2DCheckSlice, polyRep_delta_add_bg]
/-- The 2D hypergraph product CSS code `hgpCode (C a).parityMatrixᵀ (C b).parityMatrix`. -/
def hgp2DCode (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (a b : Fin p)
    [DecidableEq (Bit a)] [DecidableEq (Check a)] [DecidableEq (Bit b)] [DecidableEq (Check b)] :
    CSSCode ((Check a × Bit b) ⊕ (Bit a × Check b)) (Check a × Check b) (Bit a × Bit b) :=
  CSSCode.hgpCode (C a).parityMatrixᵀ (C b).parityMatrix
/-- Length-3 binary CSS chain complex of `hgp2DCode C a b`. -/
def hgp2DComplex (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (a b : Fin p)
    [Fintype (Bit a)] [Fintype (Check a)] [Fintype (Bit b)] [Fintype (Check b)]
    [DecidableEq (Bit a)] [DecidableEq (Check a)] [DecidableEq (Bit b)] [DecidableEq (Check b)] :
    BinaryCSSComplex (Bit a × Bit b) ((Check a × Bit b) ⊕ (Bit a × Check b))
      (Check a × Check b) where
  d2 := (hgp2DCode C a b).hZᵀ.mulVecLin; d1 := (hgp2DCode C a b).hX.mulVecLin
  chain_cond := LinearMap.ext fun x ↦ by
    have hmul : (hgp2DCode C a b).hX * (hgp2DCode C a b).hZᵀ = 0 := CSSCode.hgpCode_commutes _ _
    rw [LinearMap.comp_apply, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hmul, zero_mulVec,
      LinearMap.zero_apply]
end SliceCore

private def pairIdx {Bit Check : Fin p → Type*} (a b : Fin p) (u : Bit a ⊕ Check a)
    (v : Bit b ⊕ Check b) : Π k : Fin 2, SliceBit Bit a b k ⊕ SliceCheck Check a b k
  | ⟨0, _⟩ => u | ⟨_ + 1, _⟩ => v
private lemma eq_pairIdx {Bit Check : Fin p → Type*} (a b : Fin p)
    (x : Π k : Fin 2, SliceBit Bit a b k ⊕ SliceCheck Check a b k) : pairIdx a b (x 0) (x 1) = x :=
  funext fun k ↦ by rcases fin2_eq k with rfl | rfl <;> rfl
private lemma bitSupport_pairIdx {Bit Check : Fin p → Type*} (a b : Fin p) (u : Bit a ⊕ Check a)
    (v : Bit b ⊕ Check b) : (bitSupport (pairIdx a b u v)).card =
      (if u.isLeft then 1 else 0) + (if v.isLeft then 1 else 0) := by
  have h : bitSupport (pairIdx a b u v) = (if u.isLeft then ({0} : Finset (Fin 2)) else ∅) ∪
      (if v.isLeft then {1} else ∅) := by
    ext k; rcases fin2_eq k with rfl | rfl <;> cases u <;> cases v <;>
      simp [mem_bitSupport_iff, pairIdx]
  rw [h, card_union_of_disjoint (by split_ifs <;> decide)]; cases u <;> cases v <;> simp
private lemma mem_tpBasisIdx_fin2 {Bit Check : Fin p → Type*} {a b : Fin p} {k : ℕ}
    (x : TPBasisIdx (SliceBit Bit a b) (SliceCheck Check a b) k) :
    (if (x.1 0).isLeft then 1 else 0) + (if (x.1 1).isLeft then 1 else 0) = k := by
  have h := bitSupport_pairIdx a b (x.1 0) (x.1 1); rw [eq_pairIdx a b x.1] at h
  exact h.symm.trans x.2
private def idxEquivC2 {Bit Check : Fin p → Type*} (a b : Fin p) :
    TPBasisIdx (SliceBit Bit a b) (SliceCheck Check a b) 2 ≃ Bit a × Bit b where
  toFun x := match h0 : (x.1 0 : Bit a ⊕ Check a), h1 : (x.1 1 : Bit b ⊕ Check b) with
    | .inl ba, .inl bb => (ba, bb)
    | .inl _, .inr _ | .inr _, .inl _ | .inr _, .inr _ => False.elim
      (by have := mem_tpBasisIdx_fin2 x; cases x.1 0 <;> cases x.1 1 <;> simp_all)
  invFun y := ⟨pairIdx a b (.inl y.1) (.inl y.2), by rw [bitSupport_pairIdx]; rfl⟩
  left_inv x := Subtype.ext (by have h := mem_tpBasisIdx_fin2 x; dsimp only; split <;>
    first | (rename_i _ _ h0 h1; rw [← h0, ← h1]; exact eq_pairIdx _ _ _)
          | (rename_i _ _ h0 h1; simp [h0, h1] at h))
  right_inv _ := rfl
private def idxEquivC1 {Bit Check : Fin p → Type*} (a b : Fin p) :
    TPBasisIdx (SliceBit Bit a b) (SliceCheck Check a b) 1 ≃
      (Check a × Bit b) ⊕ (Bit a × Check b) where
  toFun x := match h0 : (x.1 0 : Bit a ⊕ Check a), h1 : (x.1 1 : Bit b ⊕ Check b) with
    | .inr ca, .inl bb => .inl (ca, bb) | .inl ba, .inr cb => .inr (ba, cb)
    | .inl _, .inl _ | .inr _, .inr _ => False.elim
      (by have := mem_tpBasisIdx_fin2 x; cases x.1 0 <;> cases x.1 1 <;> simp_all)
  invFun := Sum.elim
    (fun y ↦ ⟨pairIdx a b (.inr y.1) (.inl y.2), by rw [bitSupport_pairIdx]; rfl⟩)
    (fun y ↦ ⟨pairIdx a b (.inl y.1) (.inr y.2), by rw [bitSupport_pairIdx]; rfl⟩)
  left_inv x := Subtype.ext (by have h := mem_tpBasisIdx_fin2 x; dsimp only; split <;>
    first | (rename_i _ _ h0 h1; dsimp only [Sum.elim]; rw [← h0, ← h1]; exact eq_pairIdx _ _ _)
          | (rename_i _ _ h0 h1; simp [h0, h1] at h))
  right_inv | .inl (_, _) => rfl | .inr (_, _) => rfl
private def idxEquivC0 {Bit Check : Fin p → Type*} (a b : Fin p) :
    TPBasisIdx (SliceBit Bit a b) (SliceCheck Check a b) 0 ≃ Check a × Check b where
  toFun x := match h0 : (x.1 0 : Bit a ⊕ Check a), h1 : (x.1 1 : Bit b ⊕ Check b) with
    | .inr ca, .inr cb => (ca, cb)
    | .inl _, .inl _ | .inl _, .inr _ | .inr _, .inl _ => False.elim
      (by have := mem_tpBasisIdx_fin2 x; cases x.1 0 <;> cases x.1 1 <;> simp_all)
  invFun y := ⟨pairIdx a b (.inr y.1) (.inr y.2), by rw [bitSupport_pairIdx]; rfl⟩
  left_inv x := Subtype.ext (by have h := mem_tpBasisIdx_fin2 x; dsimp only; split <;>
    first | (rename_i _ _ h0 h1; rw [← h0, ← h1]; exact eq_pairIdx _ _ _)
          | (rename_i _ _ h0 h1; simp [h0, h1] at h))
  right_inv _ := rfl
private noncomputable def sliceBasis (Bit Check : Fin p → Type*) [∀ i, Finite (Bit i)]
    [∀ i, Finite (Check i)] (a b : Fin p) (k : ℕ) :
    Basis (TPBasisIdx (SliceBit Bit a b) (SliceCheck Check a b) k) (ZMod 2)
      (tpChainGroup (SliceBit Bit a b) (SliceCheck Check a b) k) :=
  (Basis.span ((globalBasis (Bit := SliceBit Bit a b)
    (Check := SliceCheck Check a b)).linearIndependent.comp Subtype.val Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (tpChainGroup_def (SliceBit Bit a b) (SliceCheck Check a b) k).symm)
/-- Linear isomorphism identifying `Bit a × Bit b → ZMod 2` with the 2D `C₂` space. -/
noncomputable def equiv2DC2 (Bit Check : Fin p → Type*) [∀ i, Finite (Bit i)]
    [∀ i, Finite (Check i)] (a b : Fin p) :
    (Bit a × Bit b → ZMod 2) ≃ₗ[ZMod 2] tpChainGroup (SliceBit Bit a b) (SliceCheck Check a b) 2 :=
  ((sliceBasis Bit Check a b 2).reindex (idxEquivC2 a b)).equivFun.symm
/-- Linear isomorphism identifying `(Check a × Bit b) ⊕ (Bit a × Check b) → ZMod 2` with `C₁`. -/
noncomputable def equiv2DC1 (Bit Check : Fin p → Type*) [∀ i, Finite (Bit i)]
    [∀ i, Finite (Check i)] (a b : Fin p) :
    (((Check a × Bit b) ⊕ (Bit a × Check b)) → ZMod 2) ≃ₗ[ZMod 2]
      tpChainGroup (SliceBit Bit a b) (SliceCheck Check a b) 1 :=
  ((sliceBasis Bit Check a b 1).reindex (idxEquivC1 a b)).equivFun.symm
/-- Linear isomorphism identifying `Check a × Check b → ZMod 2` with the 2D `C₀` space. -/
noncomputable def equiv2DC0 (Bit Check : Fin p → Type*) [∀ i, Finite (Bit i)]
    [∀ i, Finite (Check i)] (a b : Fin p) : (Check a × Check b → ZMod 2) ≃ₗ[ZMod 2]
      tpChainGroup (SliceBit Bit a b) (SliceCheck Check a b) 0 :=
  ((sliceBasis Bit Check a b 0).reindex (idxEquivC0 a b)).equivFun.symm

section SliceHGP
variable {Bit Check : Fin p → Type*}
private lemma coe_sliceBasis_symm [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (a b : Fin p) (k : ℕ) {α : Type*} [Finite α] [DecidableEq α]
    (e : TPBasisIdx (SliceBit Bit a b) (SliceCheck Check a b) k ≃ α) (y : α)
    (u : Bit a ⊕ Check a) (v : Bit b ⊕ Check b) (h : (e.symm y).1 = pairIdx a b u v) :
    (((sliceBasis Bit Check a b k).reindex e).equivFun.symm (Pi.single y 1) :
        GlobalSpace (SliceBit Bit a b) (SliceCheck Check a b)) =
      tprodFin2Lin a b (localSpaceBasis (Bit a) (Check a) u)
        (localSpaceBasis (Bit b) (Check b) v) := by
  rw [Basis.equivFun_symm_single, Basis.reindex_apply, sliceBasis, Basis.map_apply,
    Basis.span_apply]
  change globalBasis (Bit := SliceBit Bit a b) (Check := SliceCheck Check a b) (e.symm y).1 = _
  rw [h, globalBasis_apply, ← tprodFin2Lin_eq_tprod]; rfl
private lemma equiv2D_sum_basis [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)] (a b : Fin p)
    (k : ℕ) {α : Type*} [Finite α] [DecidableEq α] {ι : Type*} [Fintype ι]
    (e : TPBasisIdx (SliceBit Bit a b) (SliceCheck Check a b) k ≃ α) (f : ι → α)
    (c : ι → ZMod 2) (u : ι → Bit a ⊕ Check a) (v : ι → Bit b ⊕ Check b)
    (h : ∀ i, (e.symm (f i)).1 = pairIdx a b (u i) (v i)) :
    (((sliceBasis Bit Check a b k).reindex e).equivFun.symm (∑ i, c i • Pi.single (f i) 1) :
        GlobalSpace (SliceBit Bit a b) (SliceCheck Check a b)) =
      ∑ i, c i • tprodFin2Lin a b (localSpaceBasis _ _ (u i)) (localSpaceBasis _ _ (v i)) := by
  let ψ := (tpChainGroup (SliceBit Bit a b) (SliceCheck Check a b) k).subtype.comp
    ((sliceBasis Bit Check a b k).reindex e).equivFun.symm.toLinearMap
  change ψ (∑ i, c i • Pi.single (f i) 1) = _
  rw [map_sum]; refine sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]; exact congrArg (c i • ·) (coe_sliceBasis_symm a b k e (f i) (u i) (v i) (h i))
private lemma tpBoundaryMap_tprodFin2 (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (a b : Fin p) (v₀ : LocalSpace (Bit a) (Check a)) (v₁ : LocalSpace (Bit b) (Check b)) :
    tpBoundaryMap (pairCode C a b) (tprodFin2Lin a b v₀ v₁) =
      tprodFin2Lin a b (extDiff (C a) v₀) v₁ + tprodFin2Lin a b v₀ (extDiff (C b) v₁) := by
  rw [tpBoundaryMap_def, tpBoundaryPoly_eq_sum_delta, Fin.sum_univ_two, map_add,
    LinearMap.add_apply, polyRep_delta, polyRep_delta]
  change monomialOp (pairCode C a b) {0} (⨂ₜ[ZMod 2] k : Fin 2, pairLocal v₀ v₁ k) +
    monomialOp (pairCode C a b) {1} (⨂ₜ[ZMod 2] k : Fin 2, pairLocal v₀ v₁ k) = _
  rw [monomialOp_tprod, monomialOp_tprod]; congr 1 <;> rw [← tprodFin2Lin_eq_tprod] <;> rfl
private lemma extDiff_inl {B K : Type*} [Finite B] [Fintype K] [DecidableEq B]
    (C : ClassicalCode B K) (b : B) : extDiff C (localSpaceBasis B K (.inl b)) =
      ∑ c : K, C.δ (Pi.single b 1) c • localSpaceBasis B K (.inr c) := by
  classical
  rw [localSpaceBasis_inl, extDiff_apply]; ext c <;>
    simp [localSpaceBasis_inr, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
private lemma extDiff_inr {B K : Type*} [Finite B] [Finite K] (C : ClassicalCode B K) (c : K) :
    extDiff C (localSpaceBasis B K (.inr c)) = 0 := by
  classical
  rw [localSpaceBasis_inr, extDiff_check]
private lemma linearMap_ext_single {A E : Type*} [Finite A] [DecidableEq A]
    [AddCommMonoid E] [Module (ZMod 2) E] {f g : (A → ZMod 2) →ₗ[ZMod 2] E}
    (h : ∀ x : A, f (Pi.single x 1) = g (Pi.single x 1)) : f = g := by
  let _instF : Fintype A := Fintype.ofFinite A; refine LinearMap.ext fun v ↦ ?_
  have hv : v = ∑ x : A, v x • Pi.single x (1 : ZMod 2) := by ext y; simp [Pi.single_apply]
  rw [hv, map_sum, map_sum]; exact sum_congr rfl fun x _ ↦ by rw [map_smul, map_smul, h x]
/-- Identifying `tpBoundaryMap (pairCode C a b)` on `C₂` with `d2` of `hgp2DComplex`. -/
theorem tpBoundaryMap_equiv2DC2 [∀ i, Fintype (Bit i)] [∀ i, Fintype (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (a b : Fin p) [DecidableEq (Bit a)]
    [DecidableEq (Check a)] [DecidableEq (Bit b)] [DecidableEq (Check b)]
    (z : Bit a × Bit b → ZMod 2) :
    tpBoundaryMap (pairCode C a b) (equiv2DC2 Bit Check a b z : _) =
      (equiv2DC1 Bit Check a b ((hgp2DComplex C a b).d2 z) : _) := by
  refine LinearMap.congr_fun (linearMap_ext_single (f := (tpBoundaryMap (pairCode C a b)).comp
      ((tpChainGroup _ _ 2).subtype.comp (equiv2DC2 Bit Check a b).toLinearMap))
    (g := ((tpChainGroup _ _ 1).subtype.comp (equiv2DC1 Bit Check a b).toLinearMap).comp
      (hgp2DComplex C a b).d2) fun ⟨ba, bb⟩ ↦ ?_) z
  have hd2 : (hgp2DComplex C a b).d2 (Pi.single (ba, bb) 1) = (∑ ca : Check a, (C a).δ
      (Pi.single ba 1) ca • Pi.single (.inl (ca, bb)) (1 : ZMod 2)) + ∑ cb : Check b, (C b).δ
      (Pi.single bb 1) cb • Pi.single (.inr (ba, cb)) 1 := by
    ext (⟨ca, bb'⟩ | ⟨ba', cb⟩) <;> [by_cases h : bb = bb'; by_cases h : ba = ba'] <;>
      simp [hgp2DComplex, hgp2DCode, CSSCode.hgpCode_hZ, Pi.single_apply, h, eq_comm]
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype]
  rw [equiv2DC2, coe_sliceBasis_symm a b 2 (idxEquivC2 a b) (ba, bb) (.inl ba) (.inl bb) rfl, hd2,
    equiv2DC1, map_add, Submodule.coe_add, equiv2D_sum_basis a b 1 (idxEquivC1 a b) _ _ _ _
      (fun _ ↦ rfl), equiv2D_sum_basis a b 1 (idxEquivC1 a b) _ _ _ _ (fun _ ↦ rfl),
    tpBoundaryMap_tprodFin2, extDiff_inl, extDiff_inl, map_sum, LinearMap.sum_apply, map_sum]
  simp only [map_smul, LinearMap.smul_apply]
/-- Identifying `tpBoundaryMap (pairCode C a b)` on `C₁` with `d1` of `hgp2DComplex`. -/
theorem tpBoundaryMap_equiv2DC1 [∀ i, Fintype (Bit i)] [∀ i, Fintype (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (a b : Fin p) [DecidableEq (Bit a)]
    [DecidableEq (Check a)] [DecidableEq (Bit b)] [DecidableEq (Check b)]
    (q : (Check a × Bit b) ⊕ (Bit a × Check b) → ZMod 2) :
    tpBoundaryMap (pairCode C a b) (equiv2DC1 Bit Check a b q : _) =
      (equiv2DC0 Bit Check a b ((hgp2DComplex C a b).d1 q) : _) := by
  refine LinearMap.congr_fun (linearMap_ext_single (f := (tpBoundaryMap (pairCode C a b)).comp
      ((tpChainGroup _ _ 1).subtype.comp (equiv2DC1 Bit Check a b).toLinearMap))
    (g := ((tpChainGroup _ _ 0).subtype.comp (equiv2DC0 Bit Check a b).toLinearMap).comp
      (hgp2DComplex C a b).d1) ?_) q
  rintro (⟨ca, bb⟩ | ⟨ba, cb⟩) <;> dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.coe_subtype]
  · have hd1 : (hgp2DComplex C a b).d1 (Pi.single (.inl (ca, bb)) 1) =
        ∑ cb : Check b, (C b).δ (Pi.single bb 1) cb • Pi.single (ca, cb) (1 : ZMod 2) := by
      ext ⟨ca', cb'⟩; by_cases h : ca = ca' <;>
        simp [hgp2DComplex, hgp2DCode, h, Pi.single_apply, eq_comm]
    rw [equiv2DC1, coe_sliceBasis_symm a b 1 (idxEquivC1 a b) (.inl (ca, bb)) (.inr ca) (.inl bb)
        rfl, hd1, equiv2DC0, equiv2D_sum_basis a b 0 (idxEquivC0 a b) _ _ _ _ (fun _ ↦ rfl),
      tpBoundaryMap_tprodFin2, extDiff_inr, extDiff_inl, map_zero, LinearMap.zero_apply, zero_add,
      map_sum]; simp only [map_smul]
  · have hd1 : (hgp2DComplex C a b).d1 (Pi.single (.inr (ba, cb)) 1) =
        ∑ ca : Check a, (C a).δ (Pi.single ba 1) ca • Pi.single (ca, cb) (1 : ZMod 2) := by
      ext ⟨ca', cb'⟩; by_cases h : cb = cb' <;>
        simp [hgp2DComplex, hgp2DCode, h, Pi.single_apply, eq_comm]
    rw [equiv2DC1, coe_sliceBasis_symm a b 1 (idxEquivC1 a b) (.inr (ba, cb)) (.inl ba) (.inr cb)
        rfl, hd1, equiv2DC0, equiv2D_sum_basis a b 0 (idxEquivC0 a b) _ _ _ _ (fun _ ↦ rfl),
      tpBoundaryMap_tprodFin2, extDiff_inl, extDiff_inr, map_zero, add_zero, map_sum,
      LinearMap.sum_apply]; simp only [map_smul, LinearMap.smul_apply]
/-- Embedded 2D HGP `∂₂` correspondence on the branch map. -/
theorem branchMap_embed2DSlice_hgp2D [∀ i, Fintype (Bit i)] [∀ i, Fintype (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (I : Finset (Fin p)) (hI : I.card = q + 1)
    (a b : Fin p) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) [DecidableEq (Bit a)]
    [DecidableEq (Check a)] [DecidableEq (Bit b)] [DecidableEq (Check b)]
    (b_fix : ∀ r ∈ I \ {a, b}, Bit r → ZMod 2) (c_fix : ∀ j ∉ I, Check j → ZMod 2)
    (z : Bit a × Bit b → ZMod 2) : ((hiddenToricBranch p q I hI a b ha hb hab).branchMap C
      ⟨embed2DSlice I a b hab b_fix c_fix (equiv2DC2 Bit Check a b z : _), by
        rw [BootstrapBranch.domain, hiddenToricBranch_support]
        exact embed2DSlice_mem_sector_C2 I a b ha hb hab b_fix c_fix
          (equiv2DC2 Bit Check a b z).2⟩ : GlobalSpace Bit Check) =
      embed2DSlice I a b hab b_fix c_fix
        (equiv2DC1 Bit Check a b ((hgp2DComplex C a b).d2 z) : _) := by
  rw [branchMap_embed2DSlice C I hI a b ha hb hab b_fix c_fix (equiv2DC2 Bit Check a b z).2,
    tpBoundaryMap_equiv2DC2]
/-- Embedded 2D HGP `∂₁` correspondence on `qbpBoundary1`. -/
theorem qbpBoundary1_embed2DSlice_hgp2D [∀ i, Fintype (Bit i)] [∀ i, Fintype (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (I : Finset (Fin p)) (hI : I.card = q + 1)
    (a b : Fin p) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) [DecidableEq (Bit a)]
    [DecidableEq (Check a)] [DecidableEq (Bit b)] [DecidableEq (Check b)]
    (b_fix : ∀ r ∈ I \ {a, b}, Bit r → ZMod 2) (c_fix : ∀ j ∉ I, Check j → ZMod 2)
    (x : (Check a × Bit b) ⊕ (Bit a × Check b) → ZMod 2) : (qbpBoundary1 C q 0 (Nat.zero_le q)
      ⟨embed2DSlice I a b hab b_fix c_fix (equiv2DC1 Bit Check a b x : _),
        embed2DSlice_mem_qbpQubitSpace I hI a b ha hb hab b_fix c_fix
          (equiv2DC1 Bit Check a b x).2⟩ : GlobalSpace Bit Check) =
      embed2DCheckSlice C I a b hab b_fix c_fix
        (equiv2DC0 Bit Check a b ((hgp2DComplex C a b).d1 x) : _) := by
  rw [qbpBoundary1_embed2DSlice C I hI a b ha hb hab b_fix c_fix (equiv2DC1 Bit Check a b x).2,
    tpBoundaryMap_equiv2DC1]
end SliceHGP

/-- Non-vacuous 2D periodic toric slice witness inside a `(4, 2, 0)` QBP branch over
`rep1DCode 2`. -/
theorem hiddenToric_2D_toric_embedding_nonvacuous :
    let I : Finset (Fin 4) := {0, 1, 2}
    let C : Fin 4 → ClassicalCode (Fin 2) (Fin 2) := fun _ ↦ rep1DCode 2
    let b_fix : ∀ r ∈ I \ {0, 1}, Fin 2 → ZMod 2 := fun _ _ ↦ Pi.single 0 1
    let c_fix : ∀ j ∉ I, Fin 2 → ZMod 2 := fun _ _ ↦ Pi.single 0 1
    Function.Injective (embed2DSlice I 0 1 (by decide) b_fix c_fix) ∧
      Function.Injective (embed2DCheckSlice C I 0 1 (by decide) b_fix c_fix) ∧
      (hgp2DCode C 0 1).Commutes := by
  refine ⟨embed2DSlice_injective _ _ _ _ _ _ ?_ ?_,
    embed2DCheckSlice_injective _ _ _ _ _ _ _ ?_ ?_, CSSCode.hgpCode_commutes _ _⟩ <;>
    intro r _ h <;> have h0 := congrFun h 0 <;> simp [rep1DCode_δ_apply] at h0
end Embedded2D
end Papers.arxiv_2601_22363
