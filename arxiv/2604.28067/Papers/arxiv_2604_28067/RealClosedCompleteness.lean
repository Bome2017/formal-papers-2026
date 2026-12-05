module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Hallucination, abstention,
   and computable inseparability", arXiv:2604.28067 (v2), https://arxiv.org/abs/2604.28067v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Algebra.IsRealClosed.Defs

import PaperLib.FieldTheory.IsRealClosed.RealClosure
import PaperLib.ModelTheory.Algebra.ModelCompleteness
import Mathlib.Algebra.Algebra.Subalgebra.Order
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.Basic.Real.Basic
import TauCeti.FieldTheory.RealClosure.IVT
import TauCeti.ModelTheory.Algebra.OrderedRing.SignCondition

/-!
# Real Closed Field Satisfiability and Completeness for `Theory.RCF`

Proves `rcf_isSatisfiable` and `rcf_isComplete` for `Theory.RCF` under standard Lean axioms, via
real closures (`PaperLib.FieldTheory.IsRealClosed.RealClosure`,
`TauCeti.FieldTheory.RealClosure`) and quantifier elimination
(`PaperLib.ModelTheory.Algebra.ModelCompleteness`).
-/

public section

namespace Papers.arxiv_2604_28067

universe u w w₁ w₂

open FirstOrder FirstOrder.Language FirstOrder.OrderedRing FirstOrder.Ring
  FirstOrder.Language.Structure FirstOrder.Language.BoundedFormula Polynomial Set
open scoped Polynomial

private instance instOrderedStructureRingOrder (M : Type*) [LE M] [Language.ring.Structure M] :
    @OrderedStructure (Language.ring.sum Language.order) M _ _
      (@Language.sumStructure Language.ring Language.order M _ (orderStructure M)) :=
  let _ := orderStructure M
  ⟨fun x ↦ (congrFun (relMap_sumInr (L₁ := Language.ring) leSymb) x).to_iff⟩

/-- `Theory.RCF` is satisfiable (witnessed by `ℝ`). -/
theorem rcf_isSatisfiable : Theory.RCF.IsSatisfiable := by
  let _ := compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  exact Theory.Model.isSatisfiable ℝ

private noncomputable def mvToPoly {k : ℕ} {E : Type*} [CommRing E] (a : Fin k → E) :
    MvPolynomial (Fin k ⊕ Fin 1) ℤ →+* E[X] :=
  (MvPolynomial.aeval (R := ℤ)
    (Sum.elim (fun i : Fin k ↦ Polynomial.C (a i)) (fun _ : Fin 1 ↦ Polynomial.X))).toRingHom

private lemma eval_mvToPoly {k : ℕ} {E R : Type*} [CommRing E] [CommRing R]
    (ι : E →+* R) (a : Fin k → E) (P : MvPolynomial (Fin k ⊕ Fin 1) ℤ) (y : R) :
    ((mvToPoly a P).map ι).eval y = MvPolynomial.aeval (Sum.elim (ι ∘ a) ![y]) P := by
  rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom]
  have hcomp : (Polynomial.eval₂RingHom ι y).comp (mvToPoly a) =
      (MvPolynomial.aeval (R := ℤ) (Sum.elim (ι ∘ a) ![y])).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro _; simp [mvToPoly]
    · rintro (_ | j) <;> [simp [mvToPoly]; (rw [Subsingleton.elim j 0]; simp [mvToPoly])]
  exact RingHom.congr_fun hcomp P

private lemma map_mvToPoly {k : ℕ} {E₁ E₂ : Type*} [CommRing E₁] [CommRing E₂]
    (f : E₁ →+* E₂) (a : Fin k → E₁) (P : MvPolynomial (Fin k ⊕ Fin 1) ℤ) :
    (mvToPoly a P).map f = mvToPoly (f ∘ a) P := by
  rw [← Polynomial.coe_mapRingHom]
  have hcomp : (Polynomial.mapRingHom f).comp (mvToPoly a) = mvToPoly (f ∘ a) := by
    apply MvPolynomial.ringHom_ext
    · intro _; simp [mvToPoly]
    · rintro (_ | _) <;> simp [mvToPoly]
  exact RingHom.congr_fun hcomp P

private lemma sign_eval_eq_of_cut {E R : Type*}
    [Field E] [LinearOrder E] [IsStrictOrderedRing E] [IsRealClosed E]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (ι : E →+* R) (hι : StrictMono ι) {p : E[X]} (hp0 : p ≠ 0) {y₀ : E} {y₁ : R}
    (hcut : ∀ r ∈ p.roots, SignType.sign (y₀ - r) = SignType.sign (y₁ - ι r)) :
    SignType.sign (p.eval y₀) = SignType.sign ((p.map ι).eval y₁) := by
  let _ : Algebra E R := ι.toAlgebra
  have _ : IsFormallyReal R := IsFormallyReal.of_eq_zero_of_eq_zero_of_mul_self_add
    fun {s a} hs ha ↦ mul_self_eq_zero.mp (le_antisymm
      (by linarith [hs.nonneg, mul_self_nonneg a]) (mul_self_nonneg a))
  have pull_root : ∀ z : R, (p.map ι).eval z = 0 → ∃ r : E, ι r = z ∧ r ∈ p.roots := by
    intro z hz
    have hmem : z ∈ algebraicClosure E R := mem_algebraicClosure_iff.mpr ⟨p, hp0, by
      change p.eval₂ ι z = 0; rwa [← Polynomial.eval_map]⟩
    rw [IsRealClosed.algebraicClosure_eq_bot (F := E) (E := R), IntermediateField.mem_bot] at hmem
    obtain ⟨r, hr⟩ := hmem; change ι r = z at hr; subst hr
    exact ⟨r, rfl, (Polynomial.mem_roots hp0).mpr (ι.injective (by
      have := hz; rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at this
      exact this.trans (map_zero ι).symm))⟩
  by_cases heq : ι y₀ = y₁
  · subst heq; rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hι.sign_comp]
  · by_cases hy₀ : p.eval y₀ = 0
    · have hs0 := hcut y₀ ((Polynomial.mem_roots hp0).mpr hy₀); rw [sub_self, sign_zero] at hs0
      exact False.elim (heq (sub_eq_zero.mp (sign_eq_zero_iff.mp hs0.symm)).symm)
    · by_cases hy₁ : (p.map ι).eval y₁ = 0
      · obtain ⟨r, hr_eq, hr_mem⟩ := pull_root y₁ hy₁
        have hs0 := hcut r hr_mem; rw [← hr_eq, sub_self, sign_zero] at hs0
        exact False.elim (hy₀ ((sub_eq_zero.mp (sign_eq_zero_iff.mp hs0)) ▸
          (Polynomial.mem_roots hp0).mp hr_mem))
      · by_contra hne
        have hu0 : (p.map ι).eval (ι y₀) ≠ 0 := fun h ↦ hy₀ (ι.injective (by
          rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at h; simpa using h))
        have hsu : SignType.sign ((p.map ι).eval (ι y₀)) = SignType.sign (p.eval y₀) := by
          rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hι.sign_comp]
        have hmul : (p.map ι).eval (ι y₀) * (p.map ι).eval y₁ < 0 := by
          rcases lt_or_gt_of_ne hu0 with hu | hu <;> rcases lt_or_gt_of_ne hy₁ with hv | hv
          · exact False.elim (hne (by rw [← hsu, sign_neg hu, sign_neg hv]))
          · exact mul_neg_of_neg_of_pos hu hv
          · exact mul_neg_of_pos_of_neg hu hv
          · exact False.elim (hne (by rw [← hsu, sign_pos hu, sign_pos hv]))
        rcases lt_or_gt_of_ne heq with hlt | hlt
        · obtain ⟨z, hm, hr⟩ := Polynomial.exists_root_Ioo_of_mul_neg (p.map ι) hlt hmul
          obtain ⟨r, rfl, hrm⟩ := pull_root z hr; have hs := hcut r hrm
          rw [sign_neg (sub_neg.mpr (hι.lt_iff_lt.mp hm.1)), sign_pos (sub_pos.mpr hm.2)] at hs
          cases hs
        · obtain ⟨z, hm, hr⟩ := Polynomial.exists_root_Ioo_of_mul_neg (p.map ι) hlt
            (by rw [mul_comm]; exact hmul)
          obtain ⟨r, rfl, hrm⟩ := pull_root z hr; have hs := hcut r hrm
          rw [sign_pos (sub_pos.mpr (hι.lt_iff_lt.mp hm.2)), sign_neg (sub_neg.mpr hm.1)] at hs
          cases hs

private lemma exists_same_cut {E R : Type*}
    [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (ι : E →+* R) (hι : StrictMono ι) (Z : Finset E) {y₁ : R} (hy₁ : ∀ r ∈ Z, y₁ ≠ ι r) :
    ∃ y₀ : E, ∀ r ∈ Z, SignType.sign (y₀ - r) = SignType.sign (y₁ - ι r) := by
  classical
  have hsgn {a b : E} {c d : R} :
      ((a < b ∧ c < d) ∨ (b < a ∧ d < c)) → SignType.sign (a - b) = SignType.sign (c - d) := by
    rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · rw [sign_neg (sub_neg.mpr h₁), sign_neg (sub_neg.mpr h₂)]
    · rw [sign_pos (sub_pos.mpr h₁), sign_pos (sub_pos.mpr h₂)]
  let Zlt := Z.filter fun r ↦ ι r < y₁; let Zgt := Z.filter fun r ↦ y₁ < ι r
  have hsp : ∀ r ∈ Z, r ∈ Zlt ∨ r ∈ Zgt := fun r hr ↦ (hy₁ r hr).symm.lt_or_gt.elim
    (fun h ↦ .inl (Finset.mem_filter.mpr ⟨hr, h⟩)) (fun h ↦ .inr (Finset.mem_filter.mpr ⟨hr, h⟩))
  rcases Zlt.eq_empty_or_nonempty with hlt_e | hlt_ne
  · rcases Zgt.eq_empty_or_nonempty with hgt_e | hgt_ne
    · refine ⟨0, fun r hr ↦ ?_⟩; rcases hsp r hr with h | h <;> simp [hlt_e, hgt_e] at h
    · refine ⟨Zgt.min' hgt_ne - 1, fun r hr ↦ hsgn (.inl ⟨?_, ?_⟩)⟩
      · linarith [Zgt.min'_le r ((hsp r hr).resolve_left (by simp [hlt_e]))]
      · exact (Finset.mem_filter.mp ((hsp r hr).resolve_left (by simp [hlt_e]))).2
  · rcases Zgt.eq_empty_or_nonempty with hgt_e | hgt_ne
    · refine ⟨Zlt.max' hlt_ne + 1, fun r hr ↦ hsgn (.inr ⟨?_, ?_⟩)⟩
      · linarith [Zlt.le_max' r ((hsp r hr).resolve_right (by simp [hgt_e]))]
      · exact (Finset.mem_filter.mp ((hsp r hr).resolve_right (by simp [hgt_e]))).2
    · have hr₁₂ : Zlt.max' hlt_ne < Zgt.min' hgt_ne := hι.lt_iff_lt.mp
        ((Finset.mem_filter.mp (Zlt.max'_mem hlt_ne)).2.trans
          (Finset.mem_filter.mp (Zgt.min'_mem hgt_ne)).2)
      refine ⟨(Zlt.max' hlt_ne + Zgt.min' hgt_ne) / 2, fun r hr ↦ ?_⟩
      rcases hsp r hr with h | h
      · exact hsgn (.inr ⟨by linarith [Zlt.le_max' r h], (Finset.mem_filter.mp h).2⟩)
      · exact hsgn (.inl ⟨by linarith [Zgt.min'_le r h], (Finset.mem_filter.mp h).2⟩)

private lemma exists_pos_denom {k : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (a : Fin k → R) {x : R}
    (hx : x ∈ Subfield.closure (range a)) :
    ∃ P Q : MvPolynomial (Fin k) ℤ,
      0 < MvPolynomial.aeval a Q ∧ MvPolynomial.aeval a P / MvPolynomial.aeval a Q = x := by
  have hsub : ∀ y : R, y ∈ Subring.closure (range a) ↔
      ∃ P : MvPolynomial (Fin k) ℤ, MvPolynomial.aeval a P = y := fun y ↦ by
    have h := SetLike.ext_iff.mp (MvPolynomial.aeval_range (R := ℤ) a) y
    rw [Algebra.adjoin_int] at h; exact h.symm
  obtain ⟨u, hu, v, hv, rfl⟩ := Subfield.mem_closure_iff.mp hx
  obtain ⟨P, rfl⟩ := (hsub u).mp hu; obtain ⟨Q, rfl⟩ := (hsub v).mp hv
  by_cases hQ0 : MvPolynomial.aeval a Q = 0
  · exact ⟨0, 1, by simp, by simp [hQ0]⟩
  · exact ⟨P * Q, Q * Q, by simpa only [map_mul] using mul_self_pos.mpr hQ0,
      by simp only [map_mul]; exact mul_div_mul_right _ _ hQ0⟩

private lemma aeval_mem_closure {k : ℕ} {R : Type*} [Field R] (a : Fin k → R)
    (P : MvPolynomial (Fin k) ℤ) : MvPolynomial.aeval a P ∈ Subfield.closure (range a) := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X _ i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem hp (Subfield.subset_closure (mem_range_self i))

private noncomputable def closureMap {k : ℕ} {R₁ : Type w₁} {R₂ : Type w₂}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [Field R₂]
    (a₁ : Fin k → R₁) (a₂ : Fin k → R₂) (x : Subfield.closure (range a₁)) :
    Subfield.closure (range a₂) :=
  let h := exists_pos_denom a₁ x.2
  ⟨MvPolynomial.aeval a₂ h.choose / MvPolynomial.aeval a₂ h.choose_spec.choose,
    div_mem (aeval_mem_closure a₂ _) (aeval_mem_closure a₂ _)⟩

private lemma closureMap_spec {k : ℕ} {R₁ : Type w₁} {R₂ : Type w₂}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [Field R₂] [LinearOrder R₂]
    {a₁ : Fin k → R₁} {a₂ : Fin k → R₂}
    (hsgn : ∀ P : MvPolynomial (Fin k) ℤ,
      SignType.sign (MvPolynomial.aeval a₁ P) = SignType.sign (MvPolynomial.aeval a₂ P))
    (x : Subfield.closure (range a₁)) {P Q : MvPolynomial (Fin k) ℤ}
    (hQ : 0 < MvPolynomial.aeval a₁ Q)
    (hx : MvPolynomial.aeval a₁ P / MvPolynomial.aeval a₁ Q = x.1) :
    (closureMap a₁ a₂ x : R₂) = MvPolynomial.aeval a₂ P / MvPolynomial.aeval a₂ Q := by
  have hpos {S : MvPolynomial (Fin k) ℤ} (hS : 0 < MvPolynomial.aeval a₁ S) :
      0 < MvPolynomial.aeval a₂ S :=
    sign_eq_one_iff.mp ((hsgn S).symm.trans (sign_eq_one_iff.mpr hS))
  let h := exists_pos_denom a₁ x.2; have hQ₀ := h.choose_spec.choose_spec.1
  have heq₁ := (div_eq_div_iff hQ₀.ne' hQ.ne').mp (h.choose_spec.choose_spec.2.trans hx.symm)
  change MvPolynomial.aeval a₂ h.choose / MvPolynomial.aeval a₂ h.choose_spec.choose = _
  rw [div_eq_div_iff (hpos hQ₀).ne' (hpos hQ).ne']
  have hsub0 : MvPolynomial.aeval a₁ (h.choose * Q - P * h.choose_spec.choose) = 0 := by
    simpa [sub_eq_zero] using heq₁
  simpa [sub_eq_zero] using sign_eq_zero_iff.mp ((hsgn _).symm.trans (sign_eq_zero_iff.mpr hsub0))

private noncomputable def closureOrderIso {k : ℕ} {R₁ : Type w₁} {R₂ : Type w₂}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂]
    (a₁ : Fin k → R₁) (a₂ : Fin k → R₂)
    (hsgn : ∀ P : MvPolynomial (Fin k) ℤ,
      SignType.sign (MvPolynomial.aeval a₁ P) = SignType.sign (MvPolynomial.aeval a₂ P)) :
    {e : Subfield.closure (range a₁) ≃+*o Subfield.closure (range a₂) //
      ∀ i : Fin k, (e ⟨a₁ i, Subfield.subset_closure (mem_range_self i)⟩ : R₂) = a₂ i} := by
  have hpos (Q : MvPolynomial (Fin k) ℤ) :
      0 < MvPolynomial.aeval a₁ Q ↔ 0 < MvPolynomial.aeval a₂ Q := by
    rw [← sign_eq_one_iff, hsgn Q, sign_eq_one_iff]
  have hle (P Q : MvPolynomial (Fin k) ℤ) : MvPolynomial.aeval a₁ P ≤ MvPolynomial.aeval a₁ Q ↔
      MvPolynomial.aeval a₂ P ≤ MvPolynomial.aeval a₂ Q := by
    rw [← sub_nonneg, ← sign_nonneg_iff, ← map_sub, hsgn (Q - P), map_sub, sign_nonneg_iff,
      sub_nonneg]
  refine ⟨{
    toFun := closureMap a₁ a₂, invFun := closureMap a₂ a₁
    left_inv := fun x ↦ by
      obtain ⟨P, Q, hQ, hPQ⟩ := exists_pos_denom a₁ x.2
      exact Subtype.ext ((closureMap_spec (fun P ↦ (hsgn P).symm) _ ((hpos Q).mp hQ)
        (closureMap_spec hsgn x hQ hPQ).symm).trans hPQ)
    right_inv := fun y ↦ by
      obtain ⟨P, Q, hQ, hPQ⟩ := exists_pos_denom a₂ y.2
      exact Subtype.ext ((closureMap_spec hsgn _ ((hpos Q).mpr hQ)
        (closureMap_spec (fun P ↦ (hsgn P).symm) y hQ hPQ).symm).trans hPQ)
    map_mul' := fun x y ↦ by
      obtain ⟨Px, Qx, hQx, hPx⟩ := exists_pos_denom a₁ x.2
      obtain ⟨Py, Qy, hQy, hPy⟩ := exists_pos_denom a₁ y.2
      apply Subtype.ext; change (closureMap a₁ a₂ (x * y) : R₂) = _ * _
      rw [closureMap_spec hsgn (x * y) (P := Px * Py) (Q := Qx * Qy)
          (by simpa [map_mul] using mul_pos hQx hQy)
          (by change _ = x.1 * y.1; rw [map_mul, map_mul, ← div_mul_div_comm, hPx, hPy]),
        closureMap_spec hsgn x hQx hPx, closureMap_spec hsgn y hQy hPy,
        map_mul, map_mul, div_mul_div_comm]
    map_add' := fun x y ↦ by
      obtain ⟨Px, Qx, hQx, hPx⟩ := exists_pos_denom a₁ x.2
      obtain ⟨Py, Qy, hQy, hPy⟩ := exists_pos_denom a₁ y.2
      apply Subtype.ext; change (closureMap a₁ a₂ (x + y) : R₂) = _ + _
      rw [closureMap_spec hsgn (x + y) (P := Px * Qy + Qx * Py) (Q := Qx * Qy)
          (by simpa [map_mul] using mul_pos hQx hQy)
          (by change _ = x.1 + y.1; rw [← hPx, ← hPy, div_add_div _ _ hQx.ne' hQy.ne']; simp),
        closureMap_spec hsgn x hQx hPx, closureMap_spec hsgn y hQy hPy,
        div_add_div _ _ ((hpos Qx).mp hQx).ne' ((hpos Qy).mp hQy).ne']; simp
    map_le_map_iff' := fun {x y} ↦ by
      obtain ⟨Px, Qx, hQx, hPx⟩ := exists_pos_denom a₁ x.2
      obtain ⟨Py, Qy, hQy, hPy⟩ := exists_pos_denom a₁ y.2
      change (closureMap a₁ a₂ x : R₂) ≤ (closureMap a₁ a₂ y : R₂) ↔ x.1 ≤ y.1
      rw [closureMap_spec hsgn x hQx hPx, closureMap_spec hsgn y hQy hPy, ← hPx, ← hPy,
        div_le_div_iff₀ ((hpos Qx).mp hQx) ((hpos Qy).mp hQy), div_le_div_iff₀ hQx hQy]
      simpa only [map_mul] using (hle (Px * Qy) (Py * Qx)).symm },
    fun i ↦ by
      simpa using closureMap_spec hsgn ⟨a₁ i, Subfield.subset_closure (mem_range_self i)⟩
        (P := MvPolynomial.X i) (Q := 1) (by simp) (by simp)⟩

private lemma qf_realize_transfer {k : ℕ} {R₁ R₂ : Type u}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [IsRealClosed R₁]
    [CompatibleRing R₁] [Language.order.Structure R₁]
    [(Language.ring.sum Language.order).OrderedStructure R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂]
    [CompatibleRing R₂] [Language.order.Structure R₂]
    [(Language.ring.sum Language.order).OrderedStructure R₂]
    {a₁ : Fin k → R₁} {a₂ : Fin k → R₂}
    (hqf : (Language.ring.sum Language.order).QFEquivalentOnTuples a₁ a₂)
    {ψ : (Language.ring.sum Language.order).BoundedFormula (Fin k) 1} (hψ : ψ.IsQF)
    {y₁ : R₁} (hy₁ : ψ.Realize a₁ ![y₁]) : ∃ y₂ : R₂, ψ.Realize a₂ ![y₂] := by
  classical
  have hsgn_base : ∀ P : MvPolynomial (Fin k) ℤ,
      SignType.sign (MvPolynomial.aeval a₁ P) = SignType.sign (MvPolynomial.aeval a₂ P) := by
    intro P; obtain ⟨t, ht⟩ := Term.toMvPolynomial_surjective (L := Language.order) P
    let s := SignType.sign (MvPolynomial.aeval a₁ P)
    have h₁ : ((t.relabel (Sum.inl : Fin k → Fin k ⊕ Fin 0)).signFormula s).Realize a₁ default := by
      rw [Term.realize_signFormula, Term.realize_relabel, Sum.elim_comp_inl,
        Term.realize_eq_aeval_toMvPolynomial, ht]
    have h₂ := (qfEquivalentOnTuples_iff.mp hqf _ (Term.isQF_signFormula _ s)).mp h₁
    rw [Formula.Realize, Term.realize_signFormula, Term.realize_relabel, Sum.elim_comp_inl,
      Term.realize_eq_aeval_toMvPolynomial, ht] at h₂; exact h₂.symm
  obtain ⟨eF, heF⟩ := closureOrderIso a₁ a₂ hsgn_base
  let F₁ := Subfield.closure (range a₁); let F₂ := Subfield.closure (range a₂)
  let E₁ := algebraicClosure F₁ R₁; let E₂ := algebraicClosure F₂ R₂
  have _ : IsStrictOrderedRing E₁ := E₁.toSubalgebra.toIsStrictOrderedRing
  have _ : IsStrictOrderedRing E₂ := E₂.toSubalgebra.toIsStrictOrderedRing
  have _ : IsRealClosure F₁ E₁ := algebraicClosure.isRealClosure fun _ hx ↦ IsSquare.of_nonneg hx
  have _ : IsRealClosure F₂ E₂ := algebraicClosure.isRealClosure fun _ hx ↦ IsSquare.of_nonneg hx
  let f₁₂ : F₁ →+* E₂ := (algebraMap F₂ E₂).comp eF.toRingEquiv.toRingHom
  let f₂₁ : F₂ →+* E₁ := (algebraMap F₁ E₁).comp eF.symm.toRingEquiv.toRingHom
  have hsq₁₂ : ∀ x : F₁, 0 ≤ x → IsSquare (f₁₂ x) := fun _ hx ↦
    IsRealClosure.isSquare_algebraMap_of_nonneg (by simpa using (map_le_map_iff eF).mpr hx)
  have hsq₂₁ : ∀ x : F₂, 0 ≤ x → IsSquare (f₂₁ x) := fun _ hx ↦
    IsRealClosure.isSquare_algebraMap_of_nonneg (by simpa using (map_le_map_iff eF.symm).mpr hx)
  let g₁₂ := IsRealClosure.liftRingHom (R := E₁) f₁₂ hsq₁₂
  let g₂₁ := IsRealClosure.liftRingHom (R := E₂) f₂₁ hsq₂₁
  have hg₁ : g₂₁.comp g₁₂ = RingHom.id E₁ := IsRealClosed.ringHom_ext_of_isAlgebraic_of_linearOrder
    (K := F₁) (by ext x; simp [g₁₂, g₂₁, f₁₂, f₂₁])
  have hg₂ : g₁₂.comp g₂₁ = RingHom.id E₂ := IsRealClosed.ringHom_ext_of_isAlgebraic_of_linearOrder
    (K := F₂) (by ext x; simp [g₁₂, g₂₁, f₁₂, f₂₁])
  let eE := (RingEquiv.ofRingHom g₁₂ g₂₁ hg₂ hg₁).toOrderRingIsoOfIsRealClosed
  let aE₁ : Fin k → E₁ :=
    fun i ↦ algebraMap F₁ E₁ ⟨a₁ i, Subfield.subset_closure (mem_range_self i)⟩
  let aE₂ : Fin k → E₂ :=
    fun i ↦ algebraMap F₂ E₂ ⟨a₂ i, Subfield.subset_closure (mem_range_self i)⟩
  have heE_a : g₁₂ ∘ aE₁ = aE₂ := funext fun i ↦ by
    dsimp only [Function.comp_apply, aE₁, aE₂, g₁₂]
    rw [IsRealClosure.liftRingHom_algebraMap]
    exact congrArg (algebraMap F₂ E₂) (Subtype.ext (heF i))
  let ι₁ : E₁ →+* R₁ := algebraMap E₁ R₁; let ι₂ : E₂ →+* R₂ := algebraMap E₂ R₂
  have hι₁ : StrictMono ι₁ := fun _ _ h ↦ h; have hι₂ : StrictMono ι₂ := fun _ _ h ↦ h
  have hg₁₂ : StrictMono g₁₂ := eE.toOrderIso.strictMono
  obtain ⟨m, p, Φ, hsgn_ψ⟩ := hψ.exists_realize_iff_sign.{u}
  have hy₁_Φ : Φ (fun j ↦ SignType.sign (MvPolynomial.aeval (Sum.elim a₁ ![y₁]) (p j))) :=
    (hsgn_ψ R₁ a₁ ![y₁]).mp hy₁
  let q : Fin m → E₁[X] := fun j ↦ mvToPoly aE₁ (p j)
  have hex_y₀ : ∃ y₀ : E₁, ∀ j : Fin m,
      SignType.sign ((q j).eval y₀) = SignType.sign (((q j).map ι₁).eval y₁) := by
    by_cases hrt : ∃ j : Fin m, q j ≠ 0 ∧ ((q j).map ι₁).eval y₁ = 0
    · obtain ⟨j₀, hqj₀, hy₁_rt⟩ := hrt
      have hm : y₁ ∈ algebraicClosure E₁ R₁ :=
        mem_algebraicClosure_iff.mpr ⟨q j₀, hqj₀, by rwa [Polynomial.eval_map_algebraMap] at hy₁_rt⟩
      rw [IsRealClosed.algebraicClosure_eq_bot (F := E₁) (E := R₁), IntermediateField.mem_bot] at hm
      obtain ⟨y₀, rfl⟩ := hm; refine ⟨y₀, fun j ↦ ?_⟩
      change SignType.sign ((q j).eval y₀) = SignType.sign (((q j).map ι₁).eval (ι₁ y₀))
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hι₁.sign_comp]
    · push Not at hrt
      let Z : Finset E₁ :=
        Finset.univ.biUnion fun j : Fin m ↦ if q j = 0 then ∅ else (q j).roots.toFinset
      have hnotZ : ∀ r ∈ Z, y₁ ≠ ι₁ r := fun r hr heq ↦ by
        rcases Finset.mem_biUnion.mp hr with ⟨j, _, hrj⟩
        by_cases hqj : q j = 0
        · simp [hqj] at hrj
        · rw [ite_eq_right hqj, Multiset.mem_toFinset] at hrj
          exact hrt j hqj (by rw [heq, Polynomial.eval_map, Polynomial.eval₂_at_apply,
            (Polynomial.mem_roots hqj).mp hrj, map_zero])
      obtain ⟨y₀, hy₀_cut⟩ := exists_same_cut ι₁ hι₁ Z hnotZ
      refine ⟨y₀, fun j ↦ ?_⟩
      by_cases hqj : q j = 0
      · simp [hqj]
      · exact sign_eval_eq_of_cut ι₁ hι₁ hqj fun r hr ↦ hy₀_cut r
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [hqj, hr]⟩)
  obtain ⟨y₀, hy₀_sgn⟩ := hex_y₀
  refine ⟨ι₂ (g₁₂ y₀), (hsgn_ψ R₂ a₂ ![ι₂ (g₁₂ y₀)]).mpr ?_⟩
  have hvec : (fun j ↦ SignType.sign (MvPolynomial.aeval (Sum.elim a₂ ![ι₂ (g₁₂ y₀)]) (p j))) =
      (fun j ↦ SignType.sign (MvPolynomial.aeval (Sum.elim a₁ ![y₁]) (p j))) := by
    ext j
    have hev₂ : MvPolynomial.aeval (Sum.elim a₂ ![ι₂ (g₁₂ y₀)]) (p j) =
        ι₂ (g₁₂ ((q j).eval y₀)) := by
      have h1 := (eval_mvToPoly ι₂ aE₂ (p j) (ι₂ (g₁₂ y₀))).symm
      change MvPolynomial.aeval (Sum.elim (ι₂ ∘ aE₂) ![ι₂ (g₁₂ y₀)]) (p j) = _
      rw [h1, ← heE_a, ← map_mvToPoly g₁₂ aE₁ (p j), Polynomial.map_map, Polynomial.eval_map,
        ← RingHom.comp_apply, Polynomial.eval₂_at_apply]; rfl
    rw [hev₂, hι₂.sign_comp, hg₁₂.sign_comp, hy₀_sgn j, eval_mvToPoly ι₁ aE₁ (p j) y₁]; rfl
  rwa [hvec]

private theorem withRCFPair (M₁ M₂ : Theory.RCF.ModelType.{0, 0, 0}) {Q : Prop}
    (H : ∀ (R₁ R₂ : Type) [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [IsRealClosed R₁]
      [CompatibleRing R₁] [Language.order.Structure R₁]
      [(Language.ring.sum Language.order).OrderedStructure R₁]
      [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂]
      [CompatibleRing R₂] [Language.order.Structure R₂]
      [(Language.ring.sum Language.order).OrderedStructure R₂],
      (M₁ ≃[Language.ring.sum Language.order] R₁) →
      (M₂ ≃[Language.ring.sum Language.order] R₂) → Q) : Q := by
  let _ := ringStructureOfOrderedRingStructure M₁; let _ := orderStructureOfOrderedRingStructure M₁
  let _ := fieldOfModelOrderedField M₁; let _ := linearOrderOfModelOrderedField M₁
  let _ := compatibleRingOfModelOrderedField M₁
  have _ := isStrictOrderedRing_of_model_orderedField M₁; have _ := isRealClosed_of_model_RCF M₁
  let _ := ringStructureOfOrderedRingStructure M₂; let _ := orderStructureOfOrderedRingStructure M₂
  let _ := fieldOfModelOrderedField M₂; let _ := linearOrderOfModelOrderedField M₂
  let _ := compatibleRingOfModelOrderedField M₂
  have _ := isStrictOrderedRing_of_model_orderedField M₂; have _ := isRealClosed_of_model_RCF M₂
  have hs₁ := sum_eq_reduct_structures M₁ (inst := M₁.struc)
  have hs₂ := sum_eq_reduct_structures M₂ (inst := M₂.struc)
  exact @H M₁ M₂ _ _ _ _ _ _ (hs₁ ▸ orderedStructure_of_model_orderedField M₁)
    _ _ _ _ _ _ (hs₂ ▸ orderedStructure_of_model_orderedField M₂)
    (hs₁ ▸ Language.Equiv.refl _ _) (hs₂ ▸ Language.Equiv.refl _ _)

private lemma qfEquiv_of_embedding {L : Language} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {I : Type*} (g : M ↪[L] N) (a : I → M) :
    L.QFEquivalentOnTuples (g ∘ a) a := by
  rw [qfEquivalentOnTuples_iff]
  intro φ hφ
  rw [Formula.Realize, Formula.Realize, ← Subsingleton.elim (g ∘ default) default]
  exact hφ.realize_embedding g

private lemma isQF_restrictFreeVar {L : Language} {α β : Type*} [DecidableEq α]
    {n : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsQF) (f : ↥φ.freeVarFinset → β) :
    (φ.restrictFreeVar f).IsQF := by
  induction hφ with
  | falsum => exact isQF_bot
  | of_isAtomic hA => cases hA with
    | equal _ _ => exact (IsAtomic.equal _ _).isQF
    | rel _ _ => exact (IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact (ih₁ _).imp (ih₂ _)

private lemma isQF_mapFreeVar {L : Language} {α β : Type*} (g : α → β) {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) : (φ.mapFreeVar g).IsQF := by
  induction hφ with
  | falsum => exact isQF_bot
  | of_isAtomic hA => cases hA with
    | equal _ _ => exact (IsAtomic.equal _ _).isQF
    | rel _ _ => exact (IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private lemma exists_qf_ex_one {k : ℕ}
    {ψ : (Language.ring.sum Language.order).BoundedFormula (Fin k) 1} (hψ : ψ.IsQF) :
    ∃ χ : (Language.ring.sum Language.order).Formula (Fin k), χ.IsQF ∧ (ψ.ex ⇔[Theory.RCF] χ) := by
  let L_or := Language.ring.sum Language.order
  let σ : L_or[[Fin k]].Sentence := Formula.equivSentence ψ.ex
  let Δ_QF : Set L_or[[Fin k]].Sentence := {δ | δ.IsQF}
  have hex : ∃ δ ∈ Δ_QF, (L_or.lhomWithConstants (Fin k)).onTheory Theory.RCF ⊨ᵇ σ.iff δ := by
    rw [Theory.exists_mem_iff_of_completeType_sep (Δ := Δ_QF) IsQF.top isQF_bot
      (fun _ ha _ hb ↦ ha.inf hb) (fun _ ha _ hb ↦ ha.sup hb)]
    intro p q hpq hσp
    obtain ⟨M₁, a₁, rfl⟩ := Theory.exists_modelType_is_realized_in (T := Theory.RCF) p
    obtain ⟨M₂, a₂, rfl⟩ := Theory.exists_modelType_is_realized_in (T := Theory.RCF) q
    have hqf_eq := Theory.CompleteType.qfEquivalentOnTuples_of_isQF_imp hpq
    have hex₁ : Formula.Realize ψ.ex a₁ := Theory.CompleteType.formula_mem_typeOf.mp hσp
    rw [Formula.Realize, BoundedFormula.realize_ex] at hex₁; obtain ⟨y₁, hy₁⟩ := hex₁
    rw [show Fin.snoc (default : Fin 0 → M₁) y₁ = ![y₁] from
      funext fun i ↦ by fin_cases i; rfl] at hy₁
    refine withRCFPair M₁ M₂ fun R₁ R₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₁ e₂ ↦ ?_
    have hqf_R : L_or.QFEquivalentOnTuples (e₁ ∘ a₁) (e₂ ∘ a₂) :=
      (qfEquiv_of_embedding e₁.toEmbedding a₁).trans
        (hqf_eq.trans (qfEquiv_of_embedding e₂.toEmbedding a₂).symm)
    have hy₁_R : ψ.Realize (e₁ ∘ a₁) ![e₁ y₁] := by
      have h := (StrongHomClass.realize_boundedFormula e₁ ψ).mpr hy₁
      rwa [show e₁ ∘ (![y₁] : Fin 1 → M₁) = ![e₁ y₁] from funext fun i ↦ by fin_cases i; rfl] at h
    obtain ⟨y₂, hy₂_R⟩ := qf_realize_transfer hqf_R hψ hy₁_R
    refine Theory.CompleteType.formula_mem_typeOf.mpr ?_
    rw [Formula.Realize, BoundedFormula.realize_ex]; refine ⟨e₂.symm y₂, ?_⟩
    rw [show Fin.snoc (default : Fin 0 → M₂) (e₂.symm y₂) = ![e₂.symm y₂] from
      funext fun i ↦ by fin_cases i; rfl]
    refine (StrongHomClass.realize_boundedFormula e₂ ψ).mp ?_
    rwa [show e₂ ∘ (![e₂.symm y₂] : Fin 1 → M₂) = ![y₂] from funext fun i ↦ by fin_cases i; simp]
  obtain ⟨δ, hδ_qf, hmod⟩ := hex
  refine ⟨Formula.equivSentence.symm δ, hδ_qf.equivSentence_symm, ?_⟩
  rw [Theory.iff_iff_typesWith_eq, _root_.Equiv.apply_symm_apply]
  exact (Theory.onTheory_models_iff_typesWith_eq σ δ).mp hmod

private lemma shiftQF {L : Language.{u, 0}} {α : Type w} {n : ℕ}
    {ψ : L.BoundedFormula α (n + 1)} (hψ : ψ.IsQF) :
    ∃ ψ₁ : L.BoundedFormula (α ⊕ Fin n) 1, ψ₁.IsQF ∧
      ∀ {M : Type w₁} [L.Structure M] (v : α → M) (xs : Fin n → M) (y : M),
        ψ.Realize v (Fin.snoc xs y) ↔ ψ₁.Realize (Sum.elim v xs) ![y] := by
  let gk : α ⊕ Fin (n + 1) → (α ⊕ Fin n) ⊕ Fin 1 :=
    Sum.elim (fun a ↦ Sum.inl (Sum.inl a)) (Fin.lastCases (Sum.inr 0) fun i ↦ Sum.inl (Sum.inr i))
  have hval : ∀ {M : Type w₁} (v : α → M) (xs : Fin n → M) (y : M),
      Sum.elim (Sum.elim v xs) ![y] ∘ gk = Sum.elim v (Fin.snoc xs y) := fun v xs y ↦ by
    ext (a | i) <;> [rfl; exact Fin.lastCases (by simp [gk]) (fun _ ↦ by simp [gk]) i]
  induction hψ with
  | falsum => exact ⟨⊥, isQF_bot, fun _ _ _ ↦ Iff.rfl⟩
  | of_isAtomic hA => cases hA with
    | equal t₁ t₂ => exact ⟨(t₁.relabel gk).bdEqual (t₂.relabel gk), (IsAtomic.equal _ _).isQF,
        fun v xs y ↦ by simp only [realize_bdEqual, Term.realize_relabel, hval]⟩
    | rel R ts => exact ⟨R.boundedFormula (fun i ↦ (ts i).relabel gk), (IsAtomic.rel _ _).isQF,
        fun v xs y ↦ by simp only [realize_rel, Term.realize_relabel, hval]⟩
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨η₁, hη₁, hr₁⟩ := ih₁; obtain ⟨η₂, hη₂, hr₂⟩ := ih₂
    exact ⟨η₁.imp η₂, hη₁.imp hη₂, fun v xs y ↦ by simp only [realize_imp, hr₁ v xs y, hr₂ v xs y]⟩

private lemma isModelComplete_RCF : Theory.RCF.IsModelComplete := by
  have hqe : Theory.RCF.HasQuantifierElimination := by
    rw [Theory.hasQuantifierElimination_iff_ex_isQF]
    intro α n ψ hψ; classical
    obtain ⟨ψ₁, hψ₁_qf, hψ₁_real⟩ := shiftQF.{0, 0, 0} hψ
    let s := ψ₁.freeVarFinset; let e := s.equivFin
    obtain ⟨χ₀, hχ₀_qf, hχ₀_iff⟩ := exists_qf_ex_one (isQF_restrictFreeVar hψ₁_qf e)
    let g : Fin s.card → α ⊕ Fin n := fun i ↦ (e.symm i).1
    let χ₁ : (Language.ring.sum Language.order).Formula (α ⊕ Fin n) := χ₀.mapFreeVar g
    refine ⟨BoundedFormula.unshiftFormula χ₁, isQF_mapFreeVar g hχ₀_qf |>.unshiftFormula,
      fun M v xs ↦ ?_⟩
    have hχ_real : χ₁.Realize (Sum.elim v xs) ↔ χ₀.Realize (Sum.elim v xs ∘ g) :=
      BoundedFormula.realize_mapFreeVar g χ₀ (Sum.elim v xs) default
    have hχ₀_M : (ψ₁.restrictFreeVar e).ex.Realize (Sum.elim v xs ∘ g) default ↔
        χ₀.Realize (Sum.elim v xs ∘ g) :=
      hχ₀_iff.realize_bd_iff (M := M) (v := Sum.elim v xs ∘ g) (xs := default)
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_ex,
      BoundedFormula.realize_unshiftFormula,
      hχ_real, ← hχ₀_M, BoundedFormula.realize_ex]
    refine exists_congr fun y ↦ ?_
    rw [show Fin.snoc (default : Fin 0 → M) y = ![y] from funext fun i ↦ by fin_cases i; rfl,
      hψ₁_real v xs y]
    exact (BoundedFormula.realize_restrictFreeVar (Sum.elim v xs) (fun a ↦ by simp [g])).symm
  exact hqe.isModelComplete

private def embOfStrictMono {E R : Type*}
    [Field E] [LinearOrder E] [CompatibleRing E]
    [Language.order.Structure E] [(Language.ring.sum Language.order).OrderedStructure E]
    [Field R] [LinearOrder R] [CompatibleRing R]
    [Language.order.Structure R] [(Language.ring.sum Language.order).OrderedStructure R]
    (f : E →+* R) (hf : StrictMono f) : E ↪[Language.ring.sum Language.order] R where
  toFun := f; inj' := f.injective
  map_fun' {_} fn x := by
    rcases fn with fn | fn
    · rw [LHom.funMap_sumInl, LHom.funMap_sumInl]; cases fn <;> simp
    · exact isEmptyElim fn
  map_rel' {_} rl x := by
    rcases rl with rl | rl
    · exact isEmptyElim rl
    · cases rl; change RelMap leSymb (f ∘ x) ↔ RelMap leSymb x; simp [hf.le_iff_le]

/-- **Completeness of `Theory.RCF`**: the first-order theory of real closed ordered fields is
complete in `Language.ring.sum Language.order`. -/
theorem rcf_isComplete : Theory.RCF.IsComplete := by
  rw [Theory.IsComplete.isComplete_iff_models_elementarily_equivalent]
  refine ⟨rcf_isSatisfiable, fun M₁ M₂ ↦
    withRCFPair M₁ M₂ fun R₁ R₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₁ e₂ ↦ ?_⟩
  let E₁ := algebraicClosure ℚ R₁; let E₂ := algebraicClosure ℚ R₂
  have _ : IsStrictOrderedRing E₁ := E₁.toSubalgebra.toIsStrictOrderedRing
  have _ : IsStrictOrderedRing E₂ := E₂.toSubalgebra.toIsStrictOrderedRing
  let _ := compatibleRingOfRing E₁; let _ := compatibleRingOfRing E₂
  let _ := Language.orderStructure E₁; let _ := Language.orderStructure E₂
  let e_iso := (orderedRingIsoEquiv E₁ E₂).symm (IsRealClosure.orderRingIso ℚ E₁ E₂)
  let el₁ := isModelComplete_RCF.elementaryEmbeddingOfEmbedding
    (embOfStrictMono (algebraMap E₁ R₁) fun _ _ h ↦ h)
  let el₂ := isModelComplete_RCF.elementaryEmbeddingOfEmbedding
    (embOfStrictMono (algebraMap E₂ R₂) fun _ _ h ↦ h)
  exact e₁.toElementaryEmbedding.elementarilyEquivalent.trans
    ((el₁.elementarilyEquivalent.symm.trans
      (e_iso.toElementaryEmbedding.elementarilyEquivalent.trans el₂.elementarilyEquivalent)).trans
      e₂.symm.toElementaryEmbedding.elementarilyEquivalent)

end Papers.arxiv_2604_28067
