module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.RectMatMulCW4Data
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourth-Power Coppersmith–Winograd Three-Stage Laser Bound

This module proves the master three-stage fourth-power Coppersmith–Winograd Laser Method theorem
`rectMatMulExp_le_of_cw4_intGibbs` on `(CW_q^3)^{\otimes 4}` over an arbitrary field `F`,
chaining Stage 1 (`exists_zeroOut_tight3_of_intGibbs`), Stage 2 and Stage 3
(`exists_zeroOut_tight3_prod_of_intGibbs`), and Stage 4 (`asymp_sum_ineq_mmTensor`) with zero
KL-divergence penalty.
-/

namespace Papers.arxiv_2602_11975

public section

/-- Stage-1 block factorization into boundary and interior Kronecker products. -/
private lemma stage1_block_sameMode (F : Type*) [Field F] {q N N2 L2 : ℕ}
    (eInt : Fin L2 ≃ cw4IntSupport)
    (u u₁₀ : Fin N → cw4Support) (pat₂ : Fin N2 → Fin L2)
    (hcnt_eq : ∀ v : cw4Support,
      (Finset.univ.filter fun t : Fin N => u t = v).card =
        (Finset.univ.filter fun t : Fin N => u₁₀ t = v).card)
    (hcnt_pat : ∀ i : Fin L2,
      (Finset.univ.filter fun t : Fin N =>
          u₁₀ t = ⟨(eInt i).1, (Finset.mem_filter.mp (eInt i).2).1⟩).card =
        (Finset.univ.filter fun t : Fin N2 => pat₂ t = i).card) :
    SameModeEquiv
      (fun idx : ∀ j : Fin 3, ∀ t : Fin N,
          {x : Fin 2 → Fin 2 → Fin (q + 2) // cw4Blk q x = (u t).1 j} =>
        (cw4Tensor F q).kronPow N (fun j t => (idx j t).1))
      ((Tensor.kronPi fun t : {t : Fin N // (u₁₀ t).1 ∉ cw4IntSupport} =>
          cw4Block F q (u₁₀ t.1).1).kron
        (Tensor.kronPi fun t : Fin N2 => cw4Block F q (eInt (pat₂ t)).1)) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_equiv_of_card_filter_eq (u₁ := u) (u₂ := u₁₀) hcnt_eq
  have hreidx : SameModeEquiv
      (fun idx : ∀ j : Fin 3, ∀ t : Fin N,
          {x : Fin 2 → Fin 2 → Fin (q + 2) // cw4Blk q x = (u t).1 j} =>
        (cw4Tensor F q).kronPow N (fun j t => (idx j t).1))
      (Tensor.kronPi fun t : Fin N => cw4Block F q (u₁₀ t).1) := by
    have h1 : SameModeEquiv
        (fun idx : ∀ j : Fin 3, ∀ t : Fin N,
            {x : Fin 2 → Fin 2 → Fin (q + 2) // cw4Blk q x = (u t).1 j} =>
          (cw4Tensor F q).kronPow N (fun j t => (idx j t).1))
        (Tensor.kronPi fun t : Fin N => cw4Block F q (u₁₀ (σ t)).1) :=
      ⟨fun j => Equiv.piCongrRight fun t => Equiv.subtypeEquivRight fun x => by rw [hσ t],
        fun _ => rfl⟩
    exact h1.trans (kronPi_reindex_sameMode σ fun t => cw4Block F q (u₁₀ t).1)
  have hspl := kronPi_split_sameMode (P := fun t : Fin N => (u₁₀ t).1 ∉ cw4IntSupport)
    (fun t => cw4Block F q (u₁₀ t).1)
  have hint_eq : SameModeEquiv
      (Tensor.kronPi fun t : {t : Fin N // ¬ ((u₁₀ t).1 ∉ cw4IntSupport)} =>
        cw4Block F q (u₁₀ t.1).1)
      (Tensor.kronPi fun t : Fin N2 => cw4Block F q (eInt (pat₂ t)).1) := by
    let uInt : {t : Fin N // ¬ ((u₁₀ t).1 ∉ cw4IntSupport)} → Fin L2 := fun t =>
      eInt.symm ⟨(u₁₀ t.1).1, not_not.mp t.2⟩
    obtain ⟨σ2, hσ2⟩ := exists_equiv_of_card_filter_eq (u₁ := uInt) (u₂ := pat₂) fun i => by
      have hbij : (Finset.univ.filter fun t : {t : Fin N // ¬ ((u₁₀ t).1 ∉ cw4IntSupport)} =>
            uInt t = i).card =
          (Finset.univ.filter fun t : Fin N =>
            u₁₀ t = ⟨(eInt i).1, (Finset.mem_filter.mp (eInt i).2).1⟩).card := by
        refine Finset.card_bij (fun t _ => t.1) (fun t ht => ?_)
          (fun _ _ _ _ h => Subtype.ext h) (fun t ht => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          have h' : (⟨(u₁₀ t.1).1, not_not.mp t.2⟩ : cw4IntSupport) = eInt i := by
            rw [← ht, eInt.apply_symm_apply]
          exact Subtype.ext (congrArg (fun x : cw4IntSupport => x.1) h')
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          have hmem : (u₁₀ t).1 ∈ cw4IntSupport := by rw [ht]; exact (eInt i).2
          refine ⟨⟨t, not_not.mpr hmem⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, uInt]
          apply eInt.injective; rw [eInt.apply_symm_apply]
          exact Subtype.ext (congrArg (fun x : cw4Support => x.1) ht)
      rw [hbij, hcnt_pat i]
    have hstep : SameModeEquiv
        (Tensor.kronPi fun t : {t : Fin N // ¬ ((u₁₀ t).1 ∉ cw4IntSupport)} =>
          cw4Block F q (u₁₀ t.1).1)
        (Tensor.kronPi fun t : {t : Fin N // ¬ ((u₁₀ t).1 ∉ cw4IntSupport)} =>
          cw4Block F q (eInt (pat₂ (σ2 t))).1) := by
      refine SameModeEquiv.kronPi fun t => ?_
      have heq : (u₁₀ t.1).1 = (eInt (pat₂ (σ2 t))).1 := by
        rw [hσ2 t]; dsimp only [uInt]; rw [eInt.apply_symm_apply]
      exact ⟨fun j => Equiv.subtypeEquivRight fun x => by rw [heq], fun _ => rfl⟩
    exact hstep.trans (kronPi_reindex_sameMode σ2 fun t => cw4Block F q (eInt (pat₂ t)).1)
  exact hreidx.trans (hspl.trans ((SameModeEquiv.refl _).kron hint_eq))

/-- Stage-2 block factorization into level-2 boundary and interior Kronecker products. -/
private lemma stage2_block_sameMode (F : Type*) [Field F] {q N2 N3 L2 : ℕ}
    (eInt : Fin L2 ≃ cw4IntSupport)
    (pat₂ : Fin N2 → Fin L2) (pat₃ : Fin N3 → Fin 3)
    (u u₂₀ : Fin N2 → Σ i : Fin L2, cw4Splits (eInt i).1)
    (hu_pat : ∀ t : Fin N2, (u t).1 = pat₂ t)
    (hcnt_eq : ∀ p : Σ i : Fin L2, cw4Splits (eInt i).1,
      (Finset.univ.filter fun t : Fin N2 => u t = p).card =
        (Finset.univ.filter fun t : Fin N2 => u₂₀ t = p).card)
    (hcnt_pat3 : ∀ k : Fin 3,
      (Finset.univ.filter fun p : Fin N2 × Fin 2 =>
          mkLvl2Word eInt u₂₀ p = ⟨cw2IntVec k, cw2IntVec_mem k⟩).card =
        (Finset.univ.filter fun t : Fin N3 => pat₃ t = k).card) :
    SameModeEquiv
      (fun idx : ∀ j : Fin 3, ∀ t : Fin N2,
          {x : {x : Fin 2 → Fin 2 → Fin (q + 2) // cw4Blk q x = (eInt (pat₂ t)).1 j} //
            cw2Blk q (x.1 0) = (u t).2.1 j} =>
        Tensor.kronPi (fun t : Fin N2 => cw4Block F q (eInt (pat₂ t)).1)
          (fun j t => (idx j t).1))
      ((Tensor.kronPi fun p : {p : Fin N2 × Fin 2 // isBnd2 (mkLvl2Word eInt u₂₀ p)} =>
          cw2Block F q (mkLvl2Word eInt u₂₀ p.1).1).kron
        (Tensor.kronPi fun t : Fin N3 => cw2Block F q (cw2IntVec (pat₃ t)))) := by
  classical
  let lvl2Word := mkLvl2Word eInt u₂₀
  obtain ⟨σu, hσu⟩ := exists_equiv_of_card_filter_eq (u₁ := u) (u₂ := u₂₀) hcnt_eq
  have h1 : SameModeEquiv
      (fun idx : ∀ j : Fin 3, ∀ t : Fin N2,
          {x : {x : Fin 2 → Fin 2 → Fin (q + 2) // cw4Blk q x = (eInt (pat₂ t)).1 j} //
            cw2Blk q (x.1 0) = (u t).2.1 j} =>
        Tensor.kronPi (fun t : Fin N2 => cw4Block F q (eInt (pat₂ t)).1)
          (fun j t => (idx j t).1))
      (Tensor.kronPi fun t : Fin N2 =>
        (cw2Block F q (u₂₀ t).2.1).kron
          (cw2Block F q (cw4SplitRem (eInt (u₂₀ t).1).1 (u₂₀ t).2.1))) := by
    have ha : SameModeEquiv
        (Tensor.kronPi fun t : Fin N2 =>
          fun idx : ∀ j : Fin 3,
              {x : {x : Fin 2 → Fin 2 → Fin (q + 2) // cw4Blk q x = (eInt (pat₂ t)).1 j} //
                cw2Blk q (x.1 0) = (u t).2.1 j} =>
            cw4Block F q (eInt (pat₂ t)).1 (fun j => (idx j).1))
        (Tensor.kronPi fun t : Fin N2 =>
          (cw2Block F q (u t).2.1).kron
            (cw2Block F q (cw4SplitRem (eInt (u t).1).1 (u t).2.1))) := by
      refine SameModeEquiv.kronPi fun t => ?_
      have hp := hu_pat t
      have htr : SameModeEquiv
          (fun idx : ∀ j : Fin 3,
              {x : {x : Fin 2 → Fin 2 → Fin (q + 2) // cw4Blk q x = (eInt (pat₂ t)).1 j} //
                cw2Blk q (x.1 0) = (u t).2.1 j} =>
            cw4Block F q (eInt (pat₂ t)).1 (fun j => (idx j).1))
          (fun idx : ∀ j : Fin 3,
              {x : {x : Fin 2 → Fin 2 → Fin (q + 2) // cw4Blk q x = (eInt (u t).1).1 j} //
                cw2Blk q (x.1 0) = (u t).2.1 j} =>
            cw4Block F q (eInt (u t).1).1 (fun j => (idx j).1)) :=
        ⟨fun j => Equiv.subtypeEquiv (Equiv.subtypeEquivRight fun x => by rw [hp])
          (fun _ => Iff.rfl), fun _ => rfl⟩
      exact htr.trans (cw4Block_midSubblock_sameMode F q (u t).2)
    have hb : SameModeEquiv
        (Tensor.kronPi fun t : Fin N2 =>
          (cw2Block F q (u t).2.1).kron
            (cw2Block F q (cw4SplitRem (eInt (u t).1).1 (u t).2.1)))
        (Tensor.kronPi fun t : Fin N2 =>
          (cw2Block F q (u₂₀ (σu t)).2.1).kron
            (cw2Block F q (cw4SplitRem (eInt (u₂₀ (σu t)).1).1 (u₂₀ (σu t)).2.1))) := by
      refine SameModeEquiv.kronPi fun t => ?_
      have hEq := hσu t
      have h1' : (u t).2.1 = (u₂₀ (σu t)).2.1 := by rw [← hEq]
      have h2' : cw4SplitRem (eInt (u t).1).1 (u t).2.1 =
          cw4SplitRem (eInt (u₂₀ (σu t)).1).1 (u₂₀ (σu t)).2.1 := by rw [← hEq]
      exact SameModeEquiv.kron
        ⟨fun j => Equiv.subtypeEquivRight fun x => by rw [h1'], fun _ => rfl⟩
        ⟨fun j => Equiv.subtypeEquivRight fun x => by rw [h2'], fun _ => rfl⟩
    have hc := kronPi_reindex_sameMode σu fun t : Fin N2 =>
      (cw2Block F q (u₂₀ t).2.1).kron
        (cw2Block F q (cw4SplitRem (eInt (u₂₀ t).1).1 (u₂₀ t).2.1))
    exact ha.trans (hb.trans hc)
  have h2 : SameModeEquiv
      (Tensor.kronPi fun t : Fin N2 =>
        (cw2Block F q (u₂₀ t).2.1).kron
          (cw2Block F q (cw4SplitRem (eInt (u₂₀ t).1).1 (u₂₀ t).2.1)))
      (Tensor.kronPi fun p : Fin N2 × Fin 2 => cw2Block F q (lvl2Word p).1) := by
    let eM : ∀ j : Fin 3,
        (∀ t : Fin N2,
          {x : Fin 2 → Fin (q + 2) // cw2Blk q x = (u₂₀ t).2.1 j} ×
          {x : Fin 2 → Fin (q + 2) //
            cw2Blk q x = cw4SplitRem (eInt (u₂₀ t).1).1 (u₂₀ t).2.1 j}) ≃
        (∀ p : Fin N2 × Fin 2,
          {x : Fin 2 → Fin (q + 2) // cw2Blk q x = (lvl2Word p).1 j}) := fun _ =>
      { toFun := fun f p => match p with | (t, 0) => (f t).1 | (t, 1) => (f t).2
        invFun := fun g t => (g (t, 0), g (t, 1))
        left_inv := fun _ => rfl
        right_inv := fun g => by funext ⟨t, b⟩; fin_cases b <;> rfl }
    refine ⟨eM, fun idx => ?_⟩
    simp only [Tensor.kronPi_apply, Tensor.kron_apply, Fintype.prod_prod_type, Fin.prod_univ_two]
    refine Finset.prod_congr rfl fun _ _ => rfl
  have h3 := kronPi_split_sameMode (P := fun p => isBnd2 (lvl2Word p))
    (fun p => cw2Block F q (lvl2Word p).1)
  have h4 : SameModeEquiv
      (Tensor.kronPi fun p : {p : Fin N2 × Fin 2 // ¬ isBnd2 (lvl2Word p)} =>
        cw2Block F q (lvl2Word p.1).1)
      (Tensor.kronPi fun t : Fin N3 => cw2Block F q (cw2IntVec (pat₃ t))) := by
    let intIdx : {p : Fin N2 × Fin 2 // ¬ isBnd2 (lvl2Word p)} → Fin 3 :=
      fun p => ((cw2Support_isInt_iff (lvl2Word p.1)).mp (not_not.mp p.2)).choose
    have hintIdx_spec : ∀ p, (lvl2Word p.1).1 = cw2IntVec (intIdx p) :=
      fun p => ((cw2Support_isInt_iff (lvl2Word p.1)).mp (not_not.mp p.2)).choose_spec
    obtain ⟨σ3, hσ3⟩ := exists_equiv_of_card_filter_eq (u₁ := intIdx) (u₂ := pat₃) fun k => by
      have hbij : (Finset.univ.filter fun p : {p : Fin N2 × Fin 2 // ¬ isBnd2 (lvl2Word p)} =>
            intIdx p = k).card =
          (Finset.univ.filter fun p : Fin N2 × Fin 2 =>
            lvl2Word p = ⟨cw2IntVec k, cw2IntVec_mem k⟩).card := by
        refine Finset.card_bij (fun p _ => p.1) (fun p hp => ?_)
          (fun _ _ _ _ h => Subtype.ext h) (fun p hp => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact Subtype.ext (by rw [hintIdx_spec p, hp])
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hne : ¬ isBnd2 (lvl2Word p) := by
            rw [hp]; simp only [isBnd2_iff]; push Not; fin_cases k <;> decide
          refine ⟨⟨p, hne⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hspec := hintIdx_spec ⟨p, hne⟩; rw [hp] at hspec
          have hkinj : Function.Injective cw2IntVec := by
            intro a b hab; fin_cases a <;> fin_cases b <;>
              first | rfl | exact absurd hab (by decide)
          exact hkinj hspec.symm
      rw [hbij, hcnt_pat3 k]
    have hstep : SameModeEquiv
        (Tensor.kronPi fun p : {p : Fin N2 × Fin 2 // ¬ isBnd2 (lvl2Word p)} =>
          cw2Block F q (lvl2Word p.1).1)
        (Tensor.kronPi fun p : {p : Fin N2 × Fin 2 // ¬ isBnd2 (lvl2Word p)} =>
          cw2Block F q (cw2IntVec (pat₃ (σ3 p)))) := by
      refine SameModeEquiv.kronPi fun p => ?_
      have heq : (lvl2Word p.1).1 = cw2IntVec (pat₃ (σ3 p)) := by rw [hσ3 p, hintIdx_spec p]
      exact ⟨fun j => Equiv.subtypeEquivRight fun x => by rw [heq], fun _ => rfl⟩
    exact hstep.trans (kronPi_reindex_sameMode σ3 fun t => cw2Block F q (cw2IntVec (pat₃ t)))
  exact h1.trans (h2.trans (h3.trans ((SameModeEquiv.refl _).kron h4)))

/-- Stage-3 block factorization into Kronecker products of rectangular matrix-multiplication
tensors. -/
private lemma stage3_block_sameMode (F : Type*) [Field F] {q N3 : ℕ}
    (pat₃ : Fin N3 → Fin 3) (u u₃₀ : Fin N3 → Σ k : Fin 3, cw2IntSupport k)
    (hu_pat : ∀ t : Fin N3, (u t).1 = pat₃ t)
    (hcnt_eq : ∀ p : Σ k : Fin 3, cw2IntSupport k,
      (Finset.univ.filter fun t : Fin N3 => u t = p).card =
        (Finset.univ.filter fun t : Fin N3 => u₃₀ t = p).card) :
    SameModeEquiv
      (fun idx : ∀ j : Fin 3, ∀ t : Fin N3,
          {x : {x : Fin 2 → Fin (q + 2) // cw2Blk q x = cw2IntVec (pat₃ t) j} //
            cwBlk q (x.1 0) = (u t).2.1 j} =>
        Tensor.kronPi (fun t : Fin N3 => cw2Block F q (cw2IntVec (pat₃ t)))
          (fun j t => (idx j t).1))
      (Tensor.kronPi fun t : Fin N3 =>
        mmTensor F (cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1).1
          (cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1).2.1
          (cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1).2.2) := by
  classical
  obtain ⟨σu, hσu⟩ := exists_equiv_of_card_filter_eq (u₁ := u) (u₂ := u₃₀) hcnt_eq
  have ha : SameModeEquiv
      (Tensor.kronPi fun t : Fin N3 =>
        fun idx : ∀ j : Fin 3,
            {x : {x : Fin 2 → Fin (q + 2) // cw2Blk q x = cw2IntVec (pat₃ t) j} //
              cwBlk q (x.1 0) = (u t).2.1 j} =>
          cw2Block F q (cw2IntVec (pat₃ t)) (fun j => (idx j).1))
      (Tensor.kronPi fun t : Fin N3 =>
        mmTensor F (cw2IntSubDims q (u t).1 (u t).2.1).1
          (cw2IntSubDims q (u t).1 (u t).2.1).2.1
          (cw2IntSubDims q (u t).1 (u t).2.1).2.2) := by
    refine SameModeEquiv.kronPi fun t => ?_
    have hp := hu_pat t
    have htr : SameModeEquiv
        (fun idx : ∀ j : Fin 3,
            {x : {x : Fin 2 → Fin (q + 2) // cw2Blk q x = cw2IntVec (pat₃ t) j} //
              cwBlk q (x.1 0) = (u t).2.1 j} =>
          cw2Block F q (cw2IntVec (pat₃ t)) (fun j => (idx j).1))
        (fun idx : ∀ j : Fin 3,
            {x : {x : Fin 2 → Fin (q + 2) // cw2Blk q x = cw2IntVec (u t).1 j} //
              cwBlk q (x.1 0) = (u t).2.1 j} =>
          cw2Block F q (cw2IntVec (u t).1) (fun j => (idx j).1)) :=
      ⟨fun j => Equiv.subtypeEquiv (Equiv.subtypeEquivRight fun x => by rw [hp])
        (fun _ => Iff.rfl), fun _ => rfl⟩
    exact htr.trans (cw2Int_subblock_sameMode F q (u t).1 (u t).2)
  have hb : SameModeEquiv
      (Tensor.kronPi fun t : Fin N3 =>
        mmTensor F (cw2IntSubDims q (u t).1 (u t).2.1).1
          (cw2IntSubDims q (u t).1 (u t).2.1).2.1
          (cw2IntSubDims q (u t).1 (u t).2.1).2.2)
      (Tensor.kronPi fun t : Fin N3 =>
        mmTensor F (cw2IntSubDims q (u₃₀ (σu t)).1 (u₃₀ (σu t)).2.1).1
          (cw2IntSubDims q (u₃₀ (σu t)).1 (u₃₀ (σu t)).2.1).2.1
          (cw2IntSubDims q (u₃₀ (σu t)).1 (u₃₀ (σu t)).2.1).2.2) := by
    refine SameModeEquiv.kronPi fun t => ?_
    have hEq := hσu t
    have hdim : cw2IntSubDims q (u t).1 (u t).2.1 =
        cw2IntSubDims q (u₃₀ (σu t)).1 (u₃₀ (σu t)).2.1 := by rw [← hEq]
    have h1' := congrArg Prod.fst hdim
    have h2' := congrArg (fun x => x.2.1) hdim
    have h3' := congrArg (fun x => x.2.2) hdim
    refine ⟨fun j => match j with
      | 0 => Equiv.prodCongr (finCongr h1') (finCongr h2')
      | 1 => Equiv.prodCongr (finCongr h2') (finCongr h3')
      | 2 => Equiv.prodCongr (finCongr h3') (finCongr h1'), fun idx => ?_⟩
    simp only [mmTensor_apply]; congr 1; refine propext ?_
    change _ ↔ finCongr h2' (idx 0).2 = finCongr h2' (idx 1).1 ∧
      finCongr h3' (idx 1).2 = finCongr h3' (idx 2).1 ∧
      finCongr h1' (idx 2).2 = finCongr h1' (idx 0).1
    simp only [Equiv.apply_eq_iff_eq]
  have hc := kronPi_reindex_sameMode σu fun t : Fin N3 =>
    mmTensor F (cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1).1
      (cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1).2.1
      (cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1).2.2
  exact ha.trans (hb.trans hc)

/-- Atomic-length wrapper combining Stages 1–3 into a single border-rank bound on a direct sum
of rectangular matrix multiplication tensors `mmTensor F BL_tot A_tot BL_tot`. -/
private lemma cw4_threeStage_borderRank (F : Type*) [Field F] {q N N2 N3 L2 : ℕ}
    (eInt : Fin L2 ≃ cw4IntSupport)
    (U₁ : Finset (Fin N → cw4Support))
    (hU₁_inj : ∀ j : Fin 3,
      Set.InjOn (fun (u : Fin N → cw4Support) => coordWord u j) (U₁ : Set (Fin N → cw4Support)))
    (hU₁_closed : ∀ v : Fin N → cw4Support,
      (∀ j : Fin 3, coordWord v j ∈ U₁.image (fun u => coordWord u j)) → v ∈ U₁)
    (u₁₀ : Fin N → cw4Support)
    (hU₁_cnt : ∀ u ∈ U₁, ∀ v : cw4Support,
      (Finset.univ.filter fun t : Fin N => u t = v).card =
        (Finset.univ.filter fun t : Fin N => u₁₀ t = v).card)
    (pat₂ : Fin N2 → Fin L2)
    (hcnt_pat2 : ∀ i : Fin L2,
      (Finset.univ.filter fun t : Fin N =>
          u₁₀ t = ⟨(eInt i).1, (Finset.mem_filter.mp (eInt i).2).1⟩).card =
        (Finset.univ.filter fun t : Fin N2 => pat₂ t = i).card)
    (U₂ : Finset (Fin N2 → Σ i : Fin L2, cw4Splits (eInt i).1))
    (hU₂_pat : ∀ u ∈ U₂, ∀ t : Fin N2, (u t).1 = pat₂ t)
    (hU₂_inj : ∀ j : Fin 3,
      Set.InjOn
        (fun (u : Fin N2 → Σ i : Fin L2, cw4Splits (eInt i).1) t =>
          (⟨(u t).1, (u t).2.1 j⟩ : Σ _ : Fin L2, Fin 5))
        (U₂ : Set _))
    (hU₂_closed : ∀ v : Fin N2 → Σ i : Fin L2, cw4Splits (eInt i).1,
      (∀ j : Fin 3, (fun t => (⟨(v t).1, (v t).2.1 j⟩ : Σ _ : Fin L2, Fin 5)) ∈
        U₂.image (fun u t => ⟨(u t).1, (u t).2.1 j⟩)) → v ∈ U₂)
    (u₂₀ : Fin N2 → Σ i : Fin L2, cw4Splits (eInt i).1)
    (hU₂_cnt : ∀ u ∈ U₂, ∀ p : Σ i : Fin L2, cw4Splits (eInt i).1,
      (Finset.univ.filter fun t : Fin N2 => u t = p).card =
        (Finset.univ.filter fun t : Fin N2 => u₂₀ t = p).card)
    (pat₃ : Fin N3 → Fin 3)
    (hcnt_pat3 : ∀ k : Fin 3,
      (Finset.univ.filter fun p : Fin N2 × Fin 2 =>
          mkLvl2Word eInt u₂₀ p = ⟨cw2IntVec k, cw2IntVec_mem k⟩).card =
        (Finset.univ.filter fun t : Fin N3 => pat₃ t = k).card)
    (U₃ : Finset (Fin N3 → Σ k : Fin 3, cw2IntSupport k))
    (hU₃_pat : ∀ u ∈ U₃, ∀ t : Fin N3, (u t).1 = pat₃ t)
    (hU₃_inj : ∀ j : Fin 3,
      Set.InjOn
        (fun (u : Fin N3 → Σ k : Fin 3, cw2IntSupport k) t =>
          (⟨(u t).1, (u t).2.1 j⟩ : Σ _ : Fin 3, Fin 3))
        (U₃ : Set _))
    (hU₃_closed : ∀ v : Fin N3 → Σ k : Fin 3, cw2IntSupport k,
      (∀ j : Fin 3, (fun t => (⟨(v t).1, (v t).2.1 j⟩ : Σ _ : Fin 3, Fin 3)) ∈
        U₃.image (fun u t => ⟨(u t).1, (u t).2.1 j⟩)) → v ∈ U₃)
    (u₃₀ : Fin N3 → Σ k : Fin 3, cw2IntSupport k)
    (hU₃_cnt : ∀ u ∈ U₃, ∀ p : Σ k : Fin 3, cw2IntSupport k,
      (Finset.univ.filter fun t : Fin N3 => u t = p).card =
        (Finset.univ.filter fun t : Fin N3 => u₃₀ t = p).card)
    (hB_eq :
      (∏ t : {t : Fin N // (u₁₀ t).1 ∉ cw4IntSupport}, (cw4BndDims q (u₁₀ t.1).1).2.2) *
      (∏ p : {p : Fin N2 × Fin 2 // isBnd2 (mkLvl2Word eInt u₂₀ p)},
        (cw2BndDims q (mkLvl2Word eInt u₂₀ p.1).1).2.2) *
      (∏ t : Fin N3, (cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1).2.2) =
      (∏ t : {t : Fin N // (u₁₀ t).1 ∉ cw4IntSupport}, (cw4BndDims q (u₁₀ t.1).1).1) *
      (∏ p : {p : Fin N2 × Fin 2 // isBnd2 (mkLvl2Word eInt u₂₀ p)},
        (cw2BndDims q (mkLvl2Word eInt u₂₀ p.1).1).1) *
      (∏ t : Fin N3, (cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1).1)) :
    HasBorderRankLe
      (Tensor.dsum fun _ : Fin (U₁.card * U₂.card * U₃.card) =>
        mmTensor F
          ((∏ t : {t : Fin N // (u₁₀ t).1 ∉ cw4IntSupport}, (cw4BndDims q (u₁₀ t.1).1).1) *
            (∏ p : {p : Fin N2 × Fin 2 // isBnd2 (mkLvl2Word eInt u₂₀ p)},
              (cw2BndDims q (mkLvl2Word eInt u₂₀ p.1).1).1) *
            (∏ t : Fin N3, (cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1).1))
          ((∏ t : {t : Fin N // (u₁₀ t).1 ∉ cw4IntSupport}, (cw4BndDims q (u₁₀ t.1).1).2.1) *
            (∏ p : {p : Fin N2 × Fin 2 // isBnd2 (mkLvl2Word eInt u₂₀ p)},
              (cw2BndDims q (mkLvl2Word eInt u₂₀ p.1).1).2.1) *
            (∏ t : Fin N3, (cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1).2.1))
          ((∏ t : {t : Fin N // (u₁₀ t).1 ∉ cw4IntSupport}, (cw4BndDims q (u₁₀ t.1).1).1) *
            (∏ p : {p : Fin N2 × Fin 2 // isBnd2 (mkLvl2Word eInt u₂₀ p)},
              (cw2BndDims q (mkLvl2Word eInt u₂₀ p.1).1).1) *
            (∏ t : Fin N3, (cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1).1)))
      ((q + 2) ^ (4 * N)) := by
  classical
  have hbr_N : HasBorderRankLe ((cw4Tensor F q).kronPow N) ((q + 2) ^ (4 * N)) := by
    have h := HasBorderRankLe.kronPi (fun _ : Fin N => hasBorderRankLe_cw4Tensor F q)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at h
    exact h
  have hStage1_res := blockZeroOut_isRestriction (by omega) (cw4Tensor F q)
    (fun _ => cw4Blk q) cw4Tensor_support U₁ hU₁_inj hU₁_closed
  let M₁_bnd := Tensor.kronPi fun t : {t : Fin N // (u₁₀ t).1 ∉ cw4IntSupport} =>
    cw4Block F q (u₁₀ t.1).1
  let M₁_int := Tensor.kronPi fun t : Fin N2 => cw4Block F q (eInt (pat₂ t)).1
  have hStage1_blockEq : ∀ u : U₁,
      SameModeEquiv (blockSubtensor (cw4Tensor F q) (fun _ => cw4Blk q) u.1)
        (M₁_bnd.kron M₁_int) := fun u => by
    have hpi : SameModeEquiv (blockSubtensor (cw4Tensor F q) (fun _ => cw4Blk q) u.1)
        (fun idx : ∀ j : Fin 3, ∀ t : Fin N,
            {x : Fin 2 → Fin 2 → Fin (q + 2) // cw4Blk q x = (u.1 t).1 j} =>
          (cw4Tensor F q).kronPow N (fun j t => (idx j t).1)) :=
      ⟨fun _ =>
        { toFun := fun f t => ⟨f.1 t, f.2 t⟩
          invFun := fun g => ⟨fun t => (g t).1, fun t => (g t).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl },
        fun _ => rfl⟩
    exact hpi.trans (stage1_block_sameMode F eInt u.1 u₁₀ pat₂ (hU₁_cnt u.1 u.2) hcnt_pat2)
  have hbr_Stage1 : HasBorderRankLe
      (Tensor.dsum fun _ : Fin U₁.card => M₁_bnd.kron M₁_int) ((q + 2) ^ (4 * N)) :=
    (hbr_N.of_isRestriction hStage1_res).of_isEquiv
      ((dsum_equiv_fin_sameMode
          ((Fintype.equivFin U₁).trans (finCongr (Fintype.card_coe U₁))) _).trans
        (dsumSigma_sameMode_dsum_of_nonempty hStage1_blockEq)).toIsEquiv
  have hStage2_res := blockZeroOut_fixedPat_isRestriction
    (T := fun i : Fin L2 => cw4Block F q (eInt i).1)
    (blk := fun i _ x => cw2Blk q (x.1 0))
    (Φ := fun i => cw4Splits (eInt i).1)
    (fun i idx h => cw4Block_midSupport idx h)
    pat₂ U₂ hU₂_pat hU₂_inj hU₂_closed
  let M₂_bnd := Tensor.kronPi fun p : {p : Fin N2 × Fin 2 // isBnd2 (mkLvl2Word eInt u₂₀ p)} =>
    cw2Block F q (mkLvl2Word eInt u₂₀ p.1).1
  let M₂_int := Tensor.kronPi fun t : Fin N3 => cw2Block F q (cw2IntVec (pat₃ t))
  have hStage2_blockEq : ∀ u : U₂,
      SameModeEquiv
        (fun idx : ∀ j : Fin 3, ∀ t : Fin N2,
            {x : {x : Fin 2 → Fin 2 → Fin (q + 2) // cw4Blk q x = (eInt (pat₂ t)).1 j} //
              cw2Blk q (x.1 0) = (u.1 t).2.1 j} =>
          Tensor.kronPi (fun t : Fin N2 => cw4Block F q (eInt (pat₂ t)).1)
            (fun j t => (idx j t).1))
        (M₂_bnd.kron M₂_int) := fun u =>
    stage2_block_sameMode F eInt pat₂ pat₃ u.1 u₂₀ (hU₂_pat u.1 u.2)
      (hU₂_cnt u.1 u.2) hcnt_pat3
  have hStage2_dsum :
      IsRestriction (Tensor.dsum fun _ : Fin U₂.card => M₂_bnd.kron M₂_int) M₁_int :=
    ((dsum_equiv_fin_sameMode
        ((Fintype.equivFin U₂).trans (finCongr (Fintype.card_coe U₂))) _).trans
      (dsumSigma_sameMode_dsum_of_nonempty hStage2_blockEq)).isRestriction.trans hStage2_res
  have hbr_Stage2 : HasBorderRankLe
      (Tensor.dsum fun _ : Fin (U₁.card * U₂.card) => (M₁_bnd.kron M₂_bnd).kron M₂_int)
      ((q + 2) ^ (4 * N)) := by
    have h := hasBorderRankLe_dsum_chain_right hbr_Stage1 hStage2_dsum
    have hassoc : IsEquiv
        (Tensor.dsum fun _ : Fin (U₁.card * U₂.card) => (M₁_bnd.kron M₂_bnd).kron M₂_int)
        (Tensor.dsum fun _ : Fin (U₁.card * U₂.card) => M₁_bnd.kron (M₂_bnd.kron M₂_int)) := by
      have hA : SameModeEquiv ((M₁_bnd.kron M₂_bnd).kron M₂_int)
          (M₁_bnd.kron (M₂_bnd.kron M₂_int)) :=
        ⟨fun _ => Equiv.prodAssoc _ _ _, fun idx => by simp [Tensor.kron_apply, mul_assoc]⟩
      rw [Tensor.dsum_const_eq_diag_kron, Tensor.dsum_const_eq_diag_kron]
      exact (SameModeEquiv.kron (SameModeEquiv.refl _) hA).toIsEquiv
    exact h.of_isEquiv hassoc
  have hStage3_res := blockZeroOut_fixedPat_isRestriction
    (T := fun k : Fin 3 => cw2Block F q (cw2IntVec k))
    (blk := fun _ _ x => cwBlk q (x.1 0))
    (Φ := cw2IntSupport) (fun k idx h => cw2Int_fineSupport k idx h)
    pat₃ U₃ hU₃_pat hU₃_inj hU₃_closed
  let M₃_final := Tensor.kronPi fun t : Fin N3 =>
    mmTensor F (cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1).1
      (cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1).2.1
      (cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1).2.2
  have hStage3_blockEq : ∀ u : U₃,
      SameModeEquiv
        (fun idx : ∀ j : Fin 3, ∀ t : Fin N3,
            {x : {x : Fin 2 → Fin (q + 2) // cw2Blk q x = cw2IntVec (pat₃ t) j} //
              cwBlk q (x.1 0) = (u.1 t).2.1 j} =>
          Tensor.kronPi (fun t : Fin N3 => cw2Block F q (cw2IntVec (pat₃ t)))
            (fun j t => (idx j t).1)) M₃_final := fun u =>
    stage3_block_sameMode F pat₃ u.1 u₃₀ (hU₃_pat u.1 u.2) (hU₃_cnt u.1 u.2)
  have hStage3_dsum : IsRestriction (Tensor.dsum fun _ : Fin U₃.card => M₃_final) M₂_int :=
    ((dsum_equiv_fin_sameMode
        ((Fintype.equivFin U₃).trans (finCongr (Fintype.card_coe U₃))) _).trans
      (dsumSigma_sameMode_dsum_of_nonempty hStage3_blockEq)).isRestriction.trans hStage3_res
  have hbr_Stage3 := hasBorderRankLe_dsum_chain_right hbr_Stage2 hStage3_dsum
  let d1L : {t : Fin N // (u₁₀ t).1 ∉ cw4IntSupport} → ℕ × ℕ × ℕ :=
    fun t => cw4BndDims q (u₁₀ t.1).1
  let d2L : {p : Fin N2 × Fin 2 // isBnd2 (mkLvl2Word eInt u₂₀ p)} → ℕ × ℕ × ℕ :=
    fun p => cw2BndDims q (mkLvl2Word eInt u₂₀ p.1).1
  let d3L : Fin N3 → ℕ × ℕ × ℕ := fun t => cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1
  let A1 := ∏ t, (d1L t).2.1; let B1L := ∏ t, (d1L t).1; let B1R := ∏ t, (d1L t).2.2
  let A2 := ∏ p, (d2L p).2.1; let B2L := ∏ p, (d2L p).1; let B2R := ∏ p, (d2L p).2.2
  let A3 := ∏ t, (d3L t).2.1; let B3L := ∏ t, (d3L t).1; let B3R := ∏ t, (d3L t).2.2
  let A_tot := A1 * A2 * A3; let BL_tot := B1L * B2L * B3L; let BR_tot := B1R * B2R * B3R
  have hM1_mm : SameModeEquiv M₁_bnd (mmTensor F B1L A1 B1R) := by
    obtain ⟨e, he⟩ := mmTensor_kronPi_sameMode F (fun t => (d1L t).1) (fun t => (d1L t).2.1)
      (fun t => (d1L t).2.2)
    exact (SameModeEquiv.kronPi fun t : {t : Fin N // (u₁₀ t).1 ∉ cw4IntSupport} =>
      cw4Block_bnd_sameMode F q (u₁₀ t.1).2 t.2).trans ⟨e, he⟩
  have hM2_mm : SameModeEquiv M₂_bnd (mmTensor F B2L A2 B2R) := by
    obtain ⟨e, he⟩ := mmTensor_kronPi_sameMode F (fun p => (d2L p).1) (fun p => (d2L p).2.1)
      (fun p => (d2L p).2.2)
    exact (SameModeEquiv.kronPi fun p : {p : Fin N2 × Fin 2 // isBnd2 (mkLvl2Word eInt u₂₀ p)} =>
      cw2Block_bnd_sameMode F q (mkLvl2Word eInt u₂₀ p.1).2 p.2).trans ⟨e, he⟩
  have hM3_mm : SameModeEquiv M₃_final (mmTensor F B3L A3 B3R) := by
    obtain ⟨e, he⟩ := mmTensor_kronPi_sameMode F (fun t => (d3L t).1) (fun t => (d3L t).2.1)
      (fun t => (d3L t).2.2)
    exact ⟨e, he⟩
  have hMall_mm : SameModeEquiv ((M₁_bnd.kron M₂_bnd).kron M₃_final)
      (mmTensor F BL_tot A_tot BR_tot) := by
    obtain ⟨e12, he12⟩ := mmTensor_kron_sameMode F B1L A1 B1R B2L A2 B2R
    obtain ⟨e123, he123⟩ :=
      mmTensor_kron_sameMode F (B1L * B2L) (A1 * A2) (B1R * B2R) B3L A3 B3R
    exact (((hM1_mm.kron hM2_mm).trans ⟨e12, he12⟩).kron hM3_mm).trans ⟨e123, he123⟩
  have hEq_dsum : IsEquiv
      (Tensor.dsum fun _ : Fin (U₁.card * U₂.card * U₃.card) => mmTensor F BL_tot A_tot BL_tot)
      (Tensor.dsum fun _ : Fin (U₁.card * U₂.card * U₃.card) =>
        (M₁_bnd.kron M₂_bnd).kron M₃_final) := by
    rw [Tensor.dsum_const_eq_diag_kron, Tensor.dsum_const_eq_diag_kron]
    have hBR : SameModeEquiv (mmTensor F BL_tot A_tot BL_tot)
        (mmTensor F BL_tot A_tot BR_tot) := by
      refine ⟨fun j => match j with
        | 0 => Equiv.refl _
        | 1 => Equiv.prodCongr (Equiv.refl _) (finCongr hB_eq.symm)
        | 2 => Equiv.prodCongr (finCongr hB_eq.symm) (Equiv.refl _), fun idx => ?_⟩
      simp only [mmTensor_apply]; congr 1; refine propext ?_
      change _ ↔ (idx 0).2 = (idx 1).1 ∧
        finCongr hB_eq.symm (idx 1).2 = finCongr hB_eq.symm (idx 2).1 ∧
        (idx 2).2 = (idx 0).1
      simp only [Equiv.apply_eq_iff_eq]
    exact (SameModeEquiv.kron (SameModeEquiv.refl _) (hBR.trans hMall_mm.symm)).toIsEquiv
  exact hbr_Stage3.of_isEquiv hEq_dsum

private lemma mul_cancel_div1 {a b c d : ℝ} (hd : d ≠ 0) :
    a * b * c = a * d * (b / d * c) := by field_simp [hd]

private lemma mul_cancel_div2 {m l i d w c : ℝ} (hl : l ≠ 0) (hd : d ≠ 0) :
    m * i * w * c = m * l * i * d * (w / (l * d) * c) := by field_simp [hl, hd]

private lemma mul_cancel_div3 {m l d x y a b : ℝ} (hl : l ≠ 0) (hd : d ≠ 0)
    (ha : a + b ≠ 0) (hy : x + y ≠ 0) (c0 c1 c2 q : ℝ) :
    m * (c0 * (2 * (x + y)) * (2 * a) + c1 * (2 * (a + b)) * (2 * y) +
        c2 * (2 * (a + b)) * (2 * y)) * q =
      m * l * (2 * (a + b) * (2 * (x + y))) * d *
        ((c0 / (l * d) * (a / (a + b)) +
          (c1 / (l * d) + c2 / (l * d)) * (y / (x + y))) * q) := by
  field_simp [hl, hd, ha, hy]; ring

private lemma mul_cancel_div3B {m l d x y a b : ℝ} (hl : l ≠ 0) (hd : d ≠ 0)
    (ha : a + b ≠ 0) (hy : x + y ≠ 0) (c0 c1 c2 q : ℝ) :
    m * (c0 * (2 * (x + y)) * (2 * b) + c1 * (2 * (a + b)) * (2 * y) +
        c2 * (2 * (a + b)) * (2 * x)) * q =
      m * l * (2 * (a + b) * (2 * (x + y))) * d *
        ((c0 / (l * d) * (b / (a + b)) + c1 / (l * d) * (y / (x + y)) +
          c2 / (l * d) * (x / (x + y))) * q) := by
  field_simp [hl, hd, ha, hy]

private lemma mul_cancel_h2 {m l i d2 d4 w e : ℝ} (hd2 : d2 ≠ 0) (hd4 : d4 ≠ 0) :
    m * i * d2 * (w * l / d2 * e) = m * l * i * d4 * (w / d4 * e) := by
  field_simp [hd2, hd4]

private lemma cw4_H3_scale {m₀ L_mid D4 Din0 Din1 D3_tot N : ℕ}
    (hD3_ne : (D3_tot : ℝ) ≠ 0) (hLmid_ne : (L_mid : ℝ) ≠ 0) (hD4_ne : (D4 : ℝ) ≠ 0)
    (hN_cast : (N : ℝ) = (m₀ : ℝ) * (L_mid : ℝ) * ((Din0 : ℝ) * (Din1 : ℝ)) * (D4 : ℝ))
    (k0 k1 k2 : ℕ) (w0 w1 w2 eP eR : ℝ)
    (hw0 : (k0 : ℝ) / ((L_mid : ℝ) * (D4 : ℝ)) = w0)
    (hw1 : (k1 : ℝ) / ((L_mid : ℝ) * (D4 : ℝ)) = w1)
    (hw2 : (k2 : ℝ) / ((L_mid : ℝ) * (D4 : ℝ)) = w2)
    (S3 H3 : Fin 3 → ℝ)
    (hS0 : S3 0 = ((k0 * Din1 * Din0 : ℕ) : ℝ) / (D3_tot : ℝ) * 1 +
      ((k1 * Din0 * Din1 : ℕ) : ℝ) / (D3_tot : ℝ) * eR +
      ((k2 * Din0 * Din1 : ℕ) : ℝ) / (D3_tot : ℝ) * 1)
    (hS1 : S3 1 = ((k0 * Din1 * Din0 : ℕ) : ℝ) / (D3_tot : ℝ) * 1 +
      ((k1 * Din0 * Din1 : ℕ) : ℝ) / (D3_tot : ℝ) * 1 +
      ((k2 * Din0 * Din1 : ℕ) : ℝ) / (D3_tot : ℝ) * eR)
    (hS2 : S3 2 = ((k0 * Din1 * Din0 : ℕ) : ℝ) / (D3_tot : ℝ) * eP +
      ((k1 * Din0 * Din1 : ℕ) : ℝ) / (D3_tot : ℝ) * 1 +
      ((k2 * Din0 * Din1 : ℕ) : ℝ) / (D3_tot : ℝ) * 1)
    (hH0 : H3 0 = w0 + w1 * eR + w2)
    (hH1 : H3 1 = w0 + w1 + w2 * eR)
    (hH2 : H3 2 = w0 * eP + w1 + w2) :
    ∀ j : Fin 3, ((m₀ * D3_tot : ℕ) : ℝ) * S3 j = (N : ℝ) * H3 j := by
  intro j
  match j with
  | 0 =>
    rw [hS0, hH0, ← hw0, ← hw1, ← hw2, hN_cast]; push_cast
    field_simp [hD3_ne, hLmid_ne, hD4_ne]
  | 1 =>
    rw [hS1, hH1, ← hw0, ← hw1, ← hw2, hN_cast]; push_cast
    field_simp [hD3_ne, hLmid_ne, hD4_ne]
  | 2 =>
    rw [hS2, hH2, ← hw0, ← hw1, ← hw2, hN_cast]; push_cast
    field_simp [hD3_ne, hLmid_ne, hD4_ne]

/-- Atomic-parameter computation of the combined Stage-1/2/3 matrix-multiplication dimensions,
symmetry `BR_tot = BL_tot`, positivity, and exact logarithms `log A_tot = N * lnA`,
`log BL_tot = N * lnB`. -/
private lemma cw4_log_dims {q N N2 N3 L2 m₀ m₁ m₂ L_mid D4 pa pb ra rb : ℕ}
    (hq : 2 ≤ q) (hLmid_pos : 0 < L_mid) (hD4_pos : 0 < D4)
    (hpa : 0 < pa) (hpb : 0 < pb) (hra : 0 < ra) (hrb : 0 < rb)
    (a4 : Fin 3 → Fin 9 → ℕ) (ha4_sym : a4 1 = a4 0)
    (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ)
    (hD4_eq : D4 = cw4Weight1Tot a4)
    (hN_eq : N = m₁ * D4)
    (hm1_eq : m₁ = m₀ * L_mid * (2 * (pa + pb) * (2 * (ra + rb))))
    (hm2_eq : m₂ = m₀ * (2 * (pa + pb) * (2 * (ra + rb))))
    (eInt : Fin L2 ≃ cw4IntSupport)
    (cnt2 : cw2Support → ℕ)
    (hcnt2_ratio : ∀ u : cw2Support,
      (cnt2 u : ℝ) / ((L_mid * D4 : ℕ) : ℝ) = cw4Level2Weight a4 amid u)
    (hcnt2_sym : ∀ u : cw2Support, cnt2 ⟨swap01 u.1, swap01_cw2Support u.2⟩ = cnt2 u)
    (hcnt2_12 : cnt2 ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ = cnt2 ⟨cw2IntVec 2, cw2IntVec_mem 2⟩)
    (u₁₀ : Fin N → cw4Support)
    (htc_u10 : ∀ v : cw4Support,
      (Finset.univ.filter fun t : Fin N => u₁₀ t = v).card = m₁ * cw4Weight1 a4 v)
    (u₂₀ : Fin N2 → Σ i : Fin L2, cw4Splits (eInt i).1)
    (hlvl2_cnt : ∀ u : cw2Support,
      (Finset.univ.filter fun p : Fin N2 × Fin 2 => mkLvl2Word eInt u₂₀ p = u).card =
        m₂ * cnt2 u)
    (u₃₀ : Fin N3 → Σ k : Fin 3, cw2IntSupport k)
    (hU₃_cnt : ∀ (k : Fin 3) (w : cw2IntSupport k),
      (Finset.univ.filter fun t : Fin N3 => u₃₀ t = ⟨k, w⟩).card =
        m₀ * ((![cnt2 ⟨cw2IntVec 0, cw2IntVec_mem 0⟩ * (2 * (ra + rb)),
          cnt2 ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ * (2 * (pa + pb)),
          cnt2 ⟨cw2IntVec 2, cw2IntVec_mem 2⟩ * (2 * (pa + pb))] k) *
          (cw4Stage3Factors pa pb ra rb k 0 (w.1 0) *
            cw4Stage3Factors pa pb ra rb k 1 (w.1 1) *
            cw4Stage3Factors pa pb ra rb k 2 (w.1 2)))) :
    let A1 := ∏ t : {t : Fin N // (u₁₀ t).1 ∉ cw4IntSupport}, (cw4BndDims q (u₁₀ t.1).1).2.1
    let B1L := ∏ t : {t : Fin N // (u₁₀ t).1 ∉ cw4IntSupport}, (cw4BndDims q (u₁₀ t.1).1).1
    let B1R := ∏ t : {t : Fin N // (u₁₀ t).1 ∉ cw4IntSupport}, (cw4BndDims q (u₁₀ t.1).1).2.2
    let A2 := ∏ p : {p : Fin N2 × Fin 2 // isBnd2 (mkLvl2Word eInt u₂₀ p)},
      (cw2BndDims q (mkLvl2Word eInt u₂₀ p.1).1).2.1
    let B2L := ∏ p : {p : Fin N2 × Fin 2 // isBnd2 (mkLvl2Word eInt u₂₀ p)},
      (cw2BndDims q (mkLvl2Word eInt u₂₀ p.1).1).1
    let B2R := ∏ p : {p : Fin N2 × Fin 2 // isBnd2 (mkLvl2Word eInt u₂₀ p)},
      (cw2BndDims q (mkLvl2Word eInt u₂₀ p.1).1).2.2
    let A3 := ∏ t : Fin N3, (cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1).2.1
    let B3L := ∏ t : Fin N3, (cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1).1
    let B3R := ∏ t : Fin N3, (cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1).2.2
    B1R * B2R * B3R = B1L * B2L * B3L ∧
    0 < A1 * A2 * A3 ∧ 0 < B1L * B2L * B3L ∧
    Real.log ((A1 * A2 * A3 : ℕ) : ℝ) = (N : ℝ) * cw4LnA q a4 amid pa pb ra rb ∧
    Real.log ((B1L * B2L * B3L : ℕ) : ℝ) = (N : ℝ) * cw4LnB q a4 amid pa pb ra rb := by
  classical
  intro A1 B1L B1R A2 B2L B2R A3 B3L B3R
  let Din0 : ℕ := 2 * (pa + pb)
  let Din1 : ℕ := 2 * (ra + rb)
  let L_in : ℕ := Din0 * Din1
  let c3 : Fin 3 → ℕ := ![cnt2 ⟨cw2IntVec 0, cw2IntVec_mem 0⟩ * Din1,
    cnt2 ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ * Din0, cnt2 ⟨cw2IntVec 2, cw2IntVec_mem 2⟩ * Din0]
  have hA1_prod : A1 = ∏ v : cw4Support with v.1 2 = 0,
      (cw4Coeff q (v.1 0).1) ^ (m₁ * cw4Weight1 a4 v) := by
    have heq : A1 = ∏ t : {t : Fin N // (u₁₀ t).1 ∉ cw4IntSupport},
        if (u₁₀ t.1).1 2 = 0 then cw4Coeff q ((u₁₀ t.1).1 0).1 else 1 := by
      refine Finset.prod_congr rfl fun t _ => ?_
      simp only [cw4BndDims_eq]; split_ifs <;> rfl
    rw [heq]
    exact prod_sub_of_count (P := fun v : cw4Support => v.1 ∉ cw4IntSupport)
      (Q := fun v : cw4Support => v.1 2 = 0)
      (fun v hv h => (Finset.mem_filter.mp h).2.2.2 hv)
      (fun v => cw4Coeff q (v.1 0).1) u₁₀ (fun v => m₁ * cw4Weight1 a4 v) htc_u10
  have hB1L_prod : B1L = ∏ v : cw4Support with v.1 1 = 0 ∧ v.1 2 ≠ 0,
      (cw4Coeff q (v.1 0).1) ^ (m₁ * cw4Weight1 a4 v) := by
    rw [show B1L = ∏ t : {t : Fin N // (u₁₀ t).1 ∉ cw4IntSupport},
        if (u₁₀ t.1).1 1 = 0 ∧ (u₁₀ t.1).1 2 ≠ 0 then cw4Coeff q ((u₁₀ t.1).1 0).1 else 1 from
      Finset.prod_congr rfl fun t _ => cw4BndDims_fst q (u₁₀ t.1).1]
    exact prod_sub_of_count (P := fun v : cw4Support => v.1 ∉ cw4IntSupport)
      (Q := fun v : cw4Support => v.1 1 = 0 ∧ v.1 2 ≠ 0)
      (fun v hv h => (Finset.mem_filter.mp h).2.2.1 hv.1)
      (fun v => cw4Coeff q (v.1 0).1) u₁₀ (fun v => m₁ * cw4Weight1 a4 v) htc_u10
  have hB1R_prod : B1R = ∏ v : cw4Support with v.1 0 = 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 ≠ 0,
      (cw4Coeff q (v.1 1).1) ^ (m₁ * cw4Weight1 a4 v) := by
    rw [show B1R = ∏ t : {t : Fin N // (u₁₀ t).1 ∉ cw4IntSupport},
        if (u₁₀ t.1).1 0 = 0 ∧ (u₁₀ t.1).1 1 ≠ 0 ∧ (u₁₀ t.1).1 2 ≠ 0 then
          cw4Coeff q ((u₁₀ t.1).1 1).1 else 1 from
      Finset.prod_congr rfl fun t _ => cw4BndDims_snd_snd q t.2]
    exact prod_sub_of_count (P := fun v : cw4Support => v.1 ∉ cw4IntSupport)
      (Q := fun v : cw4Support => v.1 0 = 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 ≠ 0)
      (fun v hv h => (Finset.mem_filter.mp h).2.1 hv.1)
      (fun v => cw4Coeff q (v.1 1).1) u₁₀ (fun v => m₁ * cw4Weight1 a4 v) htc_u10
  have hB1_eq : B1R = B1L := by
    rw [hB1R_prod, hB1L_prod, Finset.prod_filter, Finset.prod_filter]
    refine Finset.prod_bij (fun v _ => ⟨swap01 v.1, swap01_cw4Support v.2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (swap01_inj (congrArg Subtype.val h)))
      (fun v _ => ⟨⟨swap01 v.1, swap01_cw4Support v.2⟩, Finset.mem_univ _,
        Subtype.ext (swap01_involutive v.1)⟩)
      (fun v _ => ?_)
    rw [cw4Weight1_swap01 ha4_sym v]
    simp only [swap01_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    split_ifs with hL hR hR
    · rfl
    · exact absurd ⟨hL.1, hL.2.2⟩ hR
    · have h1 : v.1 1 = 0 := by by_contra h1ne; exact hL ⟨hR.1, h1ne, hR.2⟩
      have hcoeff0 : cw4Coeff q 0 = 1 := cw4Coeff_zero q
      rw [h1, Fin.val_zero, hcoeff0, one_pow]
    · rfl
  have hA2_prod : A2 = ∏ u : cw2Support with u.1 2 = 0, (cw2Coeff q (u.1 0).1) ^ (m₂ * cnt2 u) := by
    have heq : A2 = ∏ p : {p : Fin N2 × Fin 2 // isBnd2 (mkLvl2Word eInt u₂₀ p)},
        if (mkLvl2Word eInt u₂₀ p.1).1 2 = 0 then
          cw2Coeff q ((mkLvl2Word eInt u₂₀ p.1).1 0).1 else 1 := by
      refine Finset.prod_congr rfl fun p _ => ?_
      simp only [cw2BndDims_eq]; split_ifs <;> rfl
    rw [heq]
    exact prod_sub_of_count (P := isBnd2) (Q := fun u : cw2Support => u.1 2 = 0)
      (fun u hu h => h.2.2 hu) (fun u => cw2Coeff q (u.1 0).1) (mkLvl2Word eInt u₂₀)
      (fun u => m₂ * cnt2 u) hlvl2_cnt
  have hB2L_prod : B2L = ∏ u : cw2Support with u.1 1 = 0 ∧ u.1 2 ≠ 0,
      (cw2Coeff q (u.1 0).1) ^ (m₂ * cnt2 u) := by
    rw [show B2L = ∏ p : {p : Fin N2 × Fin 2 // isBnd2 (mkLvl2Word eInt u₂₀ p)},
        if (mkLvl2Word eInt u₂₀ p.1).1 1 = 0 ∧ (mkLvl2Word eInt u₂₀ p.1).1 2 ≠ 0 then
          cw2Coeff q ((mkLvl2Word eInt u₂₀ p.1).1 0).1 else 1 from
      Finset.prod_congr rfl fun p _ => cw2BndDims_fst q (mkLvl2Word eInt u₂₀ p.1).1]
    exact prod_sub_of_count (P := isBnd2) (Q := fun u : cw2Support => u.1 1 = 0 ∧ u.1 2 ≠ 0)
      (fun u hu h => h.2.1 hu.1) (fun u => cw2Coeff q (u.1 0).1) (mkLvl2Word eInt u₂₀)
      (fun u => m₂ * cnt2 u) hlvl2_cnt
  have hB2R_prod : B2R = ∏ u : cw2Support with u.1 0 = 0 ∧ u.1 1 ≠ 0 ∧ u.1 2 ≠ 0,
      (cw2Coeff q (u.1 1).1) ^ (m₂ * cnt2 u) := by
    rw [show B2R = ∏ p : {p : Fin N2 × Fin 2 // isBnd2 (mkLvl2Word eInt u₂₀ p)},
        if (mkLvl2Word eInt u₂₀ p.1).1 0 = 0 ∧ (mkLvl2Word eInt u₂₀ p.1).1 1 ≠ 0 ∧
            (mkLvl2Word eInt u₂₀ p.1).1 2 ≠ 0 then
          cw2Coeff q ((mkLvl2Word eInt u₂₀ p.1).1 1).1 else 1 from
      Finset.prod_congr rfl fun p _ => cw2BndDims_snd_snd q p.2]
    exact prod_sub_of_count (P := isBnd2)
      (Q := fun u : cw2Support => u.1 0 = 0 ∧ u.1 1 ≠ 0 ∧ u.1 2 ≠ 0)
      (fun u hu h => h.1 hu.1) (fun u => cw2Coeff q (u.1 1).1) (mkLvl2Word eInt u₂₀)
      (fun u => m₂ * cnt2 u) hlvl2_cnt
  have hB2_eq : B2R = B2L := by
    rw [hB2R_prod, hB2L_prod, Finset.prod_filter, Finset.prod_filter]
    refine Finset.prod_bij (fun u _ => ⟨swap01 u.1, swap01_cw2Support u.2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (swap01_inj (congrArg Subtype.val h)))
      (fun u _ => ⟨⟨swap01 u.1, swap01_cw2Support u.2⟩, Finset.mem_univ _,
        Subtype.ext (swap01_involutive u.1)⟩)
      (fun u _ => ?_)
    rw [hcnt2_sym u]
    simp only [swap01_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    split_ifs with hL hR hR
    · rfl
    · exact absurd ⟨hL.1, hL.2.2⟩ hR
    · have h1 : u.1 1 = 0 := by by_contra h1ne; exact hL ⟨hR.1, h1ne, hR.2⟩
      have hcoeff0 : cw2Coeff q 0 = 1 := rfl
      rw [h1, Fin.val_zero, hcoeff0, one_pow]
    · rfl
  have hStage3_prods := stage3_dim_prods (q := q) c3 u₃₀ hU₃_cnt
  dsimp only at hStage3_prods
  have hB3_eq : B3R = B3L := by
    dsimp only [B3R, B3L]
    rw [hStage3_prods.2.1, hStage3_prods.2.2]
    refine congrArg (q ^ ·) ?_
    dsimp only [c3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hcnt2_12]; ring
  have hN_cast : (N : ℝ) = (m₁ : ℝ) * (D4 : ℝ) := by rw [hN_eq, Nat.cast_mul]
  have hm1_cast : (m₁ : ℝ) = (m₀ : ℝ) * (L_mid : ℝ) * (L_in : ℝ) := by
    rw [hm1_eq, Nat.cast_mul, Nat.cast_mul]
  have hm2_cast : (m₂ : ℝ) = (m₀ : ℝ) * (L_in : ℝ) := by rw [hm2_eq, Nat.cast_mul]
  have hLD_cast : ((L_mid * D4 : ℕ) : ℝ) = (L_mid : ℝ) * (D4 : ℝ) := Nat.cast_mul L_mid D4
  have hLin_cast : (L_in : ℝ) = (Din0 : ℝ) * (Din1 : ℝ) := Nat.cast_mul Din0 Din1
  have hDin0_cast : (Din0 : ℝ) = 2 * ((pa : ℝ) + (pb : ℝ)) := by
    dsimp only [Din0]; rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  have hDin1_cast : (Din1 : ℝ) = 2 * ((ra : ℝ) + (rb : ℝ)) := by
    dsimp only [Din1]; rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  have hD4_ne : (D4 : ℝ) ≠ 0 := by exact_mod_cast hD4_pos.ne'
  have hLmid_ne : (L_mid : ℝ) ≠ 0 := by exact_mod_cast hLmid_pos.ne'
  have hlog_A1 : Real.log (A1 : ℝ) = (N : ℝ) *
      ∑ v : cw4Support with v.1 2 = 0, cw4Prob1 a4 v * Real.log (cw4Coeff q (v.1 0).1 : ℝ) := by
    rw [hA1_prod, Nat.cast_prod, Real.log_prod]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Nat.cast_pow, Real.log_pow, hN_cast, Nat.cast_mul]
      simp only [cw4Prob1_eq]; rw [← hD4_eq]; exact mul_cancel_div1 hD4_ne
    · intro v _; exact_mod_cast (pow_pos (cw4Coeff_pos (by omega) (by omega)) _).ne'
  have hlog_B1L : Real.log (B1L : ℝ) = (N : ℝ) *
      ∑ v : cw4Support with v.1 1 = 0 ∧ v.1 2 ≠ 0,
        cw4Prob1 a4 v * Real.log (cw4Coeff q (v.1 0).1 : ℝ) := by
    rw [hB1L_prod, Nat.cast_prod, Real.log_prod]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Nat.cast_pow, Real.log_pow, hN_cast, Nat.cast_mul]
      simp only [cw4Prob1_eq]; rw [← hD4_eq]; exact mul_cancel_div1 hD4_ne
    · intro v _; exact_mod_cast (pow_pos (cw4Coeff_pos (by omega) (by omega)) _).ne'
  have hlog_A2 : Real.log (A2 : ℝ) = (N : ℝ) *
      ∑ u : cw2Support with u.1 2 = 0,
        cw4Level2Weight a4 amid u * Real.log (cw2Coeff q (u.1 0).1 : ℝ) := by
    rw [hA2_prod, Nat.cast_prod, Real.log_prod]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Nat.cast_pow, Real.log_pow, ← hcnt2_ratio u, hLD_cast, Nat.cast_mul, hN_cast,
        hm1_cast, hm2_cast]
      exact mul_cancel_div2 hLmid_ne hD4_ne
    · intro u _; exact_mod_cast (pow_pos (cw2Coeff_pos (by omega) (by omega)) _).ne'
  have hlog_B2L : Real.log (B2L : ℝ) = (N : ℝ) *
      ∑ u : cw2Support with u.1 1 = 0 ∧ u.1 2 ≠ 0,
        cw4Level2Weight a4 amid u * Real.log (cw2Coeff q (u.1 0).1 : ℝ) := by
    rw [hB2L_prod, Nat.cast_prod, Real.log_prod]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Nat.cast_pow, Real.log_pow, ← hcnt2_ratio u, hLD_cast, Nat.cast_mul, hN_cast,
        hm1_cast, hm2_cast]
      exact mul_cancel_div2 hLmid_ne hD4_ne
    · intro u _; exact_mod_cast (pow_pos (cw2Coeff_pos (by omega) (by omega)) _).ne'
  have hlog_A3 : Real.log (A3 : ℝ) = (N : ℝ) *
      ((cw4Level2Weight a4 amid ⟨cw2IntVec 0, cw2IntVec_mem 0⟩ *
          ((pa : ℝ) / ((pa : ℝ) + (pb : ℝ))) +
        (cw4Level2Weight a4 amid ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ +
          cw4Level2Weight a4 amid ⟨cw2IntVec 2, cw2IntVec_mem 2⟩) *
          ((rb : ℝ) / ((ra : ℝ) + (rb : ℝ)))) * Real.log (q : ℝ)) := by
    dsimp only [A3]
    rw [hStage3_prods.1, Nat.cast_pow, Real.log_pow,
      ← hcnt2_ratio ⟨cw2IntVec 0, cw2IntVec_mem 0⟩,
      ← hcnt2_ratio ⟨cw2IntVec 1, cw2IntVec_mem 1⟩,
      ← hcnt2_ratio ⟨cw2IntVec 2, cw2IntVec_mem 2⟩,
      hLD_cast, hN_cast, hm1_cast, hLin_cast]
    dsimp only [c3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    rw [hDin0_cast, hDin1_cast]
    exact mul_cancel_div3 hLmid_ne hD4_ne
      (add_pos (Nat.cast_pos.mpr hpa) (Nat.cast_pos.mpr hpb)).ne'
      (add_pos (Nat.cast_pos.mpr hra) (Nat.cast_pos.mpr hrb)).ne' _ _ _ _
  have hlog_B3L : Real.log (B3L : ℝ) = (N : ℝ) *
      ((cw4Level2Weight a4 amid ⟨cw2IntVec 0, cw2IntVec_mem 0⟩ *
          ((pb : ℝ) / ((pa : ℝ) + (pb : ℝ))) +
        cw4Level2Weight a4 amid ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ *
          ((rb : ℝ) / ((ra : ℝ) + (rb : ℝ))) +
        cw4Level2Weight a4 amid ⟨cw2IntVec 2, cw2IntVec_mem 2⟩ *
          ((ra : ℝ) / ((ra : ℝ) + (rb : ℝ)))) *
        Real.log (q : ℝ)) := by
    dsimp only [B3L]
    rw [hStage3_prods.2.1, Nat.cast_pow, Real.log_pow,
      ← hcnt2_ratio ⟨cw2IntVec 0, cw2IntVec_mem 0⟩,
      ← hcnt2_ratio ⟨cw2IntVec 1, cw2IntVec_mem 1⟩,
      ← hcnt2_ratio ⟨cw2IntVec 2, cw2IntVec_mem 2⟩,
      hLD_cast, hN_cast, hm1_cast, hLin_cast]
    dsimp only [c3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    rw [hDin0_cast, hDin1_cast]
    exact mul_cancel_div3B hLmid_ne hD4_ne
      (add_pos (Nat.cast_pos.mpr hpa) (Nat.cast_pos.mpr hpb)).ne'
      (add_pos (Nat.cast_pos.mpr hra) (Nat.cast_pos.mpr hrb)).ne' _ _ _ _
  have hA1_pos : 0 < A1 := Finset.prod_pos fun _ _ => by
    simp only [cw4BndDims_eq]; split_ifs
    · exact cw4Coeff_pos (by omega) (by omega)
    · exact Nat.zero_lt_one
    · exact Nat.zero_lt_one
  have hA2_pos : 0 < A2 := Finset.prod_pos fun _ _ => by
    simp only [cw2BndDims_eq]; split_ifs
    · exact cw2Coeff_pos (by omega) (by omega)
    · exact Nat.zero_lt_one
    · exact Nat.zero_lt_one
  have hA3_pos : 0 < A3 := by dsimp only [A3]; rw [hStage3_prods.1]; exact pow_pos (by omega) _
  have hB1L_pos : 0 < B1L := Finset.prod_pos fun _ _ => by
    simp only [cw4BndDims_eq]; split_ifs
    · exact Nat.zero_lt_one
    · exact cw4Coeff_pos (by omega) (by omega)
    · exact Nat.zero_lt_one
  have hB2L_pos : 0 < B2L := Finset.prod_pos fun _ _ => by
    simp only [cw2BndDims_eq]; split_ifs
    · exact Nat.zero_lt_one
    · exact cw2Coeff_pos (by omega) (by omega)
    · exact Nat.zero_lt_one
  have hB3L_pos : 0 < B3L := by dsimp only [B3L]; rw [hStage3_prods.2.1]; exact pow_pos (by omega) _
  have hAtot_pos : 0 < A1 * A2 * A3 := Nat.mul_pos (Nat.mul_pos hA1_pos hA2_pos) hA3_pos
  have hBtot_pos : 0 < B1L * B2L * B3L := Nat.mul_pos (Nat.mul_pos hB1L_pos hB2L_pos) hB3L_pos
  refine ⟨by rw [hB1_eq, hB2_eq, hB3_eq], hAtot_pos, hBtot_pos, ?_, ?_⟩
  · simp only [cw4LnA_eq]
    rw [Nat.cast_mul, Nat.cast_mul,
      Real.log_mul (mul_pos (Nat.cast_pos.mpr hA1_pos) (Nat.cast_pos.mpr hA2_pos)).ne'
        (Nat.cast_pos.mpr hA3_pos).ne',
      Real.log_mul (Nat.cast_pos.mpr hA1_pos).ne' (Nat.cast_pos.mpr hA2_pos).ne',
      hlog_A1, hlog_A2, hlog_A3]; ring
  · simp only [cw4LnB_eq]
    rw [Nat.cast_mul, Nat.cast_mul,
      Real.log_mul (mul_pos (Nat.cast_pos.mpr hB1L_pos) (Nat.cast_pos.mpr hB2L_pos)).ne'
        (Nat.cast_pos.mpr hB3L_pos).ne',
      Real.log_mul (Nat.cast_pos.mpr hB1L_pos).ne' (Nat.cast_pos.mpr hB2L_pos).ne',
      hlog_B1L, hlog_B2L, hlog_B3L]; ring

private lemma log_card_ge_of_scaled_entropy {N M Ucard : ℕ} {c ε : ℝ}
    (hU : 0 < Ucard) (hε : 0 ≤ ε) (hc : (M : ℝ) ≤ c * (N : ℝ))
    (S H : Fin 3 → ℝ) (hH_sym : H 1 = H 0)
    (hscale : ∀ j : Fin 3, (M : ℝ) * S j = (N : ℝ) * H j)
    (hcard : (2 : ℝ) ^ ((M : ℝ) * (min (S 0) (min (S 1) (S 2)) - ε)) ≤ (Ucard : ℝ)) :
    (N : ℝ) * (min (H 0) (H 2) - c * ε) * Real.log 2 ≤ Real.log (Ucard : ℝ) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := (Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num) _)
    (Nat.cast_pos.mpr hU)).mpr hcard
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  have hmul_min : (M : ℝ) * min (S 0) (min (S 1) (S 2)) = (N : ℝ) * min (H 0) (H 2) := by
    have hnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    rw [mul_min_of_nonneg _ _ hnn, mul_min_of_nonneg _ _ hnn,
      hscale 0, hscale 1, hscale 2, hH_sym, ← min_assoc, min_self,
      mul_min_of_nonneg _ _ (Nat.cast_nonneg N)]
  have hsub : (N : ℝ) * (min (H 0) (H 2) - c * ε) ≤
      (M : ℝ) * (min (S 0) (min (S 1) (S 2)) - ε) := by
    rw [mul_sub, mul_sub, hmul_min]
    have hle : (M : ℝ) * ε ≤ c * (N : ℝ) * ε := mul_le_mul_of_nonneg_right hc hε
    linarith only [hle]
  exact (mul_le_mul_of_nonneg_right hsub hlog2_pos.le).trans hlog

private lemma stage3_entropy_eq (pa pb ra rb : ℕ)
    (hpa : 0 < pa) (hpb : 0 < pb) (hra : 0 < ra) (hrb : 0 < rb)
    (P : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hP : ∀ k j b, P k j b =
      ((∑ w ∈ Finset.univ.filter (fun w : cw2IntSupport k => w.1 j = b),
          cw4Stage3Factors pa pb ra rb k 0 (w.1 0) *
          cw4Stage3Factors pa pb ra rb k 1 (w.1 1) *
          cw4Stage3Factors pa pb ra rb k 2 (w.1 2) : ℕ) : ℝ) /
      ((∑ w : cw2IntSupport k,
          cw4Stage3Factors pa pb ra rb k 0 (w.1 0) *
          cw4Stage3Factors pa pb ra rb k 1 (w.1 1) *
          cw4Stage3Factors pa pb ra rb k 2 (w.1 2) : ℕ) : ℝ)) :
    shannonEntropy (P 0 0) = 1 ∧ shannonEntropy (P 0 1) = 1 ∧
      shannonEntropy (P 0 2) = shannonEntropy (cw4Stage3Dist pa pb) ∧
    shannonEntropy (P 1 0) = shannonEntropy (cw4Stage3Dist ra rb) ∧
      shannonEntropy (P 1 1) = 1 ∧ shannonEntropy (P 1 2) = 1 ∧
    shannonEntropy (P 2 0) = 1 ∧
      shannonEntropy (P 2 1) = shannonEntropy (cw4Stage3Dist ra rb) ∧
      shannonEntropy (P 2 2) = 1 := by
  have hSt3 := shannonEntropy_stage3_eval pa pb ra rb hpa hpb hra hrb
  have hEq : ∀ k j, P k j = fun b =>
      ((∑ w : cw2IntSupport k with w.1 j = b,
          cw4Stage3Factors pa pb ra rb k 0 (w.1 0) *
          cw4Stage3Factors pa pb ra rb k 1 (w.1 1) *
          cw4Stage3Factors pa pb ra rb k 2 (w.1 2) : ℕ) : ℝ) /
      ((∑ w : cw2IntSupport k,
          cw4Stage3Factors pa pb ra rb k 0 (w.1 0) *
          cw4Stage3Factors pa pb ra rb k 1 (w.1 1) *
          cw4Stage3Factors pa pb ra rb k 2 (w.1 2) : ℕ) : ℝ) := fun k j => funext fun b => hP k j b
  simp only [hEq]
  exact hSt3.2.2.2

/-- **Master Fourth-Power CW Three-Stage Laser Theorem**: over any field `F`, for any `q ≥ 2`,
`r, s : ℕ` (`1 ≤ s`), and symmetric positive integer Gibbs certificate `(a4, amid, pa, pb, ra, rb)`
with `lnB > 0` and `r * lnB ≤ s * lnA`,
```
rectMatMulExp F (r / s) ≤
  (4 * Real.log (q + 2) - (min H1_0 H1_2 + min H2_0 H2_2 + min H3_0 H3_2) * Real.log 2) / lnB.
``` -/
theorem rectMatMulExp_le_of_cw4_intGibbs (F : Type*) [Field F]
    {q r s : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s)
    (a4 : Fin 3 → Fin 9 → ℕ) (ha4_pos : ∀ j b, 0 < a4 j b) (ha4_sym : a4 1 = a4 0)
    (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ) (hamid_pos : ∀ v j b, 0 < amid v j b)
    (hamid_sym : ∀ v : cw4IntSupport,
      amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ 0 = amid v 1 ∧
      amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ 1 = amid v 0 ∧
      amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ 2 = amid v 2)
    (pa pb ra rb : ℕ) (hpa : 0 < pa) (hpb : 0 < pb) (hra : 0 < ra) (hrb : 0 < rb)
    (hlnB_pos : 0 < cw4LnB q a4 amid pa pb ra rb)
    (hratio : (r : ℝ) * cw4LnB q a4 amid pa pb ra rb ≤ (s : ℝ) * cw4LnA q a4 amid pa pb ra rb) :
    rectMatMulExp F ((r : ℝ) / (s : ℝ)) ≤
      (4 * Real.log (q + 2 : ℝ) -
        (min (cw4H1 a4 0) (cw4H1 a4 2) +
          min (cw4H2 a4 amid 0) (cw4H2 a4 amid 2) +
          min (cw4H3 a4 amid pa pb ra rb 0) (cw4H3 a4 amid pa pb ra rb 2)) *
          Real.log 2) /
        cw4LnB q a4 amid pa pb ra rb := by
  classical
  let lnA := cw4LnA q a4 amid pa pb ra rb
  let lnB := cw4LnB q a4 amid pa pb ra rb
  let H1_min := min (cw4H1 a4 0) (cw4H1 a4 2)
  let H2_min := min (cw4H2 a4 amid 0) (cw4H2 a4 amid 2)
  let H3_min := min (cw4H3 a4 amid pa pb ra rb 0) (cw4H3 a4 amid pa pb ra rb 2)
  let D4 := cw4Weight1Tot a4
  let L_mid := cw4Lmid amid
  let cnt2 := cw4Cnt2 a4 amid
  obtain ⟨hd4_pos, hD4_pos, hDmid_pos, hLmid_pos, hDmid_dvd, hcnt2_ratio, hcnt2_int_pos,
    hcnt2_sym, hcnt2_12, hsum_le, hsum_cnt2_raw, h3_le⟩ :=
    cw4_cnt2_props a4 ha4_pos ha4_sym amid hamid_pos hamid_sym
  let Din0 : ℕ := 2 * (pa + pb)
  let Din1 : ℕ := 2 * (ra + rb)
  let L_in : ℕ := Din0 * Din1
  have hDin0_pos : 0 < Din0 := by omega
  have hDin1_pos : 0 < Din1 := by omega
  have hLin_pos : 0 < L_in := Nat.mul_pos hDin0_pos hDin1_pos
  have hH1_sym : cw4H1 a4 1 = cw4H1 a4 0 := by
    simp only [cw4H1_eq]; rw [cw4Marg1_swap01 ha4_sym]
  have hH2_sym : cw4H2 a4 amid 1 = cw4H2 a4 amid 0 := cw4H2_swap01 ha4_sym hamid_sym
  have hH3_sym : cw4H3 a4 amid pa pb ra rb 1 = cw4H3 a4 amid pa pb ra rb 0 := by
    rw [cw4H3_one, cw4H3_zero]
    have hw12 : cw4Level2Weight a4 amid ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ =
        cw4Level2Weight a4 amid ⟨cw2IntVec 2, cw2IntVec_mem 2⟩ := by
      rw [← hcnt2_ratio, ← hcnt2_ratio, hcnt2_12]
    rw [hw12]; ring
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let ε : ℝ := δ * lnB / (4 * Real.log 2)
  have hε : 0 < ε := div_pos (mul_pos hδ hlnB_pos) (mul_pos (by norm_num) hlog2_pos)
  obtain ⟨m₁₀, hm₁₀⟩ :=
    exists_zeroOut_tight3_of_intGibbs cw4Support_nonempty cw4Support_tight a4 ha4_pos hε
  let L2 := Fintype.card cw4IntSupport
  have hL2_pos : 1 ≤ L2 := by
    obtain ⟨v₀, hv₀⟩ := cw4IntSupport_nonempty
    exact Fintype.card_pos_iff.mpr ⟨⟨v₀, hv₀⟩⟩
  let eInt : Fin L2 ≃ cw4IntSupport := (Fintype.equivFin cw4IntSupport).symm
  let c2 : Fin L2 → ℕ := fun i =>
    cw4Weight1 a4 ⟨(eInt i).1, (Finset.mem_filter.mp (eInt i).2).1⟩ *
      (L_mid / cw4Weight2Tot amid (eInt i))
  have hc2_pos : ∀ i : Fin L2, 0 < c2 i := fun i =>
    Nat.mul_pos (hd4_pos _)
      (Nat.div_pos (Nat.le_of_dvd hLmid_pos (hDmid_dvd (eInt i))) (hDmid_pos (eInt i)))
  obtain ⟨m₂₀, hm₂₀⟩ := exists_zeroOut_tight3_prod_of_intGibbs hL2_pos
    (B := fun _ => Fin 5) (Φ := fun i => cw4Splits (eInt i).1)
    (fun i => cw4Splits_nonempty (Finset.mem_filter.mp (eInt i).2).1)
    (α := fun _ => cw2Tight) (fun i => cw4Splits_tight (eInt i).1)
    c2 hc2_pos (fun i => amid (eInt i)) (fun i j b => hamid_pos (eInt i) j b) hε
  let a3 := cw4Stage3Factors pa pb ra rb
  have ha3_pos : ∀ (k : Fin 3) (j : Fin 3) (b : Fin 3), 0 < a3 k j b := fun k j b => by
    fin_cases k <;> fin_cases j <;> fin_cases b <;> simp [a3, cw4Stage3Factors_eq] <;> omega
  let c3 : Fin 3 → ℕ := ![cnt2 ⟨cw2IntVec 0, cw2IntVec_mem 0⟩ * Din1,
    cnt2 ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ * Din0, cnt2 ⟨cw2IntVec 2, cw2IntVec_mem 2⟩ * Din0]
  have hc3_pos : ∀ k : Fin 3, 0 < c3 k := fun k => by
    fin_cases k
    · exact Nat.mul_pos (hcnt2_int_pos 0) hDin1_pos
    · exact Nat.mul_pos (hcnt2_int_pos 1) hDin0_pos
    · exact Nat.mul_pos (hcnt2_int_pos 2) hDin0_pos
  obtain ⟨m₃₀, hm₃₀⟩ := exists_zeroOut_tight3_prod_of_intGibbs (L := 3) (by omega)
    (B := fun _ => Fin 3) (Φ := cw2IntSupport) cw2IntSupport_nonempty
    (α := fun _ => cw2IntTight) cw2IntSupport_tight c3 hc3_pos a3 ha3_pos hε
  let m₀ : ℕ := max (max (max 1 m₁₀) (max m₂₀ m₃₀)) (Nat.ceil (Real.log 2 / lnB) + 1)
  have hm₀_pos : 1 ≤ m₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  let m₁ : ℕ := m₀ * L_mid * L_in
  let m₂ : ℕ := m₀ * L_in
  have hm₁_ge : m₁₀ ≤ m₁ := by
    have h1 : m₁₀ ≤ m₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    calc m₁₀ ≤ m₀ := h1
      _ = m₀ * 1 := (mul_one m₀).symm
      _ ≤ m₀ * (L_mid * L_in) := Nat.mul_le_mul_left m₀ (Nat.mul_pos hLmid_pos hLin_pos)
      _ = m₁ := by dsimp only [m₁]; ring
  have hm₂_ge : m₂₀ ≤ m₂ := by
    have h1 : m₂₀ ≤ m₀ :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    calc m₂₀ ≤ m₀ := h1
      _ = m₀ * 1 := (mul_one m₀).symm
      _ ≤ m₀ * L_in := Nat.mul_le_mul_left m₀ hLin_pos
  have hm₃_ge : m₃₀ ≤ m₀ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  obtain ⟨U₁, hU₁_sub, hU₁_inj, hU₁_closed, hU₁_card⟩ := hm₁₀ m₁ hm₁_ge
  obtain ⟨pat₂, hpat₂_cnt, U₂, hU₂_pat, hU₂_cnt, hU₂_inj, hU₂_closed, hU₂_card⟩ := hm₂₀ m₂ hm₂_ge
  obtain ⟨pat₃, hpat₃_cnt, U₃, hU₃_pat, hU₃_cnt, hU₃_inj, hU₃_closed, hU₃_card⟩ := hm₃₀ m₀ hm₃_ge
  let N : ℕ := m₁ * D4
  have hN_pos : 0 < N :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hLmid_pos) hLin_pos) hD4_pos
  have hD2_tot : (∑ i : Fin L2, c2 i * cw4Weight2Tot amid (eInt i)) =
      L_mid * ∑ v : cw4IntSupport, cw4Weight1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ := by
    rw [Finset.mul_sum, ← Equiv.sum_comp eInt]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [c2]; rw [mul_assoc, Nat.div_mul_cancel (hDmid_dvd (eInt i))]; ring
  let D2_tot := ∑ i : Fin L2, c2 i * cw4Weight2Tot amid (eInt i)
  have hD2_le : m₂ * D2_tot ≤ N := by
    calc m₂ * D2_tot
        = m₁ * ∑ v : cw4IntSupport, cw4Weight1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ := by
          dsimp only [D2_tot, m₁, m₂]; rw [hD2_tot]; ring
      _ ≤ m₁ * D4 := Nat.mul_le_mul_left m₁ hsum_le
  have hSt3 := shannonEntropy_stage3_eval pa pb ra rb hpa hpb hra hrb
  have hD3_0 : (∑ w : cw2IntSupport 0, a3 0 0 (w.1 0) * a3 0 1 (w.1 1) * a3 0 2 (w.1 2)) = Din0 :=
    hSt3.1
  have hD3_1 : (∑ w : cw2IntSupport 1, a3 1 0 (w.1 0) * a3 1 1 (w.1 1) * a3 1 2 (w.1 2)) = Din1 :=
    hSt3.2.1
  have hD3_2 : (∑ w : cw2IntSupport 2, a3 2 0 (w.1 0) * a3 2 1 (w.1 1) * a3 2 2 (w.1 2)) = Din1 :=
    hSt3.2.2.1
  let D3_tot := ∑ k : Fin 3, c3 k *
    (∑ w : cw2IntSupport k, a3 k 0 (w.1 0) * a3 k 1 (w.1 1) * a3 k 2 (w.1 2))
  have hD3_tot_eq : D3_tot = L_in *
      (cnt2 ⟨cw2IntVec 0, cw2IntVec_mem 0⟩ + cnt2 ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ +
        cnt2 ⟨cw2IntVec 2, cw2IntVec_mem 2⟩) := by
    dsimp only [D3_tot]; rw [Fin.sum_univ_three, hD3_0, hD3_1, hD3_2]
    simp only [c3, L_in, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have hsum_cnt2 : (∑ u : cw2Support, cnt2 u) = 2 * D2_tot := by
    exact hsum_cnt2_raw.trans (congrArg (2 * ·) hD2_tot.symm)
  have hD3_le : m₀ * D3_tot ≤ 2 * N := by
    calc m₀ * D3_tot
        = m₂ * (cnt2 ⟨cw2IntVec 0, cw2IntVec_mem 0⟩ + cnt2 ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ +
            cnt2 ⟨cw2IntVec 2, cw2IntVec_mem 2⟩) := by rw [hD3_tot_eq]; dsimp only [m₂]; ring
      _ ≤ m₂ * (2 * D2_tot) := Nat.mul_le_mul_left m₂ (hsum_cnt2 ▸ h3_le)
      _ = 2 * (m₂ * D2_tot) := by ring
      _ ≤ 2 * N := Nat.mul_le_mul_left 2 hD2_le
  have hU₁_pos : 0 < U₁.card := by
    by_contra h0; have hc0 : U₁.card = 0 := by omega
    rw [hc0, Nat.cast_zero] at hU₁_card
    exact absurd hU₁_card (not_le.mpr (Real.rpow_pos_of_pos (by norm_num) _))
  have hU₂_pos : 0 < U₂.card := by
    by_contra h0; have hc0 : U₂.card = 0 := by omega
    rw [hc0, Nat.cast_zero] at hU₂_card
    exact absurd hU₂_card (not_le.mpr (Real.rpow_pos_of_pos (by norm_num) _))
  have hU₃_pos : 0 < U₃.card := by
    by_contra h0; have hc0 : U₃.card = 0 := by omega
    rw [hc0, Nat.cast_zero] at hU₃_card
    exact absurd hU₃_card (not_le.mpr (Real.rpow_pos_of_pos (by norm_num) _))
  obtain ⟨u₁₀, hu₁₀⟩ := Finset.card_pos.mp hU₁_pos
  obtain ⟨u₂₀, hu₂₀⟩ := Finset.card_pos.mp hU₂_pos
  obtain ⟨u₃₀, hu₃₀⟩ := Finset.card_pos.mp hU₃_pos
  have htc_u10 : ∀ v : cw4Support,
      (Finset.univ.filter fun t => u₁₀ t = v).card = m₁ * cw4Weight1 a4 v :=
    fun v => congrFun (mem_typeClass.mp (hU₁_sub hu₁₀)) v
  have hlvl2_cnt : ∀ u : cw2Support,
      (Finset.univ.filter fun p => mkLvl2Word eInt u₂₀ p = u).card = m₂ * cnt2 u := fun u => by
    rw [card_mkLvl2Word_eq eInt u₂₀ (fun i w => m₂ * (c2 i * cw4Weight2 amid (eInt i) w))
      (hU₂_cnt u₂₀ hu₂₀) u]
    simp only [cnt2, cw4Cnt2_eq]; rw [Finset.mul_sum, ← Equiv.sum_comp eInt]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only [c2]; ring
  -- **Exact dimension products, symmetry, and logarithms via `cw4_log_dims`**:
  let A1 := ∏ t : {t // (u₁₀ t).1 ∉ cw4IntSupport}, (cw4BndDims q (u₁₀ t.1).1).2.1
  let B1L := ∏ t : {t // (u₁₀ t).1 ∉ cw4IntSupport}, (cw4BndDims q (u₁₀ t.1).1).1
  let B1R := ∏ t : {t // (u₁₀ t).1 ∉ cw4IntSupport}, (cw4BndDims q (u₁₀ t.1).1).2.2
  let A2 := ∏ p : {p // isBnd2 (mkLvl2Word eInt u₂₀ p)},
    (cw2BndDims q (mkLvl2Word eInt u₂₀ p.1).1).2.1
  let B2L := ∏ p : {p // isBnd2 (mkLvl2Word eInt u₂₀ p)},
    (cw2BndDims q (mkLvl2Word eInt u₂₀ p.1).1).1
  let B2R := ∏ p : {p // isBnd2 (mkLvl2Word eInt u₂₀ p)},
    (cw2BndDims q (mkLvl2Word eInt u₂₀ p.1).1).2.2
  let A3 := ∏ t, (cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1).2.1
  let B3L := ∏ t, (cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1).1
  let B3R := ∏ t, (cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1).2.2
  let A_tot := A1 * A2 * A3; let BL_tot := B1L * B2L * B3L; let BR_tot := B1R * B2R * B3R
  have hDims : BR_tot = BL_tot ∧ 0 < A_tot ∧ 0 < BL_tot ∧
      Real.log (A_tot : ℝ) = (N : ℝ) * lnA ∧ Real.log (BL_tot : ℝ) = (N : ℝ) * lnB :=
    cw4_log_dims hq hLmid_pos hD4_pos hpa hpb hra hrb a4 ha4_sym amid rfl rfl rfl rfl
      eInt cnt2 hcnt2_ratio hcnt2_sym hcnt2_12 u₁₀ htc_u10 u₂₀ hlvl2_cnt u₃₀ (hU₃_cnt u₃₀ hu₃₀)
  obtain ⟨hB_eq, hAtot_pos, hBtot_pos, hlog_Atot, hlog_Btot⟩ := hDims
  have hbr_final : HasBorderRankLe
      (Tensor.dsum fun _ : Fin (U₁.card * U₂.card * U₃.card) => mmTensor F BL_tot A_tot BL_tot)
      ((q + 2) ^ (4 * N)) := by
    refine cw4_threeStage_borderRank F eInt U₁ hU₁_inj hU₁_closed u₁₀
      (fun u hu v => (congrFun (mem_typeClass.mp (hU₁_sub hu)) v).trans (htc_u10 v).symm)
      pat₂ (fun i => ?_) U₂ hU₂_pat hU₂_inj hU₂_closed u₂₀
      (fun u hu p => (hU₂_cnt u hu p.1 p.2).trans (hU₂_cnt u₂₀ hu₂₀ p.1 p.2).symm)
      pat₃ (fun k => ?_) U₃ hU₃_pat hU₃_inj hU₃_closed u₃₀
      (fun u hu p => (hU₃_cnt u hu p.1 p.2).trans (hU₃_cnt u₃₀ hu₃₀ p.1 p.2).symm) hB_eq
    · have hp2 : (Finset.univ.filter fun t => pat₂ t = i).card =
          m₂ * (c2 i * cw4Weight2Tot amid (eInt i)) := congrFun hpat₂_cnt i
      rw [htc_u10, hp2]
      dsimp only [m₁, m₂, c2]
      have hdiv : (L_mid / cw4Weight2Tot amid (eInt i)) * cw4Weight2Tot amid (eInt i) = L_mid :=
        Nat.div_mul_cancel (hDmid_dvd (eInt i))
      calc m₀ * L_mid * L_in * cw4Weight1 a4 ⟨(eInt i).1, (Finset.mem_filter.mp (eInt i).2).1⟩
          = m₀ * L_in * (cw4Weight1 a4 ⟨(eInt i).1, (Finset.mem_filter.mp (eInt i).2).1⟩ *
              ((L_mid / cw4Weight2Tot amid (eInt i)) * cw4Weight2Tot amid (eInt i))) := by
            rw [hdiv]; ring
        _ = _ := by ring
    · have hp3 : (Finset.univ.filter fun t => pat₃ t = k).card =
          m₀ * (c3 k * ∑ w : cw2IntSupport k, a3 k 0 (w.1 0) * a3 k 1 (w.1 1) * a3 k 2 (w.1 2)) :=
        congrFun hpat₃_cnt k
      rw [hlvl2_cnt, hp3]
      match k with
      | 0 =>
        rw [hD3_0]; dsimp only [m₂, c3, L_in]
        simp only [Matrix.cons_val_zero]; ring
      | 1 =>
        rw [hD3_1]; dsimp only [m₂, c3, L_in]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      | 2 =>
        rw [hD3_2]; dsimp only [m₂, c3, L_in]
        simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have hN_cast : (N : ℝ) = (m₁ : ℝ) * (D4 : ℝ) := by dsimp only [N]; rw [Nat.cast_mul]
  have hm1_cast : (m₁ : ℝ) = (m₀ : ℝ) * (L_mid : ℝ) * (L_in : ℝ) := by
    dsimp only [m₁]; rw [Nat.cast_mul, Nat.cast_mul]
  have hm2_cast : (m₂ : ℝ) = (m₀ : ℝ) * (L_in : ℝ) := by dsimp only [m₂]; rw [Nat.cast_mul]
  have hLD_cast : ((L_mid * D4 : ℕ) : ℝ) = (L_mid : ℝ) * (D4 : ℝ) := Nat.cast_mul L_mid D4
  have hLin_cast : (L_in : ℝ) = (Din0 : ℝ) * (Din1 : ℝ) := by dsimp only [L_in]; rw [Nat.cast_mul]
  have hD4_ne : (D4 : ℝ) ≠ 0 := by exact_mod_cast hD4_pos.ne'
  have hLmid_ne : (L_mid : ℝ) ≠ 0 := by exact_mod_cast hLmid_pos.ne'
  have hBtot_ge2 : 2 ≤ BL_tot := by
    have hN_ge : Real.log 2 / lnB ≤ (N : ℝ) := by
      have hm0_ge : Real.log 2 / lnB ≤ (m₀ : ℝ) := by
        have h1 : Nat.ceil (Real.log 2 / lnB) + 1 ≤ m₀ := le_max_right _ _
        have h2 : Real.log 2 / lnB ≤ (Nat.ceil (Real.log 2 / lnB) : ℝ) := Nat.le_ceil _
        have h3 : (Nat.ceil (Real.log 2 / lnB) : ℝ) ≤ (m₀ : ℝ) :=
          Nat.cast_le.mpr (Nat.le_trans (Nat.le_succ _) h1)
        exact le_trans h2 h3
      have hm0_le_N : (m₀ : ℝ) ≤ (N : ℝ) := by
        have hmul : 1 ≤ L_mid * L_in * D4 := Nat.mul_pos (Nat.mul_pos hLmid_pos hLin_pos) hD4_pos
        exact_mod_cast show m₀ ≤ N by
          calc m₀ = m₀ * 1 := (mul_one m₀).symm
            _ ≤ m₀ * (L_mid * L_in * D4) := Nat.mul_le_mul_left m₀ hmul
            _ = N := by dsimp only [N, m₁]; ring
      exact le_trans hm0_ge hm0_le_N
    have hlog2_le : Real.log 2 ≤ Real.log (BL_tot : ℝ) := by
      rw [hlog_Btot]
      have := mul_le_mul_of_nonneg_right hN_ge hlnB_pos.le
      rwa [div_mul_cancel₀ _ hlnB_pos.ne'] at this
    exact_mod_cast (Real.log_le_log_iff (by norm_num) (Nat.cast_pos.mpr hBtot_pos)).mp hlog2_le
  have hBr_le_As : BL_tot ^ r ≤ A_tot ^ s := by
    have hlog_le : Real.log ((BL_tot ^ r : ℕ) : ℝ) ≤ Real.log ((A_tot ^ s : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, hlog_Btot, hlog_Atot]
      have h1 : (N : ℝ) * ((r : ℝ) * lnB) ≤ (N : ℝ) * ((s : ℝ) * lnA) :=
        mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg N)
      linarith only [h1]
    exact_mod_cast (Real.log_le_log_iff (Nat.cast_pos.mpr (pow_pos hBtot_pos r))
      (Nat.cast_pos.mpr (pow_pos hAtot_pos s))).mp hlog_le
  -- **Stage 4**: rectangular Schönhage asymptotic sum inequality!
  have hp_pos : 1 ≤ U₁.card * U₂.card * U₃.card :=
    Nat.mul_pos (Nat.mul_pos hU₁_pos hU₂_pos) hU₃_pos
  have hSch := asymp_sum_ineq_mmTensor hs hp_pos hBtot_ge2 hBr_le_As hbr_final
  have hlog_Sch : Real.log (U₁.card : ℝ) + Real.log (U₂.card : ℝ) + Real.log (U₃.card : ℝ) +
      (N : ℝ) * lnB * rectMatMulExp F ((r : ℝ) / (s : ℝ)) ≤
      (4 * N : ℝ) * Real.log (q + 2 : ℝ) := by
    have hU1_rpos : (0 : ℝ) < (U₁.card : ℝ) := Nat.cast_pos.mpr hU₁_pos
    have hU2_rpos : (0 : ℝ) < (U₂.card : ℝ) := Nat.cast_pos.mpr hU₂_pos
    have hU3_rpos : (0 : ℝ) < (U₃.card : ℝ) := Nat.cast_pos.mpr hU₃_pos
    have hp_rpos : (0 : ℝ) < ((U₁.card * U₂.card * U₃.card : ℕ) : ℝ) := Nat.cast_pos.mpr hp_pos
    have hB_rpos : (0 : ℝ) < (BL_tot : ℝ) := Nat.cast_pos.mpr hBtot_pos
    have hrpow_pos : (0 : ℝ) < (BL_tot : ℝ) ^ rectMatMulExp F ((r : ℝ) / (s : ℝ)) :=
      Real.rpow_pos_of_pos hB_rpos _
    have hlog := (Real.log_le_log_iff (mul_pos hp_rpos hrpow_pos)
      (Nat.cast_pos.mpr (pow_pos (Nat.add_pos_right q (by decide : 0 < 2)) _))).mpr hSch
    rw [Real.log_mul hp_rpos.ne' hrpow_pos.ne', Real.log_rpow hB_rpos, hlog_Btot, Nat.cast_pow,
      Real.log_pow, Nat.cast_mul (U₁.card * U₂.card) U₃.card, Nat.cast_mul U₁.card U₂.card,
      Nat.cast_mul 4 N, Nat.cast_add q 2, Nat.cast_ofNat, Nat.cast_ofNat,
      Real.log_mul (mul_pos hU1_rpos hU2_rpos).ne' hU3_rpos.ne',
      Real.log_mul hU1_rpos.ne' hU2_rpos.ne'] at hlog
    linarith only [hlog]
  have hU1_log : (N : ℝ) * (H1_min - ε) * Real.log 2 ≤ Real.log (U₁.card : ℝ) := by
    have h1 : (2 : ℝ) ^ ((N : ℝ) * (H1_min - ε)) ≤ (U₁.card : ℝ) := by
      have hmin : min (cw4H1 a4 0) (min (cw4H1 a4 1) (cw4H1 a4 2)) = H1_min := by
        rw [hH1_sym, ← min_assoc, min_self]
      have hcard : (2 : ℝ) ^
          ((N : ℝ) * (min (cw4H1 a4 0) (min (cw4H1 a4 1) (cw4H1 a4 2)) - ε)) ≤
          (U₁.card : ℝ) := hU₁_card
      rwa [hmin] at hcard
    have hlog :=
      (Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num) _)
        (Nat.cast_pos.mpr hU₁_pos)).mpr h1
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  have hU2_log : (N : ℝ) * (H2_min - ε) * Real.log 2 ≤ Real.log (U₂.card : ℝ) := by
    let S2 : Fin 3 → ℝ := fun j =>
      ∑ i : Fin L2, ((c2 i * cw4Weight2Tot amid (eInt i) : ℕ) : ℝ) / (D2_tot : ℝ) *
        shannonEntropy (cw4Marg2 amid (eInt i) j)
    have hD2_pos : 0 < D2_tot := by
      obtain ⟨v₀, hv₀⟩ := cw4IntSupport_nonempty
      let i₀ : Fin L2 := eInt.symm ⟨v₀, hv₀⟩
      exact lt_of_lt_of_le (Nat.mul_pos (hc2_pos i₀) (hDmid_pos (eInt i₀)))
        (Finset.single_le_sum (f := fun i : Fin L2 => c2 i * cw4Weight2Tot amid (eInt i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀))
    have hD2_ne : (D2_tot : ℝ) ≠ 0 := by exact_mod_cast hD2_pos.ne'
    have hH2_scale : ∀ j : Fin 3,
        ((m₂ * D2_tot : ℕ) : ℝ) * S2 j = (N : ℝ) * cw4H2 a4 amid j := fun j => by
      simp only [S2, cw4H2_eq, cw4Prob1_eq]
      rw [Finset.mul_sum (a := ((m₂ * D2_tot : ℕ) : ℝ)),
        Finset.mul_sum (a := (N : ℝ)),
        ← Equiv.sum_comp eInt (fun v : cw4IntSupport =>
          (N : ℝ) * ((cw4Weight1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ : ℝ) /
            (cw4Weight1Tot a4 : ℝ) * shannonEntropy (cw4Marg2 amid v j)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdiv : c2 i * cw4Weight2Tot amid (eInt i) =
          cw4Weight1 a4 ⟨(eInt i).1, (Finset.mem_filter.mp (eInt i).2).1⟩ * L_mid := by
        dsimp only [c2]; rw [mul_assoc, Nat.div_mul_cancel (hDmid_dvd (eInt i))]
      rw [hdiv, Nat.cast_mul m₂ D2_tot,
        Nat.cast_mul (cw4Weight1 a4 ⟨(eInt i).1, (Finset.mem_filter.mp (eInt i).2).1⟩) L_mid,
        hN_cast, hm1_cast, hm2_cast]
      exact mul_cancel_h2 hD2_ne hD4_ne
    have hcard2 : (2 : ℝ) ^ (((m₂ * D2_tot : ℕ) : ℝ) * (min (S2 0) (min (S2 1) (S2 2)) - ε)) ≤
        (U₂.card : ℝ) := hU₂_card
    have hle2 : ((m₂ * D2_tot : ℕ) : ℝ) ≤ 1 * (N : ℝ) := by
      rw [one_mul]; exact Nat.cast_le.mpr hD2_le
    simpa only [one_mul] using log_card_ge_of_scaled_entropy hU₂_pos hε.le hle2 S2
      (cw4H2 a4 amid) hH2_sym hH2_scale hcard2
  have hU3_log : (N : ℝ) * (H3_min - 2 * ε) * Real.log 2 ≤ Real.log (U₃.card : ℝ) := by
    let P3 : Fin 3 → Fin 3 → Fin 3 → ℝ := fun k j b =>
      ((∑ w : cw2IntSupport k with w.1 j = b,
          a3 k 0 (w.1 0) * a3 k 1 (w.1 1) * a3 k 2 (w.1 2) : ℕ) : ℝ) /
        ((∑ w : cw2IntSupport k, a3 k 0 (w.1 0) * a3 k 1 (w.1 1) * a3 k 2 (w.1 2) : ℕ) : ℝ)
    let S3 : Fin 3 → ℝ := fun j =>
      ∑ k : Fin 3, ((c3 k * (∑ w : cw2IntSupport k,
          a3 k 0 (w.1 0) * a3 k 1 (w.1 1) * a3 k 2 (w.1 2)) : ℕ) : ℝ) / (D3_tot : ℝ) *
        shannonEntropy (P3 k j)
    have hD3_pos : 0 < D3_tot := by
      rw [hD3_tot_eq]
      exact Nat.mul_pos hLin_pos (Nat.add_pos_left (Nat.add_pos_left (hcnt2_int_pos 0) _) _)
    have hD3_ne : (D3_tot : ℝ) ≠ 0 := by exact_mod_cast hD3_pos.ne'
    have hS3_unfold : ∀ j : Fin 3, S3 j =
        ((c3 0 * Din0 : ℕ) : ℝ) / (D3_tot : ℝ) * shannonEntropy (P3 0 j) +
        ((c3 1 * Din1 : ℕ) : ℝ) / (D3_tot : ℝ) * shannonEntropy (P3 1 j) +
        ((c3 2 * Din1 : ℕ) : ℝ) / (D3_tot : ℝ) * shannonEntropy (P3 2 j) := fun j => by
      dsimp only [S3]
      rw [Fin.sum_univ_three, hD3_0, hD3_1, hD3_2]
    have hP3_ent := stage3_entropy_eq pa pb ra rb hpa hpb hra hrb P3 fun k j b =>
      congrArg₂ (· / ·)
        (congrArg Nat.cast (Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ => rfl))
        rfl
    have hN_full : (N : ℝ) = (m₀ : ℝ) * (L_mid : ℝ) * ((Din0 : ℝ) * (Din1 : ℝ)) * (D4 : ℝ) := by
      rw [hN_cast, hm1_cast, hLin_cast]
    have hH3_scale : ∀ j : Fin 3,
        ((m₀ * D3_tot : ℕ) : ℝ) * S3 j = (N : ℝ) * cw4H3 a4 amid pa pb ra rb j :=
      cw4_H3_scale hD3_ne hLmid_ne hD4_ne hN_full
        (cnt2 ⟨cw2IntVec 0, cw2IntVec_mem 0⟩) (cnt2 ⟨cw2IntVec 1, cw2IntVec_mem 1⟩)
        (cnt2 ⟨cw2IntVec 2, cw2IntVec_mem 2⟩)
        (cw4Level2Weight a4 amid ⟨cw2IntVec 0, cw2IntVec_mem 0⟩)
        (cw4Level2Weight a4 amid ⟨cw2IntVec 1, cw2IntVec_mem 1⟩)
        (cw4Level2Weight a4 amid ⟨cw2IntVec 2, cw2IntVec_mem 2⟩)
        (shannonEntropy (cw4Stage3Dist pa pb)) (shannonEntropy (cw4Stage3Dist ra rb))
        (by rw [← hLD_cast]; exact hcnt2_ratio ⟨cw2IntVec 0, cw2IntVec_mem 0⟩)
        (by rw [← hLD_cast]; exact hcnt2_ratio ⟨cw2IntVec 1, cw2IntVec_mem 1⟩)
        (by rw [← hLD_cast]; exact hcnt2_ratio ⟨cw2IntVec 2, cw2IntVec_mem 2⟩)
        S3 (cw4H3 a4 amid pa pb ra rb)
        (by rw [hS3_unfold 0, hP3_ent.1, hP3_ent.2.2.2.1, hP3_ent.2.2.2.2.2.2.1]; rfl)
        (by rw [hS3_unfold 1, hP3_ent.2.1, hP3_ent.2.2.2.2.1, hP3_ent.2.2.2.2.2.2.2.1]; rfl)
        (by rw [hS3_unfold 2, hP3_ent.2.2.1, hP3_ent.2.2.2.2.2.1, hP3_ent.2.2.2.2.2.2.2.2]; rfl)
        rfl rfl rfl
    have hcard3 : (2 : ℝ) ^ (((m₀ * D3_tot : ℕ) : ℝ) * (min (S3 0) (min (S3 1) (S3 2)) - ε)) ≤
        (U₃.card : ℝ) := hU₃_card
    have hle3 : ((m₀ * D3_tot : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr hD3_le
      rwa [Nat.cast_mul 2 N, Nat.cast_ofNat] at h
    exact log_card_ge_of_scaled_entropy hU₃_pos hε.le hle3 S3
      (cw4H3 a4 amid pa pb ra rb) hH3_sym hH3_scale hcard3
  have hcomb : (N : ℝ) * ((H1_min + H2_min + H3_min - 4 * ε) * Real.log 2) +
      (N : ℝ) * lnB * rectMatMulExp F ((r : ℝ) / (s : ℝ)) ≤
      (N : ℝ) * (4 * Real.log (q + 2 : ℝ)) := by
    linarith only [hU1_log, hU2_log, hU3_log, hlog_Sch]
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hdivN : (H1_min + H2_min + H3_min - 4 * ε) * Real.log 2 +
      lnB * rectMatMulExp F ((r : ℝ) / (s : ℝ)) ≤ 4 * Real.log (q + 2 : ℝ) :=
    le_of_mul_le_mul_left (by linarith only [hcomb]) hN_rpos
  have hε_eq : 4 * ε * Real.log 2 = δ * lnB := by
    dsimp only [ε]; field_simp [hlog2_pos.ne']
  have h1 : (rectMatMulExp F ((r : ℝ) / (s : ℝ)) - δ) * lnB ≤
      4 * Real.log (q + 2 : ℝ) - (H1_min + H2_min + H3_min) * Real.log 2 := by
    linarith only [hdivN, hε_eq]
  have h2 : rectMatMulExp F ((r : ℝ) / (s : ℝ)) - δ ≤
      (4 * Real.log (q + 2 : ℝ) - (H1_min + H2_min + H3_min) * Real.log 2) / lnB :=
    (le_div_iff₀ hlnB_pos).mpr h1
  linarith only [h2]

end

end Papers.arxiv_2602_11975
