module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.BoundedArithmeticStrict
import Mathlib.Tactic.FinCases

/-!
# Equivalences Between Bounded Arithmetic Axiom Schemes

This module proves the induction, minimization, and maximization scheme equivalences from
Section 1 (`preliminaries.tex:60-93`):

* `prop_lind` (`preliminaries.tex:89-93`): over `TPV 0` (hence `S^1_2`), for `i ≥ 1` and any
  valid bound `b`, `LIND(Σ^b_i, b) ↔ LMIN(Σ^b_i, b) ↔ LMAX(Σ^b_i, b)`.
* `lind_strict_proves_lmaxB`: over `TPV 0`, `LIND(sΣ^b_{i+1}, b) ⊢ LMAX(sΣ^b_{i+1}, b)`.
* `prop_axioms_a` and `prop_axioms_b` (`preliminaries.tex:60-66`): over `TPV 0` (hence `S^1_2`),
  for `i ≥ 1`, `IND ↔ MIN ↔ MAX` and `LIND ↔ PIND ↔ LMIN ↔ LMAX` on `Σ^b_i`.
-/

public section

namespace Papers.arxiv_2602_19934

open FirstOrder FirstOrder.Language

/-! ### Additional `TPV 0` arithmetic helpers -/

section Helpers

variable {M : Type*} [(PVLang 0).Structure M] [M ⊨ TPV 0]

private theorem pv0_nat_rel' (a b : ℕ) :
    @Structure.RelMap (PVLang 0) ℕ (pvNatStructure 0) 2 (pvId.onRelation PVRel.le) ![a, b] ↔
      a ≤ b :=
  pvNatStructure_relMap_le (i := 0) ![a, b]

private theorem pv0_nat_fun' {k : ℕ} (f : PVFunc 0 k) (v : Fin k → ℕ) :
    @Structure.funMap (PVLang 0) ℕ (pvNatStructure 0) k (pvId.onFunction f) v = f.fn v :=
  pvNatStructure_funMap f v

private abbrev fv {m : ℕ} (r : Fin m) : (PVLang 0).Term (Fin m ⊕ Fin 0) := Term.var (Sum.inl r)

private theorem isQF_rel' {m : ℕ} (t₁ t₂ : (PVLang 0).Term (Fin m ⊕ Fin 0)) :
    (pvLe pvId t₁ t₂).IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF

private theorem isQF_lt' {m : ℕ} (t₁ t₂ : (PVLang 0).Term (Fin m ⊕ Fin 0)) :
    (pvLt pvId t₁ t₂).IsQF :=
  (isQF_rel' _ _).inf (BoundedFormula.IsAtomic.equal _ _).isQF.not

private theorem isQF_eq' {m : ℕ} (t₁ t₂ : (PVLang 0).Term (Fin m ⊕ Fin 0)) :
    (t₁ =' t₂ : (PVLang 0).Formula (Fin m)).IsQF := (BoundedFormula.IsAtomic.equal _ _).isQF

/-- In `TPV 0`, if `t ≠ 0` then `t ∸ 1 < t`. -/
theorem pv0_pred_lt {t : M}
    (ht : t ≠ Structure.funMap (pvId.onFunction (pvZero 0)) ![]) :
    Structure.RelMap (pvId.onRelation PVRel.le)
        ![Structure.funMap (pvId.onFunction (pvSub 0))
            ![t, Structure.funMap (pvId.onFunction (pvOne 0)) ![] ], t] ∧
      Structure.funMap (pvId.onFunction (pvSub 0))
        ![t, Structure.funMap (pvId.onFunction (pvOne 0)) ![] ] ≠ t := by
  have h := pv0_fact (M := M)
    ((∼(fv 0 =' pvZeroT pvId)) ⟹ pvLt pvId (pvFuncT pvId (pvSub 0) ![fv 0, pvOneT pvId]) (fv 0))
    ((isQF_eq' _ _).not.imp (isQF_lt' _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual, realize_pvLt, realize_pvZeroT, realize_pvOneT,
        realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, pv0_nat_rel', pv0_nat_fun', pvZero_fn,
        pvOne_fn, pvSub_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      omega) ![t]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, realize_pvLt, realize_pvZeroT, realize_pvOneT,
    realize_pvFuncT2, fv, Term.realize, Sum.elim_inl, Matrix.cons_val_fin_one] at h
  exact h ht

/-- In `TPV 0`, if `0 < t ≤ b`, then `b ∸ t < b` and `(b ∸ t) + 1 = b ∸ (t ∸ 1)`. -/
theorem pv0_sub_pred_succ {b t : M}
    (hle : Structure.RelMap (pvId.onRelation PVRel.le) ![t, b])
    (hne : t ≠ Structure.funMap (pvId.onFunction (pvZero 0)) ![]) :
    (Structure.RelMap (pvId.onRelation PVRel.le)
        ![Structure.funMap (pvId.onFunction (pvSub 0)) ![b, t], b] ∧
      Structure.funMap (pvId.onFunction (pvSub 0)) ![b, t] ≠ b) ∧
    Structure.funMap (pvId.onFunction (pvSucc 0))
        ![Structure.funMap (pvId.onFunction (pvSub 0)) ![b, t] ] =
      Structure.funMap (pvId.onFunction (pvSub 0))
        ![b, Structure.funMap (pvId.onFunction (pvSub 0))
          ![t, Structure.funMap (pvId.onFunction (pvOne 0)) ![] ] ] := by
  have h := pv0_fact (M := M)
    ((pvLe pvId (fv 1) (fv 0) ⊓ ∼(fv 1 =' pvZeroT pvId)) ⟹
      (pvLt pvId (pvFuncT pvId (pvSub 0) ![fv 0, fv 1]) (fv 0) ⊓
        (pvSuccT pvId (pvFuncT pvId (pvSub 0) ![fv 0, fv 1]) ='
          pvFuncT pvId (pvSub 0) ![fv 0, pvFuncT pvId (pvSub 0) ![fv 1, pvOneT pvId] ])))
    (((isQF_rel' _ _).inf (isQF_eq' _ _).not).imp ((isQF_lt' _ _).inf (isQF_eq' _ _)))
    (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvLt,
        realize_pvZeroT, realize_pvOneT, realize_pvSuccT, realize_pvFuncT2, fv,
        Term.realize, Sum.elim_inl, pv0_nat_rel', pv0_nat_fun', pvZero_fn, pvOne_fn, pvSub_fn,
        pvSucc_fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      omega) ![b, t]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvLt,
    realize_pvZeroT, realize_pvOneT, realize_pvSuccT, realize_pvFuncT2, fv,
      Term.realize,
    Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  exact h ⟨hle, hne⟩

private theorem pv0_eq_zero_of_len_zero {n : M}
    (h0 : Structure.funMap (pvId.onFunction (pvBitLen 0)) ![n] =
      Structure.funMap (pvId.onFunction (pvZero 0)) ![]) :
    n = Structure.funMap (pvId.onFunction (pvZero 0)) ![] := by
  have h := pv0_fact (M := M) ((pvBitLenT pvId (fv 0) =' pvZeroT pvId) ⟹ (fv 0 =' pvZeroT pvId))
    ((isQF_eq' _ _).imp (isQF_eq' _ _)) (fun v => by
      let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
        realize_pvBitLenT, realize_pvZeroT, fv, Term.realize, Sum.elim_inl,
          pv0_nat_fun',
        pvBitLen_fn, pvZero_fn, Matrix.cons_val_fin_one]
      exact Nat.size_eq_zero.mp) ![n]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
    realize_pvBitLenT, realize_pvZeroT, fv, Term.realize, Sum.elim_inl,
    Matrix.cons_val_fin_one] at h
  exact h h0

private theorem pv0_half_le (n : M) :
    Structure.RelMap (pvId.onRelation PVRel.le)
      ![Structure.funMap (pvId.onFunction (pvHalf 0)) ![n], n] := by
  have h := pv0_fact (M := M) (pvLe pvId (pvHalfT pvId (fv 0)) (fv 0)) (isQF_rel' _ _) (fun v => by
    let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
    simp only [Formula.Realize, realize_pvLe, realize_pvHalfT, fv, Term.realize,
      Sum.elim_inl, pv0_nat_rel', pv0_nat_fun', pvHalf_fn, Matrix.cons_val_fin_one]
    exact Nat.div_le_self _ _) ![n]
  simpa only [Formula.Realize, realize_pvLe, realize_pvHalfT, realize_pvFuncT1, fv, Term.realize,
    Sum.elim_inl, Matrix.cons_val_fin_one] using h

end Helpers

/-! ### `prop_lind` (`preliminaries.tex:89-93`) and strict `LMAX` (`separations.tex:28`) -/

/-- Buss reversal: over `TPV 0`, `LIND(Σ^b_{i+1}, b)` is equivalent to `LIND(Π^b_{i+1}, b)` for
every `i : ℕ` and every `IsValidBound b`. -/
theorem lindB_sigma_iff_pi {b : PVFunc 0 1} {i : ℕ} {M : Type*} [(PVLang 0).Structure M]
    [M ⊨ TPV 0] :
    (M ⊨ lindBScheme pvId b (fun {_} φ => IsSigmaB (i + 1) φ)) ↔
      (M ⊨ lindBScheme pvId b (fun {_} φ => IsPiB (i + 1) φ)) := by
  have hdir : ∀ (pol : Bool),
      M ⊨ lindBScheme pvId b (fun {_} φ => IsBArith pol (i + 1) φ) →
      M ⊨ lindBScheme pvId b (fun {_} φ => IsBArith (!pol) (i + 1) φ) := by
    intro pol hM
    refine ⟨fun σ hσ => ?_⟩
    rcases hσ with ⟨m, φ, hφ, rfl⟩
    rw [realize_lindBAxiom]
    intro p x
    dsimp only
    intro ⟨h0, hstep⟩
    by_contra hnb
    -- Apply `LIND` to `ψ(p, x, k) := ∼φ(p, b(|x|) ∸ k)` of polarity `pol`.
    let bxT : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) :=
      pvFuncT pvId b ![pvBitLenT pvId (Term.var (Sum.inl (Fin.last m)))]
    let subT : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) :=
      pvFuncT pvId (pvSub 0) ![bxT, Term.var (Sum.inr 0)]
    let fSub : Fin m ⊕ Fin 1 → (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) :=
      Sum.elim (fun r => Term.var (Sum.inl r.castSucc)) (fun _ => subT)
    let ψ : (PVLang 0).BoundedFormula (Fin (m + 1)) 1 := ∼(substVar fSub φ)
    have hψ : IsBArith pol (i + 1) ψ := IsBArith.not (isBArith_substVar hφ fSub)
    have hlind := (realize_lindBAxiom pvId b ψ).mp
      (hM.realize_of_mem _ ⟨m + 1, ψ, hψ, rfl⟩) (Fin.snoc p x) x
    dsimp only at hlind
    have hψ_real : ∀ k : M, ψ.Realize (Fin.snoc p x) ![k] ↔
        ¬φ.Realize p ![Structure.funMap (pvId.onFunction (pvSub 0))
          ![Structure.funMap (pvId.onFunction b)
              ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ], k] ] := fun k => by
      simp only [ψ, BoundedFormula.realize_not, realize_substVar]
      refine not_congr (iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) ?_ ?_))
      · ext r; simp [fSub]
      · ext r; fin_cases r
        simp [fSub, subT, bxT, realize_pvBitLenT, realize_pvFuncT2, realize_pvFuncT1, Term.realize]
    have hfin := hlind ⟨(hψ_real _).mpr (by rw [pv0_sub_zero]; exact hnb), fun k hk hψk => by
      rw [hψ_real] at hψk ⊢
      intro hφk1
      have hlt_sub : Structure.RelMap (pvId.onRelation PVRel.le)
            ![Structure.funMap (pvId.onFunction (pvSub 0))
                ![Structure.funMap (pvId.onFunction b)
                    ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ],
                  Structure.funMap (pvId.onFunction (pvSucc 0)) ![k] ],
              Structure.funMap (pvId.onFunction b)
                ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] ] ∧
          Structure.funMap (pvId.onFunction (pvSub 0))
              ![Structure.funMap (pvId.onFunction b)
                  ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ],
                Structure.funMap (pvId.onFunction (pvSucc 0)) ![k] ] ≠
            Structure.funMap (pvId.onFunction b)
              ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] := by
        have h1 := pv0_sub_lt_of_lt (pv0_zero_le _) (pv0_succ_le_of_lt hk)
          ⟨pv0_zero_le _, fun h => (pv0_lt_succ_self k).2 (pv0_le_antisymm
            (pv0_lt_succ_self k).1 (by rw [← h]; exact pv0_zero_le k))⟩
        rwa [pv0_sub_zero] at h1
      have hnext := hstep _ hlt_sub hφk1
      rw [pv0_succ_sub_succ hk] at hnext
      exact hψk hnext⟩
    rw [hψ_real, pv0_sub_self] at hfin
    exact hfin h0
  exact ⟨hdir true, hdir false⟩

private theorem realize_fSub_snoc {M : Type*} [(PVLang 0).Structure M] {m : ℕ}
    (φ : (PVLang 0).BoundedFormula (Fin m) 1) (p : Fin m → M) (x k u : M) :
    let uVar : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) := Term.var (Sum.inr 1)
    let fSub : Fin m ⊕ Fin 1 → (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) :=
      Sum.elim (fun r => Term.var (Sum.inl r.castSucc)) (fun _ => uVar)
    φ.Realize (fun a => (fSub (Sum.inl a)).realize (Sum.elim (Fin.snoc p x) ![k, u]))
      (fun j => (fSub (Sum.inr j)).realize (Sum.elim (Fin.snoc p x) ![k, u])) ↔
      φ.Realize p ![u] :=
  iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext r; simp)
    (by ext r; fin_cases r; simp))

/-- **Proposition (`prop:lind`, `preliminaries.tex:89-93`)**: Over `TPV 0` (hence `S^1_2`), for
every `i ≥ 1` (`Σ^b_{i+1}`) and every valid bound `b`,
`LIND(Σ^b_{i+1}, b) ↔ LMIN(Σ^b_{i+1}, b) ↔ LMAX(Σ^b_{i+1}, b)`. -/
theorem prop_lind {b : PVFunc 0 1} (hb : IsValidBound b) {i : ℕ} {M : Type*}
    [(PVLang 0).Structure M] [M ⊨ TPV 0] :
    (M ⊨ lindBScheme pvId b (fun {_} φ => IsSigmaB (i + 1) φ) ↔
      M ⊨ lminBScheme pvId b (fun {_} φ => IsSigmaB (i + 1) φ)) ∧
    (M ⊨ lindBScheme pvId b (fun {_} φ => IsSigmaB (i + 1) φ) ↔
      M ⊨ lmaxBScheme pvId b (fun {_} φ => IsSigmaB (i + 1) φ)) := by
  constructor
  · constructor
    · intro hM
      have hPi := lindB_sigma_iff_pi.mp hM
      refine ⟨fun σ hσ => ?_⟩
      rcases hσ with ⟨m, φ, hφ, rfl⟩
      rw [realize_lminBAxiom]
      intro p x
      dsimp only
      intro hbx
      by_contra hno
      push Not at hno
      let xT : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) := Term.var (Sum.inl (Fin.last m))
      let uVar : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) := Term.var (Sum.inr 1)
      let kVar : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) := Term.var (Sum.inr 0)
      let fSub : Fin m ⊕ Fin 1 → (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) :=
        Sum.elim (fun r => Term.var (Sum.inl r.castSucc)) (fun _ => uVar)
      let θ : (PVLang 0).BoundedFormula (Fin (m + 1)) 1 :=
        sbdAll pvId xT (∼(pvLt pvId uVar kVar) ⊔ ∼(substVar fSub φ))
      have hθ : IsPiB (i + 1) θ :=
        IsBArith.sbdAll xT (IsBArith.sup
          (IsBArith.of_isSharpBounded (IsSharpBounded.of_isQF
            ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
              (BoundedFormula.IsAtomic.equal _ _).isQF.not).not))
          (IsBArith.not (isBArith_substVar hφ fSub)))
      have hlind := (realize_lindBAxiom pvId b θ).mp
        (hPi.realize_of_mem _ ⟨m + 1, θ, hθ, rfl⟩) (Fin.snoc p x) x
      dsimp only at hlind
      have hθ_real : ∀ k : M, θ.Realize (Fin.snoc p x) ![k] ↔
          ∀ u : M, Structure.RelMap (pvId.onRelation PVRel.le)
              ![u, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] →
            (Structure.RelMap (pvId.onRelation PVRel.le) ![u, k] ∧ u ≠ k) →
            ¬φ.Realize p ![u] := fun k => by
        dsimp only [θ]
        rw [realize_sbdAll]
        have hxT : (pvBitLenT pvId xT).realize (Sum.elim (Fin.snoc p x) ![k]) =
            Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] := by
          simp [realize_pvBitLenT, xT]
        rw [hxT]
        refine forall_congr' fun u => imp_congr_right fun _ => ?_
        rw [BoundedFormula.realize_sup, BoundedFormula.realize_not, BoundedFormula.realize_not,
          realize_pvLt, realize_substVar]
        have hφu : φ.Realize (fun a => (fSub (Sum.inl a)).realize (Sum.elim (Fin.snoc p x) ![k, u]))
            (fun j => (fSub (Sum.inr j)).realize (Sum.elim (Fin.snoc p x) ![k, u])) ↔
            φ.Realize p ![u] :=
          realize_fSub_snoc φ p x k u
        have hku : (uVar.realize (Sum.elim (Fin.snoc p x) (Fin.snoc ![k] u)) = u) ∧
            (kVar.realize (Sum.elim (Fin.snoc p x) (Fin.snoc ![k] u)) = k) := by
          simp [uVar, kVar]
        have hsnoc : Fin.snoc ![k] u = ![k, u] := by
          ext j; fin_cases j <;> rfl
        rw [hsnoc, hφu]
        simp only [uVar, kVar, Term.realize, Sum.elim_inr, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        tauto
      have hfin := hlind ⟨(hθ_real _).mpr (fun u _ hu => (pv0_not_lt_zero u hu).elim),
        fun k hk hθk => (hθ_real _).mpr (fun u _ huk hφu => by
          have huk' := pv0_le_of_lt_succ huk
          by_cases heq : u = k
          · subst heq
            obtain ⟨w, hwu, hφw⟩ := hno u hk.1 hφu
            have hwlen : Structure.RelMap (pvId.onRelation PVRel.le)
                ![w, Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] :=
              pv0_le_trans hwu.1 (pv0_le_trans hk.1 (pv0_b_le_id hb _))
            exact (hθ_real u).mp hθk w hwlen hwu hφw
          · exact (hθ_real k).mp hθk u (pv0_le_trans huk' (pv0_le_trans hk.1 (pv0_b_le_id hb _)))
              ⟨huk', heq⟩ hφu)⟩
      obtain ⟨w, hwb, hφw⟩ := hno _ (pv0_le_refl _) hbx
      exact (hθ_real _).mp hfin w (pv0_le_trans hwb.1 (pv0_b_le_id hb _)) hwb hφw
    · intro hM
      refine ⟨fun σ hσ => ?_⟩
      rcases hσ with ⟨m, φ, hφ, rfl⟩
      rw [realize_lindBAxiom]
      intro p x
      dsimp only
      intro ⟨h0, hstep⟩
      let bxT : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) :=
        pvFuncT pvId b ![pvBitLenT pvId (Term.var (Sum.inl (Fin.last m)))]
      let subT : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) :=
        pvFuncT pvId (pvSub 0) ![bxT, Term.var (Sum.inr 0)]
      let fSub : Fin m ⊕ Fin 1 → (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) :=
        Sum.elim (fun r => Term.var (Sum.inl r.castSucc)) (fun _ => subT)
      let ψ : (PVLang 0).BoundedFormula (Fin (m + 1)) 1 := substVar fSub φ
      have hψ : IsSigmaB (i + 1) ψ := isBArith_substVar hφ fSub
      have hmin := (realize_lminBAxiom pvId b ψ).mp
        (hM.realize_of_mem _ ⟨m + 1, ψ, hψ, rfl⟩) (Fin.snoc p x) x
      dsimp only at hmin
      have hψ_real : ∀ k : M, ψ.Realize (Fin.snoc p x) ![k] ↔
          φ.Realize p ![Structure.funMap (pvId.onFunction (pvSub 0))
            ![Structure.funMap (pvId.onFunction b)
                ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ], k] ] := fun k => by
        rw [realize_substVar]
        refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext r; simp [fSub]) ?_)
        ext r; fin_cases r
        simp [fSub, subT, bxT, realize_pvBitLenT, realize_pvFuncT2, realize_pvFuncT1, Term.realize]
      obtain ⟨t, htb, hψt, hmin_t⟩ := hmin ((hψ_real _).mpr (by rw [pv0_sub_self]; exact h0))
      rw [hψ_real] at hψt
      by_cases ht0 : t = Structure.funMap (pvId.onFunction (pvZero 0)) ![]
      · rwa [ht0, pv0_sub_zero] at hψt
      · obtain ⟨hlt_sub, hsucc_eq⟩ := pv0_sub_pred_succ htb ht0
        have hnext := hstep _ hlt_sub hψt
        rw [hsucc_eq] at hnext
        exact (hmin_t _ (pv0_pred_lt ht0) ((hψ_real _).mpr hnext)).elim
  · constructor
    · intro hM
      refine ⟨fun σ hσ => ?_⟩
      rcases hσ with ⟨m, φ, hφ, rfl⟩
      rw [realize_lmaxBAxiom]
      intro p x
      dsimp only
      intro h0
      let xT : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) := Term.var (Sum.inl (Fin.last m))
      let bxT : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) :=
        pvFuncT pvId b ![pvBitLenT pvId (Term.var (Sum.inl (Fin.last m)))]
      let uVar : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) := Term.var (Sum.inr 1)
      let kVar : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) := Term.var (Sum.inr 0)
      let fSub : Fin m ⊕ Fin 1 → (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) :=
        Sum.elim (fun r => Term.var (Sum.inl r.castSucc)) (fun _ => uVar)
      let θ : (PVLang 0).BoundedFormula (Fin (m + 1)) 1 :=
        sbdEx pvId xT ((pvLe pvId uVar bxT ⊓ pvLe pvId kVar uVar) ⊓ substVar fSub φ)
      have hθ : IsSigmaB (i + 1) θ :=
        IsBArith.sbdEx xT (IsBArith.inf
          (IsBArith.of_isSharpBounded (IsSharpBounded.of_isQF
            ((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF)))
          (isBArith_substVar hφ fSub))
      have hlind := (realize_lindBAxiom pvId b θ).mp
        (hM.realize_of_mem _ ⟨m + 1, θ, hθ, rfl⟩) (Fin.snoc p x) x
      dsimp only at hlind
      have hθ_real : ∀ k : M, θ.Realize (Fin.snoc p x) ![k] ↔
          ∃ u : M, Structure.RelMap (pvId.onRelation PVRel.le)
              ![u, Structure.funMap (pvId.onFunction b)
                ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] ] ∧
            Structure.RelMap (pvId.onRelation PVRel.le) ![k, u] ∧ φ.Realize p ![u] := fun k => by
        dsimp only [θ]
        rw [realize_sbdEx]
        refine exists_congr fun u => ?_
        have hsnoc : Fin.snoc ![k] u = ![k, u] := by ext j; fin_cases j <;> rfl
        rw [hsnoc, BoundedFormula.realize_inf, BoundedFormula.realize_inf, realize_pvLe,
          realize_pvLe, realize_substVar]
        have hφu : φ.Realize (fun a => (fSub (Sum.inl a)).realize (Sum.elim (Fin.snoc p x) ![k, u]))
            (fun j => (fSub (Sum.inr j)).realize (Sum.elim (Fin.snoc p x) ![k, u])) ↔
            φ.Realize p ![u] :=
          realize_fSub_snoc φ p x k u
        rw [hφu]
        simp only [uVar, kVar, bxT, xT, realize_pvBitLenT, realize_pvFuncT1, Term.realize,
          Sum.elim_inl,
          Sum.elim_inr, Fin.snoc_last, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        exact ⟨fun ⟨_, ⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩,
          fun ⟨h1, h2, h3⟩ => ⟨pv0_le_trans h1 (pv0_b_le_id hb _), ⟨h1, h2⟩, h3⟩⟩
      by_cases htop : θ.Realize (Fin.snoc p x)
          ![Structure.funMap (pvId.onFunction b)
            ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] ]
      · obtain ⟨u, hub, hbu, hφu⟩ := (hθ_real _).mp htop
        have hu_eq : u = Structure.funMap (pvId.onFunction b)
            ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] := pv0_le_antisymm hub hbu
        refine ⟨u, hub, hφu, fun v hvb hlt _ => ?_⟩
        rw [hu_eq] at hlt
        exact hlt.2 (pv0_le_antisymm hlt.1 hvb)
      · have hnot_step : ¬(∀ k : M,
            (Structure.RelMap (pvId.onRelation PVRel.le)
                ![k, Structure.funMap (pvId.onFunction b)
                  ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] ] ∧
              k ≠ Structure.funMap (pvId.onFunction b)
                ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ]) →
            θ.Realize (Fin.snoc p x) ![k] →
            θ.Realize (Fin.snoc p x) ![Structure.funMap (pvId.onFunction (pvSucc 0)) ![k] ]) :=
          fun hst => htop (hlind ⟨(hθ_real _).mpr ⟨_, pv0_zero_le _, pv0_le_refl _, h0⟩, hst⟩)
        push Not at hnot_step
        obtain ⟨t, htlt, hθt, hnθt1⟩ := hnot_step
        obtain ⟨u, hub, htu, hφu⟩ := (hθ_real t).mp hθt
        have hut : u = t := by
          by_contra hne
          have hst : Structure.RelMap (pvId.onRelation PVRel.le)
              ![Structure.funMap (pvId.onFunction (pvSucc 0)) ![t], u] :=
            pv0_succ_le_of_lt ⟨htu, fun h => hne h.symm⟩
          exact hnθt1 ((hθ_real _).mpr ⟨u, hub, hst, hφu⟩)
        subst hut
        refine ⟨u, htlt.1, hφu, fun v hvb huv hφv => ?_⟩
        exact hnθt1 ((hθ_real _).mpr ⟨v, hvb, pv0_succ_le_of_lt huv, hφv⟩)
    · intro hM
      refine ⟨fun σ hσ => ?_⟩
      rcases hσ with ⟨m, φ, hφ, rfl⟩
      rw [realize_lindBAxiom]
      intro p x
      dsimp only
      intro ⟨h0, hstep⟩
      have hmax := (realize_lmaxBAxiom pvId b φ).mp
        (hM.realize_of_mem _ ⟨m, φ, hφ, rfl⟩) p x h0
      obtain ⟨t, htb, hφt, hno⟩ := hmax
      by_cases heq : t = Structure.funMap (pvId.onFunction b)
          ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ]
      · rwa [← heq]
      · exact absurd (hstep t ⟨htb, heq⟩ hφt)
          (hno _ (pv0_succ_le_of_lt ⟨htb, heq⟩) (pv0_lt_succ_self t))

/-- Over `TPV 0`, `LIND(sΣ^b_{i+1}, b)` proves `LMAX(sΣ^b_{i+1}, b)` for every `i : ℕ` and every
unary `PV_1` bound symbol `b` (used directly in `prop_phi`, `separations.tex:28`). -/
theorem lind_strict_proves_lmaxB {b : PVFunc 0 1} {i : ℕ}
    {M : Type} [(PVLang 0).Structure M]
    [hM : M ⊨ (TPV 0 ∪ lindBScheme pvId b (fun {_} φ => IsStrictSigmaB (i + 1) φ))] :
    M ⊨ lmaxBScheme pvId b (fun {_} φ => IsStrictSigmaB (i + 1) φ) := by
  have hM0 : M ⊨ TPV 0 := Theory.Model.mono hM Set.subset_union_left
  refine ⟨fun σ hσ => ?_⟩
  rcases hσ with ⟨m, φ, hφ, rfl⟩
  rw [realize_lmaxBAxiom]
  intro p x
  dsimp only
  intro h0
  let bxT : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) :=
    pvFuncT pvId b ![pvBitLenT pvId (Term.var (Sum.inl (Fin.last m)))]
  let uVar : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) := Term.var (Sum.inr 1)
  let kVar : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) := Term.var (Sum.inr 0)
  let fSub : Fin m ⊕ Fin 1 → (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) :=
    Sum.elim (fun r => Term.var (Sum.inl r.castSucc)) (fun _ => uVar)
  obtain ⟨gBody, hgBody, hgEq⟩ := strict_guard_and (pvLe pvId kVar uVar)
    (BoundedFormula.IsAtomic.rel _ _).isQF (substVar fSub φ) (isStrictBArith_substVar hφ fSub)
  obtain ⟨θ, hθ, hθEq⟩ := strict_merge_bdEx bxT gBody hgBody
  have hlind := (realize_lindBAxiom pvId b θ).mp
    (hM.realize_of_mem _ (Or.inr ⟨m + 1, θ, hθ, rfl⟩)) (Fin.snoc p x) x
  dsimp only at hlind
  have hθ_real : ∀ k : M, θ.Realize (Fin.snoc p x) ![k] ↔
      ∃ u : M, Structure.RelMap (pvId.onRelation PVRel.le)
          ![u, Structure.funMap (pvId.onFunction b)
            ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] ] ∧
        Structure.RelMap (pvId.onRelation PVRel.le) ![k, u] ∧ φ.Realize p ![u] := fun k => by
    rw [← hθEq M (Fin.snoc p x) ![k], realize_bdEx]
    refine exists_congr fun u => ?_
    have hsnoc : Fin.snoc ![k] u = ![k, u] := by ext j; fin_cases j <;> rfl
    rw [hsnoc, ← hgEq M (Fin.snoc p x) ![k, u], BoundedFormula.realize_inf, realize_pvLe,
      realize_substVar]
    have hφu : φ.Realize (fun a => (fSub (Sum.inl a)).realize (Sum.elim (Fin.snoc p x) ![k, u]))
        (fun j => (fSub (Sum.inr j)).realize (Sum.elim (Fin.snoc p x) ![k, u])) ↔
        φ.Realize p ![u] :=
      realize_fSub_snoc φ p x k u
    rw [hφu]
    simp only [uVar, kVar, bxT, realize_pvBitLenT, realize_pvFuncT1, Term.realize, Sum.elim_inl,
      Sum.elim_inr, Fin.snoc_last, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  by_cases htop : θ.Realize (Fin.snoc p x)
      ![Structure.funMap (pvId.onFunction b)
        ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] ]
  · obtain ⟨u, hub, hbu, hφu⟩ := (hθ_real _).mp htop
    have hu_eq : u = Structure.funMap (pvId.onFunction b)
        ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] := pv0_le_antisymm hub hbu
    refine ⟨u, hub, hφu, fun v hvb hlt _ => ?_⟩
    rw [hu_eq] at hlt
    exact hlt.2 (pv0_le_antisymm hlt.1 hvb)
  · have hnot_step : ¬(∀ k : M,
        (Structure.RelMap (pvId.onRelation PVRel.le)
            ![k, Structure.funMap (pvId.onFunction b)
              ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] ] ∧
          k ≠ Structure.funMap (pvId.onFunction b)
            ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ]) →
        θ.Realize (Fin.snoc p x) ![k] →
        θ.Realize (Fin.snoc p x) ![Structure.funMap (pvId.onFunction (pvSucc 0)) ![k] ]) :=
      fun hst => htop (hlind ⟨(hθ_real _).mpr ⟨_, pv0_zero_le _, pv0_le_refl _, h0⟩, hst⟩)
    push Not at hnot_step
    obtain ⟨t, htlt, hθt, hnθt1⟩ := hnot_step
    obtain ⟨u, hub, htu, hφu⟩ := (hθ_real t).mp hθt
    have hut : u = t := by
      by_contra hne
      exact hnθt1 ((hθ_real _).mpr ⟨u, hub, pv0_succ_le_of_lt ⟨htu, fun h => hne h.symm⟩, hφu⟩)
    subst hut
    refine ⟨u, htlt.1, hφu, fun v hvb huv hφv => ?_⟩
    exact hnθt1 ((hθ_real _).mpr ⟨v, hvb, pv0_succ_le_of_lt huv, hφv⟩)

/-! ### `prop_axioms` (`preliminaries.tex:60-66`) and sharp-domain witness for `i = 0` -/

/-- Buss reversal for `IND`: over `TPV 0`, `IND(Σ^b_{i+1}) ↔ IND(Π^b_{i+1})`. -/
theorem ind_sigma_iff_pi {i : ℕ} {M : Type*} [(PVLang 0).Structure M] [M ⊨ TPV 0] :
    (M ⊨ indScheme pvId (fun {_} φ => IsSigmaB (i + 1) φ)) ↔
      (M ⊨ indScheme pvId (fun {_} φ => IsPiB (i + 1) φ)) := by
  have hdir : ∀ (pol : Bool),
      M ⊨ indScheme pvId (fun {_} φ => IsBArith pol (i + 1) φ) →
      M ⊨ indScheme pvId (fun {_} φ => IsBArith (!pol) (i + 1) φ) := by
    intro pol hM
    refine ⟨fun σ hσ => ?_⟩
    rcases hσ with ⟨m, φ, hφ, rfl⟩
    rw [realize_indAxiom]
    intro p x ⟨h0, hstep⟩
    by_contra hnx
    let xT : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) := Term.var (Sum.inl (Fin.last m))
    let subT : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) :=
      pvFuncT pvId (pvSub 0) ![xT, Term.var (Sum.inr 0)]
    let fSub : Fin m ⊕ Fin 1 → (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) :=
      Sum.elim (fun r => Term.var (Sum.inl r.castSucc)) (fun _ => subT)
    let ψ : (PVLang 0).BoundedFormula (Fin (m + 1)) 1 := ∼(substVar fSub φ)
    have hψ : IsBArith pol (i + 1) ψ := IsBArith.not (isBArith_substVar hφ fSub)
    have hind := (realize_indAxiom pvId ψ).mp
      (hM.realize_of_mem _ ⟨m + 1, ψ, hψ, rfl⟩) (Fin.snoc p x) x
    have hψ_real : ∀ k : M, ψ.Realize (Fin.snoc p x) ![k] ↔
        ¬φ.Realize p ![Structure.funMap (pvId.onFunction (pvSub 0)) ![x, k] ] := fun k => by
      simp only [ψ, BoundedFormula.realize_not, realize_substVar]
      refine not_congr (iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext r; simp [fSub]) ?_))
      ext r; fin_cases r; simp [fSub, subT, xT, realize_pvFuncT2, Term.realize]
    have hfin := hind ⟨(hψ_real _).mpr (by rw [pv0_sub_zero]; exact hnx), fun k hk hψk => by
      rw [hψ_real] at hψk ⊢
      intro hφk1
      have hlt_sub := pv0_sub_lt_of_lt (pv0_zero_le _) (pv0_succ_le_of_lt hk)
        ⟨pv0_zero_le _, fun h => (pv0_lt_succ_self k).2 (pv0_le_antisymm
          (pv0_lt_succ_self k).1 (by rw [← h]; exact pv0_zero_le k))⟩
      rw [pv0_sub_zero] at hlt_sub
      have hnext := hstep _ hlt_sub hφk1
      rw [pv0_succ_sub_succ hk] at hnext
      exact hψk hnext⟩
    rw [hψ_real, pv0_sub_self] at hfin
    exact hfin h0
  exact ⟨hdir true, hdir false⟩

/-- **Proposition (`prop:axioms` (a), `preliminaries.tex:63`)**: Over `TPV 0` (hence `S^1_2`), for
every `i ≥ 1` (`Σ^b_{i+1}`), `IND(Σ^b_{i+1}) ↔ MIN(Σ^b_{i+1}) ↔ MAX(Σ^b_{i+1})`. -/
theorem prop_axioms_a {i : ℕ} {M : Type*} [(PVLang 0).Structure M] [M ⊨ TPV 0] :
    (M ⊨ indScheme pvId (fun {_} φ => IsSigmaB (i + 1) φ) ↔
      M ⊨ minScheme pvId (fun {_} φ => IsSigmaB (i + 1) φ)) ∧
    (M ⊨ indScheme pvId (fun {_} φ => IsSigmaB (i + 1) φ) ↔
      M ⊨ maxScheme pvId (fun {_} φ => IsSigmaB (i + 1) φ)) := by
  constructor
  · constructor
    · intro hM
      have hPi := ind_sigma_iff_pi.mp hM
      refine ⟨fun σ hσ => ?_⟩
      rcases hσ with ⟨m, φ, hφ, rfl⟩
      rw [realize_minAxiom]
      intro p x hx
      by_contra hno
      push Not at hno
      let xT : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) := Term.var (Sum.inl (Fin.last m))
      let uVar : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) := Term.var (Sum.inr 1)
      let kVar : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) := Term.var (Sum.inr 0)
      let fSub : Fin m ⊕ Fin 1 → (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) :=
        Sum.elim (fun r => Term.var (Sum.inl r.castSucc)) (fun _ => uVar)
      let θ : (PVLang 0).BoundedFormula (Fin (m + 1)) 1 :=
        bdAll pvId xT (∼(pvLt pvId uVar kVar) ⊔ ∼(substVar fSub φ))
      have hθ : IsPiB (i + 1) θ :=
        IsBArith.bdAll xT (IsBArith.sup
          (IsBArith.of_isSharpBounded (IsSharpBounded.of_isQF
            ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
              (BoundedFormula.IsAtomic.equal _ _).isQF.not).not))
          (IsBArith.not (isBArith_substVar hφ fSub)))
      have hind := (realize_indAxiom pvId θ).mp
        (hPi.realize_of_mem _ ⟨m + 1, θ, hθ, rfl⟩) (Fin.snoc p x) x
      have hθ_real : ∀ k : M, θ.Realize (Fin.snoc p x) ![k] ↔
          ∀ u : M, Structure.RelMap (pvId.onRelation PVRel.le) ![u, x] →
            (Structure.RelMap (pvId.onRelation PVRel.le) ![u, k] ∧ u ≠ k) →
            ¬φ.Realize p ![u] := fun k => by
        rw [realize_bdAll]
        refine forall_congr' fun u => ?_
        have hsnoc : Fin.snoc ![k] u = ![k, u] := by ext j; fin_cases j <;> rfl
        rw [hsnoc, BoundedFormula.realize_sup, BoundedFormula.realize_not,
          BoundedFormula.realize_not, realize_pvLt, realize_substVar]
        have hφu : φ.Realize (fun a => (fSub (Sum.inl a)).realize (Sum.elim (Fin.snoc p x) ![k, u]))
            (fun j => (fSub (Sum.inr j)).realize (Sum.elim (Fin.snoc p x) ![k, u])) ↔
            φ.Realize p ![u] :=
          realize_fSub_snoc φ p x k u
        rw [hφu]
        simp only [uVar, kVar, xT, Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        tauto
      have hfin := hind ⟨(hθ_real _).mpr (fun u _ hu => (pv0_not_lt_zero u hu).elim),
        fun k hk hθk => (hθ_real _).mpr (fun u hux huk hφu => by
          have huk' := pv0_le_of_lt_succ huk
          by_cases heq : u = k
          · subst heq
            obtain ⟨w, hwu, hφw⟩ := hno u hk.1 hφu
            exact (hθ_real u).mp hθk w (pv0_le_trans hwu.1 hk.1) hwu hφw
          · exact (hθ_real k).mp hθk u hux ⟨huk', heq⟩ hφu)⟩
      obtain ⟨w, hwx, hφw⟩ := hno x (pv0_le_refl _) hx
      exact (hθ_real x).mp hfin w hwx.1 hwx hφw
    · intro hM
      refine ⟨fun σ hσ => ?_⟩
      rcases hσ with ⟨m, φ, hφ, rfl⟩
      rw [realize_indAxiom]
      intro p x ⟨h0, hstep⟩
      let xT : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) := Term.var (Sum.inl (Fin.last m))
      let subT : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) :=
        pvFuncT pvId (pvSub 0) ![xT, Term.var (Sum.inr 0)]
      let fSub : Fin m ⊕ Fin 1 → (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) :=
        Sum.elim (fun r => Term.var (Sum.inl r.castSucc)) (fun _ => subT)
      let ψ : (PVLang 0).BoundedFormula (Fin (m + 1)) 1 := substVar fSub φ
      have hψ : IsSigmaB (i + 1) ψ := isBArith_substVar hφ fSub
      have hmin := (realize_minAxiom pvId ψ).mp
        (hM.realize_of_mem _ ⟨m + 1, ψ, hψ, rfl⟩) (Fin.snoc p x) x
      have hψ_real : ∀ k : M, ψ.Realize (Fin.snoc p x) ![k] ↔
          φ.Realize p ![Structure.funMap (pvId.onFunction (pvSub 0)) ![x, k] ] := fun k => by
        rw [realize_substVar]
        refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext r; simp [fSub]) ?_)
        ext r; fin_cases r; simp [fSub, subT, xT, realize_pvFuncT2, Term.realize]
      obtain ⟨t, htx, hψt, hmin_t⟩ := hmin ((hψ_real x).mpr (by rw [pv0_sub_self]; exact h0))
      rw [hψ_real] at hψt
      by_cases ht0 : t = Structure.funMap (pvId.onFunction (pvZero 0)) ![]
      · rwa [ht0, pv0_sub_zero] at hψt
      · obtain ⟨hlt_sub, hsucc_eq⟩ := pv0_sub_pred_succ htx ht0
        have hnext := hstep _ hlt_sub hψt
        rw [hsucc_eq] at hnext
        exact (hmin_t _ (pv0_pred_lt ht0) ((hψ_real _).mpr hnext)).elim
  · constructor
    · intro hM
      refine ⟨fun σ hσ => ?_⟩
      rcases hσ with ⟨m, φ, hφ, rfl⟩
      rw [realize_maxAxiom]
      intro p x h0
      let xT : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) := Term.var (Sum.inl (Fin.last m))
      let uVar : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) := Term.var (Sum.inr 1)
      let kVar : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) := Term.var (Sum.inr 0)
      let fSub : Fin m ⊕ Fin 1 → (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) :=
        Sum.elim (fun r => Term.var (Sum.inl r.castSucc)) (fun _ => uVar)
      let θ : (PVLang 0).BoundedFormula (Fin (m + 1)) 1 :=
        bdEx pvId xT (pvLe pvId kVar uVar ⊓ substVar fSub φ)
      have hθ : IsSigmaB (i + 1) θ :=
        IsBArith.bdEx xT (IsBArith.inf
          (IsBArith.of_isSharpBounded (IsSharpBounded.of_isQF
            (BoundedFormula.IsAtomic.rel _ _).isQF))
          (isBArith_substVar hφ fSub))
      have hind := (realize_indAxiom pvId θ).mp
        (hM.realize_of_mem _ ⟨m + 1, θ, hθ, rfl⟩) (Fin.snoc p x) x
      have hθ_real : ∀ k : M, θ.Realize (Fin.snoc p x) ![k] ↔
          ∃ u : M, Structure.RelMap (pvId.onRelation PVRel.le) ![u, x] ∧
            Structure.RelMap (pvId.onRelation PVRel.le) ![k, u] ∧ φ.Realize p ![u] := fun k => by
        rw [realize_bdEx]
        refine exists_congr fun u => ?_
        have hsnoc : Fin.snoc ![k] u = ![k, u] := by ext j; fin_cases j <;> rfl
        rw [hsnoc, BoundedFormula.realize_inf, realize_pvLe, realize_substVar]
        have hφu : φ.Realize (fun a => (fSub (Sum.inl a)).realize (Sum.elim (Fin.snoc p x) ![k, u]))
            (fun j => (fSub (Sum.inr j)).realize (Sum.elim (Fin.snoc p x) ![k, u])) ↔
            φ.Realize p ![u] :=
          realize_fSub_snoc φ p x k u
        rw [hφu]
        simp only [uVar, kVar, xT, Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      by_cases htop : θ.Realize (Fin.snoc p x) ![x]
      · obtain ⟨u, hux, hxu, hφu⟩ := (hθ_real x).mp htop
        have hu_eq : u = x := pv0_le_antisymm hux hxu
        refine ⟨u, hux, hφu, fun v hvx hlt _ => ?_⟩
        rw [hu_eq] at hlt
        exact hlt.2 (pv0_le_antisymm hlt.1 hvx)
      · have hnot_step : ¬(∀ k : M,
            (Structure.RelMap (pvId.onRelation PVRel.le) ![k, x] ∧ k ≠ x) →
            θ.Realize (Fin.snoc p x) ![k] →
            θ.Realize (Fin.snoc p x) ![Structure.funMap (pvId.onFunction (pvSucc 0)) ![k] ]) :=
          fun hst => htop (hind ⟨(hθ_real _).mpr ⟨_, pv0_zero_le _, pv0_le_refl _, h0⟩, hst⟩)
        push Not at hnot_step
        obtain ⟨t, htlt, hθt, hnθt1⟩ := hnot_step
        obtain ⟨u, hux, htu, hφu⟩ := (hθ_real t).mp hθt
        have hut : u = t := by
          by_contra hne
          exact hnθt1 ((hθ_real _).mpr ⟨u, hux, pv0_succ_le_of_lt ⟨htu, fun h => hne h.symm⟩, hφu⟩)
        subst hut
        refine ⟨u, htlt.1, hφu, fun v hvx huv hφv => ?_⟩
        exact hnθt1 ((hθ_real _).mpr ⟨v, hvx, pv0_succ_le_of_lt huv, hφv⟩)
    · intro hM
      refine ⟨fun σ hσ => ?_⟩
      rcases hσ with ⟨m, φ, hφ, rfl⟩
      rw [realize_indAxiom]
      intro p x ⟨h0, hstep⟩
      obtain ⟨t, htx, hφt, hno⟩ :=
        (realize_maxAxiom pvId φ).mp (hM.realize_of_mem _ ⟨m, φ, hφ, rfl⟩) p x h0
      by_cases heq : t = x
      · rwa [← heq]
      · exact absurd (hstep t ⟨htx, heq⟩ hφt)
          (hno _ (pv0_succ_le_of_lt ⟨htx, heq⟩) (pv0_lt_succ_self t))

/-- **Proposition (`prop:axioms` (b), `preliminaries.tex:64`)**: Over `TPV 0` (hence `S^1_2`), for
every `i ≥ 1` (`Σ^b_{i+1}`), `LIND ↔ PIND ↔ LMIN ↔ LMAX` on `Σ^b_{i+1}`. -/
theorem prop_axioms_b {i : ℕ} {M : Type*} [(PVLang 0).Structure M] [M ⊨ TPV 0] :
    (M ⊨ lindScheme pvId (fun {_} φ => IsSigmaB (i + 1) φ) ↔
      M ⊨ pindScheme pvId (fun {_} φ => IsSigmaB (i + 1) φ)) ∧
    (M ⊨ lindScheme pvId (fun {_} φ => IsSigmaB (i + 1) φ) ↔
      M ⊨ lminScheme pvId (fun {_} φ => IsSigmaB (i + 1) φ)) ∧
    (M ⊨ lindScheme pvId (fun {_} φ => IsSigmaB (i + 1) φ) ↔
      M ⊨ lmaxScheme pvId (fun {_} φ => IsSigmaB (i + 1) φ)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- `LIND → PIND` via `pvPrefix(x, k)`
    intro hM
    refine ⟨fun σ hσ => ?_⟩
    rcases hσ with ⟨m, φ, hφ, rfl⟩
    rw [realize_pindAxiom]
    intro p x ⟨h0, hstep⟩
    let prefT : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) :=
      pvFuncT pvId (pvPrefix 0) ![Term.var (Sum.inl (Fin.last m)), Term.var (Sum.inr 0)]
    let fSub : Fin m ⊕ Fin 1 → (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) :=
      Sum.elim (fun r => Term.var (Sum.inl r.castSucc)) (fun _ => prefT)
    let ψ : (PVLang 0).BoundedFormula (Fin (m + 1)) 1 := substVar fSub φ
    have hψ : IsSigmaB (i + 1) ψ := isBArith_substVar hφ fSub
    have hlind := (realize_lindBAxiom pvId (pvIdFn 0) ψ).mp
      (hM.realize_of_mem _ ⟨m + 1, ψ, hψ, rfl⟩) (Fin.snoc p x) x
    dsimp only at hlind
    rw [pv0_id_eq] at hlind
    have hψ_real : ∀ k : M, ψ.Realize (Fin.snoc p x) ![k] ↔
        φ.Realize p ![Structure.funMap (pvId.onFunction (pvPrefix 0)) ![x, k] ] := fun k => by
      rw [realize_substVar]
      refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext r; simp [fSub]) ?_)
      ext r; fin_cases r; simp [fSub, prefT, realize_pvFuncT2, Term.realize]
    have hfin := hlind ⟨(hψ_real _).mpr (by rw [pv0_prefix_zero]; exact h0), fun k hk hψk => by
      rw [hψ_real] at hψk ⊢
      have hres := hstep
        (Structure.funMap (pvId.onFunction (pvPrefix 0))
          ![x, Structure.funMap (pvId.onFunction (pvSucc 0)) ![k] ])
        (pv0_prefix_le x _)
      rw [pv0_prefix_succ_half hk] at hres
      exact hres hψk⟩
    rwa [hψ_real, pv0_prefix_len] at hfin
  · -- `PIND → LIND` via `φ(|y|)`
    intro hM
    refine ⟨fun σ hσ => ?_⟩
    rcases hσ with ⟨m, φ, hφ, rfl⟩
    rw [realize_lindBAxiom]
    intro p x
    dsimp only
    rw [pv0_id_eq]
    intro ⟨h0, hstep⟩
    let lenT : (PVLang 0).Term (Fin m ⊕ Fin 1) := pvBitLenT pvId (Term.var (Sum.inr 0))
    let fSub : Fin m ⊕ Fin 1 → (PVLang 0).Term (Fin m ⊕ Fin 1) :=
      Sum.elim (fun r => Term.var (Sum.inl r)) (fun _ => lenT)
    let ψ : (PVLang 0).BoundedFormula (Fin m) 1 := substVar fSub φ
    have hψ : IsSigmaB (i + 1) ψ := isBArith_substVar hφ fSub
    have hpind := (realize_pindAxiom pvId ψ).mp (hM.realize_of_mem _ ⟨m, ψ, hψ, rfl⟩) p x
    have hψ_real : ∀ y : M, ψ.Realize p ![y] ↔
        φ.Realize p ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![y] ] := fun y => by
      rw [realize_substVar]
      refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext r; rfl) ?_)
      ext r; fin_cases r; simp [fSub, lenT, realize_pvBitLenT, Term.realize]
    have hfin := hpind ⟨(hψ_real _).mpr (by rw [pv0_len_zero]; exact h0), fun y hyx hψh => by
      rw [hψ_real] at hψh ⊢
      by_cases hy0 : y = Structure.funMap (pvId.onFunction (pvZero 0)) ![]
      · rw [hy0, pv0_len_zero]; exact h0
      · have hlen := pv0_len_half hy0
        have hlt := pv0_lt_of_succ_le (by rw [hlen]; exact pv0_len_mono hyx)
        have hnext := hstep _ hlt hψh
        rwa [hlen] at hnext⟩
    rwa [hψ_real] at hfin
  · -- `LIND → LMIN`
    intro hM
    have hminB := (prop_lind isValidBound_pvIdFn).1.mp hM
    refine ⟨fun σ hσ => ?_⟩
    rcases hσ with ⟨m, φ, hφ, rfl⟩
    rw [realize_lminAxiom]
    intro p x hx
    let xT : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) := Term.var (Sum.inl (Fin.last m))
    let nVar : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) := Term.var (Sum.inr 1)
    let kVar : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) := Term.var (Sum.inr 0)
    let fSub : Fin m ⊕ Fin 1 → (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) :=
      Sum.elim (fun r => Term.var (Sum.inl r.castSucc)) (fun _ => nVar)
    let θ : (PVLang 0).BoundedFormula (Fin (m + 1)) 1 :=
      bdEx pvId xT ((pvBitLenT pvId nVar =' kVar) ⊓ substVar fSub φ)
    have hθ : IsSigmaB (i + 1) θ :=
      IsBArith.bdEx xT (IsBArith.inf
        (IsBArith.of_isSharpBounded (IsSharpBounded.of_isQF
          (BoundedFormula.IsAtomic.equal _ _).isQF))
        (isBArith_substVar hφ fSub))
    have hθ_real : ∀ k : M, θ.Realize (Fin.snoc p x) ![k] ↔
        ∃ n : M, Structure.RelMap (pvId.onRelation PVRel.le) ![n, x] ∧
          Structure.funMap (pvId.onFunction (pvBitLen 0)) ![n] = k ∧ φ.Realize p ![n] := fun k => by
      rw [realize_bdEx]
      refine exists_congr fun n => ?_
      have hsnoc : Fin.snoc ![k] n = ![k, n] := by ext j; fin_cases j <;> rfl
      rw [hsnoc, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_substVar]
      have hφn : φ.Realize (fun a => (fSub (Sum.inl a)).realize (Sum.elim (Fin.snoc p x) ![k, n]))
          (fun j => (fSub (Sum.inr j)).realize (Sum.elim (Fin.snoc p x) ![k, n])) ↔
          φ.Realize p ![n] :=
        iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext r; simp [fSub])
          (by ext r; fin_cases r; simp [fSub, nVar]))
      rw [hφn]
      simp only [nVar, kVar, xT, realize_pvBitLenT, Term.realize, Sum.elim_inl,
        Sum.elim_inr, Fin.snoc_last, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    have hm := (realize_lminBAxiom pvId (pvIdFn 0) θ).mp
      (hminB.realize_of_mem _ ⟨m + 1, θ, hθ, rfl⟩) (Fin.snoc p x) x
    dsimp only at hm
    rw [pv0_id_eq] at hm
    obtain ⟨k, _, hθk, hmink⟩ := hm ((hθ_real _).mpr ⟨x, pv0_le_refl _, rfl, hx⟩)
    obtain ⟨n, hnx, hnk, hφn⟩ := (hθ_real k).mp hθk
    refine ⟨n, hnx, hφn, fun u hux hlt hφu => ?_⟩
    rw [hnk] at hlt
    exact hmink _ hlt ((hθ_real _).mpr ⟨u, hux, rfl, hφu⟩)
  · -- `LMIN → LIND` via `φ(|x| ∸ |y|)`
    intro hM
    refine ⟨fun σ hσ => ?_⟩
    rcases hσ with ⟨m, φ, hφ, rfl⟩
    rw [realize_lindBAxiom]
    intro p x
    dsimp only
    rw [pv0_id_eq]
    intro ⟨h0, hstep⟩
    let lenX : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) :=
      pvBitLenT pvId (Term.var (Sum.inl (Fin.last m)))
    let lenY : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) := pvBitLenT pvId (Term.var (Sum.inr 0))
    let fSub : Fin m ⊕ Fin 1 → (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) :=
      Sum.elim (fun r => Term.var (Sum.inl r.castSucc))
        (fun _ => pvFuncT pvId (pvSub 0) ![lenX, lenY])
    let ψ : (PVLang 0).BoundedFormula (Fin (m + 1)) 1 := substVar fSub φ
    have hψ : IsSigmaB (i + 1) ψ := isBArith_substVar hφ fSub
    have hψ_real : ∀ y : M, ψ.Realize (Fin.snoc p x) ![y] ↔
        φ.Realize p ![Structure.funMap (pvId.onFunction (pvSub 0))
          ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x],
            Structure.funMap (pvId.onFunction (pvBitLen 0)) ![y] ] ] := fun y => by
      rw [realize_substVar]
      refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext r; simp [fSub]) ?_)
      ext r; fin_cases r
      simp [fSub, lenX, lenY, realize_pvBitLenT, realize_pvFuncT2, Term.realize]
    have hmin := (realize_lminAxiom pvId ψ).mp
      (hM.realize_of_mem _ ⟨m + 1, ψ, hψ, rfl⟩) (Fin.snoc p x) x
    obtain ⟨n, hnx, hψn, hminn⟩ := hmin ((hψ_real x).mpr (by rw [pv0_sub_self]; exact h0))
    rw [hψ_real] at hψn
    by_cases hl0 : Structure.funMap (pvId.onFunction (pvBitLen 0)) ![n] =
        Structure.funMap (pvId.onFunction (pvZero 0)) ![]
    · rwa [hl0, pv0_sub_zero] at hψn
    · have hn0 : n ≠ Structure.funMap (pvId.onFunction (pvZero 0)) ![] := fun h =>
        hl0 (by rw [h, pv0_len_zero])
      have hlen_half := pv0_len_half hn0
      have hlt_len : Structure.RelMap (pvId.onRelation PVRel.le)
            ![Structure.funMap (pvId.onFunction (pvBitLen 0))
                ![Structure.funMap (pvId.onFunction (pvHalf 0)) ![n] ],
              Structure.funMap (pvId.onFunction (pvBitLen 0)) ![n] ] ∧
          Structure.funMap (pvId.onFunction (pvBitLen 0))
              ![Structure.funMap (pvId.onFunction (pvHalf 0)) ![n] ] ≠
            Structure.funMap (pvId.onFunction (pvBitLen 0)) ![n] := by
        rw [← hlen_half]; exact pv0_lt_succ_self _
      obtain ⟨hlt_sub, _⟩ := pv0_sub_pred_succ (pv0_len_mono hnx) hl0
      have hnext := hstep _ hlt_sub hψn
      have hsucc_sub := pv0_succ_sub_succ
        (a := Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x])
        (b := Structure.funMap (pvId.onFunction (pvBitLen 0))
          ![Structure.funMap (pvId.onFunction (pvHalf 0)) ![n] ])
        (pv0_lt_of_succ_le (by rw [hlen_half]; exact pv0_len_mono hnx))
      rw [hlen_half] at hsucc_sub
      rw [hsucc_sub] at hnext
      exact (hminn _ (pv0_le_trans (pv0_half_le n) hnx) hlt_len ((hψ_real _).mpr hnext)).elim
  · -- `LIND → LMAX`
    intro hM
    have hmaxB := (prop_lind isValidBound_pvIdFn).2.mp hM
    refine ⟨fun σ hσ => ?_⟩
    rcases hσ with ⟨m, φ, hφ, rfl⟩
    rw [realize_lmaxAxiom]
    intro p x h0
    let xT : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 1) := Term.var (Sum.inl (Fin.last m))
    let nVar : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) := Term.var (Sum.inr 1)
    let kVar : (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) := Term.var (Sum.inr 0)
    let fSub : Fin m ⊕ Fin 1 → (PVLang 0).Term (Fin (m + 1) ⊕ Fin 2) :=
      Sum.elim (fun r => Term.var (Sum.inl r.castSucc)) (fun _ => nVar)
    let θ : (PVLang 0).BoundedFormula (Fin (m + 1)) 1 :=
      bdEx pvId xT ((pvBitLenT pvId nVar =' kVar) ⊓ substVar fSub φ)
    have hθ : IsSigmaB (i + 1) θ :=
      IsBArith.bdEx xT (IsBArith.inf
        (IsBArith.of_isSharpBounded (IsSharpBounded.of_isQF
          (BoundedFormula.IsAtomic.equal _ _).isQF))
        (isBArith_substVar hφ fSub))
    have hθ_real : ∀ k : M, θ.Realize (Fin.snoc p x) ![k] ↔
        ∃ n : M, Structure.RelMap (pvId.onRelation PVRel.le) ![n, x] ∧
          Structure.funMap (pvId.onFunction (pvBitLen 0)) ![n] = k ∧ φ.Realize p ![n] := fun k => by
      rw [realize_bdEx]
      refine exists_congr fun n => ?_
      have hsnoc : Fin.snoc ![k] n = ![k, n] := by ext j; fin_cases j <;> rfl
      rw [hsnoc, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_substVar]
      have hφn : φ.Realize (fun a => (fSub (Sum.inl a)).realize (Sum.elim (Fin.snoc p x) ![k, n]))
          (fun j => (fSub (Sum.inr j)).realize (Sum.elim (Fin.snoc p x) ![k, n])) ↔
          φ.Realize p ![n] :=
        iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext r; simp [fSub])
          (by ext r; fin_cases r; simp [fSub, nVar]))
      rw [hφn]
      simp only [nVar, kVar, xT, realize_pvBitLenT, Term.realize, Sum.elim_inl,
        Sum.elim_inr, Fin.snoc_last, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    have hm := (realize_lmaxBAxiom pvId (pvIdFn 0) θ).mp
      (hmaxB.realize_of_mem _ ⟨m + 1, θ, hθ, rfl⟩) (Fin.snoc p x) x
    dsimp only at hm
    rw [pv0_id_eq] at hm
    obtain ⟨k, _, hθk, hmaxk⟩ := hm ((hθ_real _).mpr ⟨_, pv0_zero_le _, pv0_len_zero, h0⟩)
    obtain ⟨n, hnx, hnk, hφn⟩ := (hθ_real k).mp hθk
    refine ⟨n, hnx, hφn, fun u hux hlt hφu => ?_⟩
    rw [hnk] at hlt
    exact hmaxk _ (pv0_len_mono hux) hlt ((hθ_real _).mpr ⟨u, hux, rfl, hφu⟩)
  · -- `LMAX → LIND` via `φ(|y|)` and `pvPrefix(x, |n| + 1)`
    intro hM
    refine ⟨fun σ hσ => ?_⟩
    rcases hσ with ⟨m, φ, hφ, rfl⟩
    rw [realize_lindBAxiom]
    intro p x
    dsimp only
    rw [pv0_id_eq]
    intro ⟨h0, hstep⟩
    let lenT : (PVLang 0).Term (Fin m ⊕ Fin 1) := pvBitLenT pvId (Term.var (Sum.inr 0))
    let fSub : Fin m ⊕ Fin 1 → (PVLang 0).Term (Fin m ⊕ Fin 1) :=
      Sum.elim (fun r => Term.var (Sum.inl r)) (fun _ => lenT)
    let ψ : (PVLang 0).BoundedFormula (Fin m) 1 := substVar fSub φ
    have hψ : IsSigmaB (i + 1) ψ := isBArith_substVar hφ fSub
    have hψ_real : ∀ y : M, ψ.Realize p ![y] ↔
        φ.Realize p ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![y] ] := fun y => by
      rw [realize_substVar]
      refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext r; rfl) ?_)
      ext r; fin_cases r; simp [fSub, lenT, realize_pvBitLenT, Term.realize]
    obtain ⟨n, hnx, hψn, hmaxn⟩ := (realize_lmaxAxiom pvId ψ).mp
      (hM.realize_of_mem _ ⟨m, ψ, hψ, rfl⟩) p x ((hψ_real _).mpr (by rw [pv0_len_zero]; exact h0))
    rw [hψ_real] at hψn
    by_cases heq : Structure.funMap (pvId.onFunction (pvBitLen 0)) ![n] =
        Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x]
    · rwa [← heq]
    · have hlt : Structure.RelMap (pvId.onRelation PVRel.le)
          ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![n],
            Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] ∧
        Structure.funMap (pvId.onFunction (pvBitLen 0)) ![n] ≠
          Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] := ⟨pv0_len_mono hnx, heq⟩
      let u := Structure.funMap (pvId.onFunction (pvPrefix 0))
        ![x, Structure.funMap (pvId.onFunction (pvSucc 0))
          ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![n] ] ]
      have hlu : Structure.funMap (pvId.onFunction (pvBitLen 0)) ![u] =
          Structure.funMap (pvId.onFunction (pvSucc 0))
            ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![n] ] :=
        pv0_len_prefix (pv0_succ_le_of_lt hlt)
      exact (hmaxn u (pv0_prefix_le x _) (by rw [hlu]; exact pv0_lt_succ_self _)
        ((hψ_real u).mpr (by rw [hlu]; exact hstep _ hlt hψn))).elim

end Papers.arxiv_2602_19934
