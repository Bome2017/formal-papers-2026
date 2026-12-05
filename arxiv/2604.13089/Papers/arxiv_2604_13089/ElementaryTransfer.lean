module

public import Papers.arxiv_2604_13089.ModelExtension

/-!
# Elementary Transfer of Analytic Nonstandard Structure

This module completes the transfer of `NonstandardRealExt` along any elementary embedding
$e : K \hookrightarrow_e[\mathcal{L}] M$ for Alexander Shnirelman's paper *On the Structure of
Asymptotic Space of the Lobachevsky Plane* (`arXiv:2604.13089v1`, Sections 4.5 and 5):
- **Logarithm and exponential transfer (`transferStarLogHelpers`, `transferStarExpHelpers`,
  `transferStarExpMoreHelpers`, `transferToRealHelpers`)**: transferring the algebraic laws and
  order-preserving inverse properties of ${}^*\log$ and ${}^*\exp$ from $K$ onto $M$.
- **Trigonometric and hyperbolic transfer (`transferStarCosLipHelpers`,
  `transferStarCosBoundHelpers`, `transferStarTrigHelpers₁`, `transferStarTrigHelpers₂`)**:
  transferring Lipschitz continuity, periodicity, Taylor bounds, and hyperbolic identities for
  ${}^*\cos$, ${}^*\cosh$, and ${}^*\sinh$.
- **Full `NonstandardRealExt` transfer (`nonstandardRealExtDataOfElementaryEmbedding`)**:
  packaging the transferred `LinearOrder`, `Field`, `IsOrderedRing`, and `NonstandardRealExt`
  instances on $M$ so that `nonstandardRealStructure M` agrees definitionally with the given
  $\mathcal{L}$-structure on $M$.

## Main declarations

- `Papers.«arxiv-2604.13089».nonstandardRealExtDataOfElementaryEmbedding`: full transfer of
  ordered field and `NonstandardRealExt` data along an elementary $\mathcal{L}$-embedding.

## Source correspondence

- `main.tex`, Section 4.5 (`main.tex:577–600`, Theorem 4.2 at line
  593) and Section 5 (`(5.1)–(5.9)`, `main.tex:628–695`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_2604_13089

section AnalyticTransferHelpers

attribute [local instance] nonstandardRealStructure

theorem transferStarLogHelpers (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    [LinearOrder M] [Field M]
    (hadd : ∀ x y : M, instM.funMap NonstandardRealFunc.add ![x, y] = x + y)
    (hmul : ∀ x y : M, instM.funMap NonstandardRealFunc.mul ![x, y] = x * y)
    (hneg : ∀ x : M, instM.funMap NonstandardRealFunc.neg ![x] = -x)
    (hinv : ∀ x : M, instM.funMap NonstandardRealFunc.inv ![x] = x⁻¹)
    (hlt : ∀ x y : M, instM.RelMap NonstandardRealRel.lt ![x, y] ↔ x < y)
    (htoReal_zero : instM.funMap (NonstandardRealConst.realConst 0) Fin.elim0 = 0) :
    (∀ {x y : M}, 0 < x → 0 < y →
      instM.funMap NonstandardRealFunc.starLog ![x * y] =
        instM.funMap NonstandardRealFunc.starLog ![x] +
          instM.funMap NonstandardRealFunc.starLog ![y]) ∧
    (∀ x : M, instM.funMap NonstandardRealFunc.starLog ![x⁻¹] =
      -instM.funMap NonstandardRealFunc.starLog ![x]) ∧
    instM.funMap NonstandardRealFunc.starLog
      ![instM.funMap (NonstandardRealConst.realConst 1) Fin.elim0] = 0 := by
  refine ⟨fun {x y} hx hy ↦ ?_, fun x ↦ ?_, ?_⟩
  · have h := transferFormula3 e ((fLt3 (tReal 0) (var 0)).imp ((fLt3 (tReal 0) (var 1)).imp
      ((tLog (tMul (var 0) (var 1))).equal (tAdd (tLog (var 0)) (tLog (var 1)))))) fun a b _ ↦ by
        simp only [Formula.realize_imp, fLt3_realize_K, Formula.realize_equal, tReal_realize_K,
          tLog_realize_K, tMul_realize_K, tAdd_realize_K, Term.realize_var, map_zero,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact fun ha hb ↦ NonstandardRealExt.starLog_mul ha hb
    have h' := h x y x
    simp only [Formula.realize_imp, fLt3_realize, Formula.realize_equal, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h'
    rw [tReal_realize_M (M := M), htoReal_zero, hlt, tLog_realize_M (M := M),
      tMul_realize_M (M := M), tAdd_realize_M (M := M), tLog_realize_M (M := M),
      tLog_realize_M (M := M), Term.realize_var, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, hmul, hadd] at h'
    exact h' hx ((hlt _ _).mpr hy)
  · have h := transferEq3 e (tLog (tInv (var 0))) (tNeg (tLog (var 0))) fun a _ _ ↦ by
      simp only [tLog_realize_K, tInv_realize_K, tNeg_realize_K, Term.realize_var,
        Matrix.cons_val_zero]
      exact NonstandardRealExt.starLog_inv a
    have h' := h x x x
    rw [tLog_realize_M (M := M), tInv_realize_M (M := M), tNeg_realize_M (M := M),
      tLog_realize_M (M := M), Term.realize_var, Matrix.cons_val_zero, hinv, hneg] at h'
    exact h'
  · have h := transferEq3 e (tLog (tReal 1)) (tReal 0) fun _ _ _ ↦ by
      simp only [tLog_realize_K, tReal_realize_K, map_one, map_zero]
      exact NonstandardRealExt.starLog_one
    have h' := h (0 : M) (0 : M) (0 : M)
    rw [tLog_realize_M (M := M), tReal_realize_M (M := M), tReal_realize_M (M := M),
      htoReal_zero] at h'
    exact h'

theorem transferStarExpHelpers (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    [LinearOrder M] [Field M]
    (hlt : ∀ x y : M, instM.RelMap NonstandardRealRel.lt ![x, y] ↔ x < y)
    (htoReal_zero : instM.funMap (NonstandardRealConst.realConst 0) Fin.elim0 = 0)
    (htoReal_one : instM.funMap (NonstandardRealConst.realConst 1) Fin.elim0 = 1) :
    instM.funMap NonstandardRealFunc.starExp
      ![instM.funMap (NonstandardRealConst.realConst 0) Fin.elim0] = 1 ∧
    StrictMono (fun x : M ↦ instM.funMap NonstandardRealFunc.starExp ![x]) ∧
    (∀ x : M, instM.funMap NonstandardRealFunc.starLog
      ![instM.funMap NonstandardRealFunc.starExp ![x] ] = x) ∧
    (∀ {x : M}, 0 < x → instM.funMap NonstandardRealFunc.starExp
      ![instM.funMap NonstandardRealFunc.starLog ![x] ] = x) := by
  refine ⟨?_, fun x y hxy ↦ ?_, fun x ↦ ?_, fun {x} hx ↦ ?_⟩
  · have h := transferEq3 e (tExp (tReal 0)) (tReal 1) fun _ _ _ ↦ by
      simp only [tExp_realize_K, tReal_realize_K, map_zero, map_one]
      exact NonstandardRealExt.starExp_zero
    have h' := h (0 : M) (0 : M) (0 : M)
    rw [tExp_realize_M (M := M), tReal_realize_M (M := M), tReal_realize_M (M := M),
      htoReal_one] at h'
    exact h'
  · have h := transferLtImpLt3 e (var 0) (var 1) (tExp (var 0)) (tExp (var 1)) fun a b _ ↦ by
      simp only [tExp_realize_K, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact fun hab ↦ NonstandardRealExt.starExp_strictMono hab
    have hx' : instM.RelMap NonstandardRealRel.lt
        ![(var 0 : nonstandardRealLanguage.Term (Fin 3)).realize ![x, y, x],
          (var 1 : nonstandardRealLanguage.Term (Fin 3)).realize ![x, y, x] ] := by
      rw [Term.realize_var, Term.realize_var]
      exact (hlt _ _).mpr hxy
    have h' := h x y x hx'
    rw [tExp_realize_M (M := M), tExp_realize_M (M := M), Term.realize_var, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, hlt] at h'
    exact h'
  · have h := transferEq3 e (tLog (tExp (var 0))) (var 0) fun a _ _ ↦ by
      simp only [tLog_realize_K, tExp_realize_K, Term.realize_var, Matrix.cons_val_zero]
      exact NonstandardRealExt.starLog_starExp a
    have h' := h x x x
    rw [tLog_realize_M (M := M), tExp_realize_M (M := M), Term.realize_var,
      Matrix.cons_val_zero] at h'
    exact h'
  · have h := transferLtImpEq3 e (tReal 0) (var 0) (tExp (tLog (var 0))) (var 0) fun a _ _ ↦ by
      simp only [tReal_realize_K, tExp_realize_K, tLog_realize_K, Term.realize_var, map_zero,
        Matrix.cons_val_zero]
      exact fun ha ↦ NonstandardRealExt.starExp_starLog ha
    have hx' : instM.RelMap NonstandardRealRel.lt
        ![(tReal 0).realize ![x, x, x],
          (var 0 : nonstandardRealLanguage.Term (Fin 3)).realize ![x, x, x] ] := by
      rw [tReal_realize_M (M := M), Term.realize_var, htoReal_zero]
      exact (hlt _ _).mpr hx
    have h' := h x x x hx'
    rw [tExp_realize_M (M := M), tLog_realize_M (M := M), Term.realize_var,
      Matrix.cons_val_zero] at h'
    exact h'

theorem transferStarExpMoreHelpers (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    [LinearOrder M] [Field M]
    (hadd : ∀ x y : M, instM.funMap NonstandardRealFunc.add ![x, y] = x + y)
    (hmul : ∀ x y : M, instM.funMap NonstandardRealFunc.mul ![x, y] = x * y)
    (hneg : ∀ x : M, instM.funMap NonstandardRealFunc.neg ![x] = -x)
    (hinv : ∀ x : M, instM.funMap NonstandardRealFunc.inv ![x] = x⁻¹)
    (hlt : ∀ x y : M, instM.RelMap NonstandardRealRel.lt ![x, y] ↔ x < y)
    (htoReal_zero : instM.funMap (NonstandardRealConst.realConst 0) Fin.elim0 = 0) :
    (∀ x : M, 0 < instM.funMap NonstandardRealFunc.starExp ![x]) ∧
    (∀ x y : M, instM.funMap NonstandardRealFunc.starExp ![x + y] =
      instM.funMap NonstandardRealFunc.starExp ![x] *
        instM.funMap NonstandardRealFunc.starExp ![y]) ∧
    (∀ x : M, instM.funMap NonstandardRealFunc.starExp ![-x] =
      (instM.funMap NonstandardRealFunc.starExp ![x])⁻¹) := by
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
  · have h := transferLt3 e (tReal 0) (tExp (var 0)) fun a _ _ ↦ by
      simp only [tReal_realize_K, tExp_realize_K, Term.realize_var, map_zero,
        Matrix.cons_val_zero]
      exact NonstandardRealExt.starExp_pos a
    have h' := h x x x
    rw [tReal_realize_M (M := M), tExp_realize_M (M := M), Term.realize_var,
      Matrix.cons_val_zero, htoReal_zero, hlt] at h'
    exact h'
  · have h := transferEq3 e (tExp (tAdd (var 0) (var 1)))
      (tMul (tExp (var 0)) (tExp (var 1))) fun a b _ ↦ by
        simp only [tExp_realize_K, tAdd_realize_K, tMul_realize_K, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact NonstandardRealExt.starExp_add a b
    have h' := h x y x
    rw [tExp_realize_M (M := M), tAdd_realize_M (M := M), tMul_realize_M (M := M),
      tExp_realize_M (M := M), tExp_realize_M (M := M), Term.realize_var, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, hadd, hmul] at h'
    exact h'
  · have h := transferEq3 e (tExp (tNeg (var 0))) (tInv (tExp (var 0))) fun a _ _ ↦ by
      simp only [tExp_realize_K, tNeg_realize_K, tInv_realize_K, Term.realize_var,
        Matrix.cons_val_zero]
      exact NonstandardRealExt.starExp_neg a
    have h' := h x x x
    rw [tExp_realize_M (M := M), tNeg_realize_M (M := M), tInv_realize_M (M := M),
      tExp_realize_M (M := M), Term.realize_var, Matrix.cons_val_zero, hneg, hinv] at h'
    exact h'

theorem transferToRealHelpers (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    [Field M] :
    (∀ r : ℝ, instM.funMap NonstandardRealFunc.starExp
      ![instM.funMap (NonstandardRealConst.realConst r : nonstandardRealLanguage.Functions 0)
        Fin.elim0] =
      instM.funMap (NonstandardRealConst.realConst (Real.exp r) :
        nonstandardRealLanguage.Functions 0) Fin.elim0) ∧
    (∀ r : ℝ, instM.funMap NonstandardRealFunc.starLog
      ![instM.funMap (NonstandardRealConst.realConst r : nonstandardRealLanguage.Functions 0)
        Fin.elim0] =
      instM.funMap (NonstandardRealConst.realConst (Real.log r) :
        nonstandardRealLanguage.Functions 0) Fin.elim0) ∧
    (∀ r : ℝ, instM.funMap NonstandardRealFunc.starCos
      ![instM.funMap (NonstandardRealConst.realConst r : nonstandardRealLanguage.Functions 0)
        Fin.elim0] =
      instM.funMap (NonstandardRealConst.realConst (Real.cos r) :
        nonstandardRealLanguage.Functions 0) Fin.elim0) := by
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
  · have h := transferEq3 e (tExp (tReal r)) (tReal (Real.exp r)) fun _ _ _ ↦ by
      simp only [tExp_realize_K, tReal_realize_K]
      exact NonstandardRealExt.starExp_toReal r
    have h' := h (0 : M) (0 : M) (0 : M)
    rw [tExp_realize_M (M := M), tReal_realize_M (M := M), tReal_realize_M (M := M)] at h'
    exact h'
  · have h := transferEq3 e (tLog (tReal r)) (tReal (Real.log r)) fun _ _ _ ↦ by
      simp only [tLog_realize_K, tReal_realize_K]
      exact NonstandardRealExt.starLog_toReal r
    have h' := h (0 : M) (0 : M) (0 : M)
    rw [tLog_realize_M (M := M), tReal_realize_M (M := M), tReal_realize_M (M := M)] at h'
    exact h'
  · have h := transferEq3 e (tCos (tReal r)) (tReal (Real.cos r)) fun _ _ _ ↦ by
      simp only [tCos_realize_K, tReal_realize_K]
      exact NonstandardRealExt.starCos_toReal r
    have h' := h (0 : M) (0 : M) (0 : M)
    rw [tCos_realize_M (M := M), tReal_realize_M (M := M), tReal_realize_M (M := M)] at h'
    exact h'

theorem transferStarCosLipHelpers (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    [LinearOrder M] [Field M] [IsOrderedRing M]
    (hadd : ∀ x y : M, instM.funMap NonstandardRealFunc.add ![x, y] = x + y)
    (hneg : ∀ x : M, instM.funMap NonstandardRealFunc.neg ![x] = -x)
    (hle : ∀ x y : M, instM.RelMap NonstandardRealRel.le ![x, y] ↔ x ≤ y) :
    (∀ x : M, instM.funMap NonstandardRealFunc.starCos ![-x] =
      instM.funMap NonstandardRealFunc.starCos ![x]) ∧
    (∀ x y : M, |instM.funMap NonstandardRealFunc.starCos ![x] -
      instM.funMap NonstandardRealFunc.starCos ![y]| ≤ |x - y|) := by
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h := transferEq3 e (tCos (tNeg (var 0))) (tCos (var 0)) fun a _ _ ↦ by
      simp only [tCos_realize_K, tNeg_realize_K, Term.realize_var, Matrix.cons_val_zero]
      exact NonstandardRealExt.starCos_neg a
    have h' := h x x x
    rw [tCos_realize_M (M := M), tNeg_realize_M (M := M), tCos_realize_M (M := M),
      Term.realize_var, Matrix.cons_val_zero, hneg] at h'
    exact h'
  · let dCos := tAdd (tCos (var 0)) (tNeg (tCos (var 1)))
    let dVar := tAdd (var 0) (tNeg (var 1))
    have h_pos : ∀ x y : M, x ≥ y →
        instM.funMap NonstandardRealFunc.starCos ![x] -
          instM.funMap NonstandardRealFunc.starCos ![y] ≤ x - y := by
      have h := transferLeImpLe3 e (var 1) (var 0) dCos dVar fun a b _ ↦ by
        simp only [dCos, dVar, tAdd_realize_K, tCos_realize_K, tNeg_realize_K, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one, ← sub_eq_add_neg]
        intro hba
        have hbnd := NonstandardRealExt.starCos_sub_starCos_le a b
        rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hbnd
        exact (le_abs_self _).trans hbnd
      intro x y hxy
      have hxy' : instM.RelMap NonstandardRealRel.le
          ![(var 1 : nonstandardRealLanguage.Term (Fin 3)).realize ![x, y, x],
            (var 0 : nonstandardRealLanguage.Term (Fin 3)).realize ![x, y, x] ] := by
        rw [Term.realize_var, Term.realize_var]
        exact (hle _ _).mpr hxy
      have h' := h x y x hxy'
      rw [tAdd_realize_M (M := M), tCos_realize_M (M := M), tNeg_realize_M (M := M),
        tCos_realize_M (M := M), tAdd_realize_M (M := M), tNeg_realize_M (M := M),
        Term.realize_var, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
        hneg, hneg, hadd, hadd, ← sub_eq_add_neg, ← sub_eq_add_neg, hle] at h'
      exact h'
    have h_neg : ∀ x y : M, x ≥ y →
        -(x - y) ≤ instM.funMap NonstandardRealFunc.starCos ![x] -
          instM.funMap NonstandardRealFunc.starCos ![y] := by
      have h := transferLeImpLe3 e (var 1) (var 0) (tNeg dVar) dCos fun a b _ ↦ by
        simp only [dCos, dVar, tAdd_realize_K, tCos_realize_K, tNeg_realize_K, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one, ← sub_eq_add_neg]
        intro hba
        have hbnd := NonstandardRealExt.starCos_sub_starCos_le a b
        rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hbnd
        exact (abs_le.mp hbnd).1
      intro x y hxy
      have hxy' : instM.RelMap NonstandardRealRel.le
          ![(var 1 : nonstandardRealLanguage.Term (Fin 3)).realize ![x, y, x],
            (var 0 : nonstandardRealLanguage.Term (Fin 3)).realize ![x, y, x] ] := by
        rw [Term.realize_var, Term.realize_var]
        exact (hle _ _).mpr hxy
      have h' := h x y x hxy'
      dsimp only [dCos, dVar] at h'
      rw [tNeg_realize_M (M := M), tAdd_realize_M (M := M), tNeg_realize_M (M := M),
        tAdd_realize_M (M := M), tCos_realize_M (M := M), tNeg_realize_M (M := M),
        tCos_realize_M (M := M), Term.realize_var, Term.realize_var, Matrix.cons_val_zero,
        Matrix.cons_val_one, hneg, hneg, hneg, hadd, hadd, ← sub_eq_add_neg, ← sub_eq_add_neg,
        hle] at h'
      exact h'
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm (instM.funMap NonstandardRealFunc.starCos ![x]), abs_sub_comm x]
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact abs_le.mpr ⟨h_neg y x hxy, h_pos y x hxy⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact abs_le.mpr ⟨h_neg x y hyx, h_pos x y hyx⟩

theorem transferStarCosBoundHelpers (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    [LinearOrder M] [Field M]
    (hadd : ∀ x y : M, instM.funMap NonstandardRealFunc.add ![x, y] = x + y)
    (hmul : ∀ x y : M, instM.funMap NonstandardRealFunc.mul ![x, y] = x * y)
    (hneg : ∀ x : M, instM.funMap NonstandardRealFunc.neg ![x] = -x)
    (hinv : ∀ x : M, instM.funMap NonstandardRealFunc.inv ![x] = x⁻¹)
    (hle : ∀ x y : M, instM.RelMap NonstandardRealRel.le ![x, y] ↔ x ≤ y)
    (htoReal_zero : instM.funMap (NonstandardRealConst.realConst 0) Fin.elim0 = 0)
    (htoReal_one : instM.funMap (NonstandardRealConst.realConst 1) Fin.elim0 = 1)
    (htoReal_four : instM.funMap (NonstandardRealConst.realConst 4) Fin.elim0 = 4) :
    (∀ {x : M}, 0 ≤ x → x ≤ 1 → x ^ 2 / 4 ≤ 1 - instM.funMap NonstandardRealFunc.starCos ![x]) ∧
    (∀ x : M, -1 ≤ instM.funMap NonstandardRealFunc.starCos ![x]) := by
  refine ⟨fun {x} hx0 hx1 ↦ ?_, fun x ↦ ?_⟩
  · have h := transferLeLeImpLe3 e (tReal 0) (var 0) (var 0) (tReal 1)
      (tMul (tMul (var 0) (var 0)) (tInv (tReal 4))) (tAdd (tReal 1) (tNeg (tCos (var 0))))
      fun a _ _ ↦ by
        simp only [tReal_realize_K, tMul_realize_K, tInv_realize_K, tAdd_realize_K, tNeg_realize_K,
          tCos_realize_K, Term.realize_var, map_zero, map_one, map_ofNat, Matrix.cons_val_zero,
          ← sub_eq_add_neg, ← div_eq_mul_inv, ← sq]
        exact fun ha0 ha1 ↦ NonstandardRealExt.quarter_sq_le_one_sub_starCos ha0 ha1
    have hx0' : instM.RelMap NonstandardRealRel.le
        ![(tReal 0).realize ![x, x, x],
          (var 0 : nonstandardRealLanguage.Term (Fin 3)).realize ![x, x, x] ] := by
      rw [tReal_realize_M (M := M), Term.realize_var, htoReal_zero]
      exact (hle _ _).mpr hx0
    have hx1' : instM.RelMap NonstandardRealRel.le
        ![(var 0 : nonstandardRealLanguage.Term (Fin 3)).realize ![x, x, x],
          (tReal 1).realize ![x, x, x] ] := by
      rw [tReal_realize_M (M := M), Term.realize_var, htoReal_one]
      exact (hle _ _).mpr hx1
    have h' := h x x x hx0' hx1'
    rw [tMul_realize_M (M := M), tMul_realize_M (M := M), tInv_realize_M (M := M),
      tAdd_realize_M (M := M), tNeg_realize_M (M := M), tCos_realize_M (M := M),
      tReal_realize_M (M := M), tReal_realize_M (M := M), Term.realize_var,
      Matrix.cons_val_zero, htoReal_four, htoReal_one, hmul, hinv, hmul, hneg, hadd, hle,
      ← sub_eq_add_neg, ← div_eq_mul_inv, ← sq] at h'
    exact h'
  · have h := transferLe3 e (tNeg (tReal 1)) (tCos (var 0)) fun a _ _ ↦ by
      simp only [tNeg_realize_K, tReal_realize_K, tCos_realize_K, Term.realize_var, map_one,
        Matrix.cons_val_zero]
      exact NonstandardRealExt.neg_one_le_starCos a
    have h' := h x x x
    rw [tNeg_realize_M (M := M), tReal_realize_M (M := M), tCos_realize_M (M := M),
      Term.realize_var, Matrix.cons_val_zero, htoReal_one, hneg, hle] at h'
    exact h'

theorem transferStarTrigHelpers₁ (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    [LinearOrder M] [Field M]
    (hadd : ∀ x y : M, instM.funMap NonstandardRealFunc.add ![x, y] = x + y)
    (hmul : ∀ x y : M, instM.funMap NonstandardRealFunc.mul ![x, y] = x * y)
    (hneg : ∀ x : M, instM.funMap NonstandardRealFunc.neg ![x] = -x)
    (hinv : ∀ x : M, instM.funMap NonstandardRealFunc.inv ![x] = x⁻¹)
    (toRealHom : ℝ →+*o M)
    (htoReal_eq : ∀ r : ℝ,
      toRealHom r = instM.funMap (NonstandardRealConst.realConst r) Fin.elim0) :
    (∀ (x : M) (k : ℤ),
      instM.funMap NonstandardRealFunc.starCos ![x - (k : M) * toRealHom (2 * Real.pi)] =
        instM.funMap NonstandardRealFunc.starCos ![x]) ∧
    (∀ x : M, instM.funMap NonstandardRealFunc.starCosh ![x] =
      (instM.funMap NonstandardRealFunc.starExp ![x] +
        instM.funMap NonstandardRealFunc.starExp ![-x]) / 2) := by
  refine ⟨fun x k ↦ ?_, fun x ↦ ?_⟩
  · have h := transferEq3 e (tCos (tAdd (var 0)
      (tNeg (tMul (tReal (k : ℝ)) (tReal (2 * Real.pi)))))) (tCos (var 0)) fun a _ _ ↦ by
        simp only [tCos_realize_K, tAdd_realize_K, tNeg_realize_K, tMul_realize_K, tReal_realize_K,
          Term.realize_var, Matrix.cons_val_zero, ← sub_eq_add_neg]
        have hk : (NonstandardRealExt.toReal (K := K) (k : ℝ)) = (k : K) :=
          map_intCast NonstandardRealExt.toReal k
        rw [hk]
        exact NonstandardRealExt.starCos_sub_two_pi_mul_int a k
    have h' := h x x x
    rw [tCos_realize_M (M := M), tAdd_realize_M (M := M), tNeg_realize_M (M := M),
      tMul_realize_M (M := M), tReal_realize_M (M := M), tReal_realize_M (M := M),
      tCos_realize_M (M := M), Term.realize_var, Matrix.cons_val_zero,
      ← htoReal_eq, ← htoReal_eq, map_intCast, hmul, hneg, hadd, ← sub_eq_add_neg] at h'
    exact h'
  · have h := transferEq3 e (tCosh (var 0))
      (tMul (tAdd (tExp (var 0)) (tExp (tNeg (var 0)))) (tInv (tReal 2))) fun a _ _ ↦ by
        simp only [tCosh_realize_K, tMul_realize_K, tAdd_realize_K, tExp_realize_K, tNeg_realize_K,
          tInv_realize_K, tReal_realize_K, Term.realize_var, Matrix.cons_val_zero, map_ofNat,
          ← div_eq_mul_inv]
        exact NonstandardRealExt.starCosh_eq a
    have h' := h x x x
    rw [tCosh_realize_M (M := M), tMul_realize_M (M := M), tAdd_realize_M (M := M),
      tExp_realize_M (M := M), tExp_realize_M (M := M), tNeg_realize_M (M := M),
      tInv_realize_M (M := M), tReal_realize_M (M := M), Term.realize_var,
      Matrix.cons_val_zero, ← htoReal_eq, map_ofNat, hneg, hadd, hinv, hmul,
      ← div_eq_mul_inv] at h'
    exact h'

theorem transferStarTrigHelpers₂ (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    [LinearOrder M] [Field M] [IsOrderedRing M]
    (hadd : ∀ x y : M, instM.funMap NonstandardRealFunc.add ![x, y] = x + y)
    (hmul : ∀ x y : M, instM.funMap NonstandardRealFunc.mul ![x, y] = x * y)
    (hneg : ∀ x : M, instM.funMap NonstandardRealFunc.neg ![x] = -x)
    (hinv : ∀ x : M, instM.funMap NonstandardRealFunc.inv ![x] = x⁻¹)
    (hle : ∀ x y : M, instM.RelMap NonstandardRealRel.le ![x, y] ↔ x ≤ y)
    (toRealHom : ℝ →+*o M)
    (htoReal_eq : ∀ r : ℝ,
      toRealHom r = instM.funMap (NonstandardRealConst.realConst r) Fin.elim0) :
    (∀ x : M, instM.funMap NonstandardRealFunc.starSinh ![x] =
      (instM.funMap NonstandardRealFunc.starExp ![x] -
        instM.funMap NonstandardRealFunc.starExp ![-x]) / 2) ∧
    (∀ x : M, 1 - x ^ 2 / 2 ≤ instM.funMap NonstandardRealFunc.starCos ![x]) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have h := transferEq3 e (tMul (tReal 2) (tSinh (var 0)))
      (tAdd (tExp (var 0)) (tNeg (tExp (tNeg (var 0))))) fun a _ _ ↦ by
        simp only [tMul_realize_K, tReal_realize_K, tSinh_realize_K, tAdd_realize_K,
          tExp_realize_K, tNeg_realize_K, Term.realize_var, Matrix.cons_val_zero, map_ofNat,
          ← sub_eq_add_neg, NonstandardRealExt.starSinh_eq a]
        ring
    have h' := h x x x
    rw [tMul_realize_M (M := M), tReal_realize_M (M := M), tSinh_realize_M (M := M),
      tAdd_realize_M (M := M), tExp_realize_M (M := M), tNeg_realize_M (M := M),
      tExp_realize_M (M := M), tNeg_realize_M (M := M), Term.realize_var,
      Matrix.cons_val_zero, ← htoReal_eq, map_ofNat, hneg, hneg, hadd, hmul,
      ← sub_eq_add_neg] at h'
    have htwo : (2 : M) ≠ 0 := two_ne_zero
    calc instM.funMap NonstandardRealFunc.starSinh ![x]
        = (2 * instM.funMap NonstandardRealFunc.starSinh ![x]) / 2 := by field_simp
      _ = (instM.funMap NonstandardRealFunc.starExp ![x] -
          instM.funMap NonstandardRealFunc.starExp ![-x]) / 2 := by rw [h']
  · have h := transferLe3 e (tAdd (tReal 1)
      (tNeg (tMul (tMul (var 0) (var 0)) (tInv (tReal 2))))) (tCos (var 0)) fun a _ _ ↦ by
        simp only [tAdd_realize_K, tReal_realize_K, tNeg_realize_K, tMul_realize_K,
          tInv_realize_K, tCos_realize_K, Term.realize_var, map_one, map_ofNat,
          Matrix.cons_val_zero, ← sub_eq_add_neg, ← div_eq_mul_inv, ← sq]
        exact NonstandardRealExt.one_sub_sq_div_two_le_starCos a
    have h' := h x x x
    rw [tAdd_realize_M (M := M), tReal_realize_M (M := M), tNeg_realize_M (M := M),
      tMul_realize_M (M := M), tMul_realize_M (M := M), tInv_realize_M (M := M),
      tReal_realize_M (M := M), tCos_realize_M (M := M), Term.realize_var,
      Matrix.cons_val_zero, ← htoReal_eq, ← htoReal_eq, map_one, map_ofNat,
      hmul, hinv, hmul, hneg, hadd, hle, ← sub_eq_add_neg, ← div_eq_mul_inv, ← sq] at h'
    exact h'

/-- Constructs the transferred ordered-ring homomorphism `ℝ →+*o M` induced by the constant
symbols of `nonstandardRealLanguage`. -/
noncomputable def transferToRealHom (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K]
    [NonstandardRealExt K] {M : Type*} [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    [LinearOrder M] [Field M] [IsOrderedRing M]
    (hmul : ∀ x y : M, instM.funMap NonstandardRealFunc.mul ![x, y] = x * y)
    (hadd : ∀ x y : M, instM.funMap NonstandardRealFunc.add ![x, y] = x + y)
    (hle : ∀ x y : M, instM.RelMap NonstandardRealRel.le ![x, y] ↔ x ≤ y) :
    { f : ℝ →+*o M // ∀ r : ℝ,
      f r = instM.funMap (NonstandardRealConst.realConst r) Fin.elim0 } := by
  let toRealFun : ℝ → M := fun r ↦
    instM.funMap (NonstandardRealConst.realConst r : nonstandardRealLanguage.Functions 0) Fin.elim0
  have htoReal_mul : ∀ r s : ℝ, toRealFun (r * s) = toRealFun r * toRealFun s := fun r s ↦ by
    have h := transferEq3 e (tReal (r * s)) (tMul (tReal r) (tReal s)) fun _ _ _ ↦ by
      simp only [tReal_realize_K, tMul_realize_K]
      exact map_mul NonstandardRealExt.toReal r s
    have h' := h (0 : M) (0 : M) (0 : M)
    rw [tReal_realize_M (M := M), tMul_realize_M (M := M), tReal_realize_M (M := M),
      tReal_realize_M (M := M), hmul] at h'
    exact h'
  have htoReal_add : ∀ r s : ℝ, toRealFun (r + s) = toRealFun r + toRealFun s := fun r s ↦ by
    have h := transferEq3 e (tReal (r + s)) (tAdd (tReal r) (tReal s)) fun _ _ _ ↦ by
      simp only [tReal_realize_K, tAdd_realize_K]
      exact map_add NonstandardRealExt.toReal r s
    have h' := h (0 : M) (0 : M) (0 : M)
    rw [tReal_realize_M (M := M), tAdd_realize_M (M := M), tReal_realize_M (M := M),
      tReal_realize_M (M := M), hadd] at h'
    exact h'
  have htoReal_zero : toRealFun 0 = 0 := by
    have h0 := htoReal_add 0 0
    rw [zero_add] at h0
    exact add_right_cancel (h0.symm.trans (zero_add (toRealFun 0)).symm)
  have htoReal_one : toRealFun 1 = 1 := by
    have h1 := htoReal_mul 1 1
    rw [_root_.one_mul] at h1
    have hne : toRealFun 1 ≠ toRealFun 0 := by
      have h := transferNe3 e (tReal 1) (tReal 0) fun _ _ _ ↦ by
        simp only [tReal_realize_K, map_one, map_zero]
        exact one_ne_zero
      have h' := h (0 : M) (0 : M) (0 : M)
      rw [tReal_realize_M (M := M), tReal_realize_M (M := M)] at h'
      exact h'
    rw [htoReal_zero] at hne
    exact mul_left_cancel₀ hne (h1.symm.trans (mul_one _).symm)
  exact ⟨{
    toFun := toRealFun
    map_one' := htoReal_one
    map_mul' := htoReal_mul
    map_zero' := htoReal_zero
    map_add' := htoReal_add
    monotone' := fun r s hrs ↦ by
      have h := transferLe3 e (tReal r) (tReal s) fun _ _ _ ↦ by
        simp only [tReal_realize_K]
        exact NonstandardRealExt.toReal.monotone' hrs
      have h' := h (0 : M) (0 : M) (0 : M)
      rw [tReal_realize_M (M := M), tReal_realize_M (M := M), hle] at h'
      exact h' }, fun _ ↦ rfl⟩

end AnalyticTransferHelpers

section ElementaryTransfer

attribute [local instance] nonstandardRealStructure

/-- Given any `Type*` $M$ equipped with a `nonstandardRealLanguage.Structure M` and an elementary
embedding $e : K \hookrightarrow_e[\mathcal{L}] M$, transfers the `NonstandardRealExt` structure
from $K$ onto $M$ compatible with the transferred ordered-field operations. -/
@[instance_reducible]
noncomputable def mkTransferredNonstandardRealExt {K M : Type*}
    [LinearOrder K] [Field K] [IsOrderedRing K] [NonstandardRealExt K]
    [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M)
    [LinearOrder M] [Field M] [IsOrderedRing M]
    (hadd : ∀ x y : M, instM.funMap NonstandardRealFunc.add ![x, y] = x + y)
    (hmul : ∀ x y : M, instM.funMap NonstandardRealFunc.mul ![x, y] = x * y)
    (hneg : ∀ x : M, instM.funMap NonstandardRealFunc.neg ![x] = -x)
    (hinv : ∀ x : M, instM.funMap NonstandardRealFunc.inv ![x] = x⁻¹)
    (hle : ∀ x y : M, instM.RelMap NonstandardRealRel.le ![x, y] ↔ x ≤ y)
    (hlt : ∀ x y : M, instM.RelMap NonstandardRealRel.lt ![x, y] ↔ x < y) :
    NonstandardRealExt M := by
  obtain ⟨toRealHom, htoReal_eq⟩ := transferToRealHom K e hmul hadd hle
  have htoReal_zero : instM.funMap (NonstandardRealConst.realConst 0) Fin.elim0 = 0 :=
    (htoReal_eq 0).symm.trans (map_zero toRealHom)
  have htoReal_one : instM.funMap (NonstandardRealConst.realConst 1) Fin.elim0 = 1 :=
    (htoReal_eq 1).symm.trans (map_one toRealHom)
  have htoReal_four : instM.funMap (NonstandardRealConst.realConst 4) Fin.elim0 = 4 :=
    (htoReal_eq 4).symm.trans (map_ofNat toRealHom 4)
  have hcos := transferStarCosHelpers K e inferInstance inferInstance
    (fun x y ↦ (hle x y).symm) (fun x y ↦ (hlt x y).symm) htoReal_zero htoReal_one
  have hlog := transferStarLogHelpers K e hadd hmul hneg hinv hlt htoReal_zero
  have hexp := transferStarExpHelpers K e hlt htoReal_zero htoReal_one
  have hexpMore := transferStarExpMoreHelpers K e hadd hmul hneg hinv hlt htoReal_zero
  have hreal := transferToRealHelpers K e
  have hcosLip := transferStarCosLipHelpers K e hadd hneg hle
  have hcosBnd := transferStarCosBoundHelpers K e hadd hmul hneg hinv hle
    htoReal_zero htoReal_one htoReal_four
  have htrig1 := transferStarTrigHelpers₁ K e hadd hmul hneg hinv toRealHom htoReal_eq
  have htrig2 := transferStarTrigHelpers₂ K e hadd hmul hneg hinv hle toRealHom htoReal_eq
  exact
    { toReal := toRealHom
      starExp := fun x ↦ instM.funMap NonstandardRealFunc.starExp ![x]
      starLog := fun x ↦ instM.funMap NonstandardRealFunc.starLog ![x]
      starCos := fun x ↦ instM.funMap NonstandardRealFunc.starCos ![x]
      starCosh := fun x ↦ instM.funMap NonstandardRealFunc.starCosh ![x]
      starSinh := fun x ↦ instM.funMap NonstandardRealFunc.starSinh ![x]
      starExp_toReal := fun r ↦ by rw [htoReal_eq, htoReal_eq]; exact hreal.1 r
      starLog_toReal := fun r ↦ by rw [htoReal_eq, htoReal_eq]; exact hreal.2.1 r
      starCos_toReal := fun r ↦ by rw [htoReal_eq, htoReal_eq]; exact hreal.2.2 r
      starExp_pos := hexpMore.1
      starExp_add := hexpMore.2.1
      starExp_neg := hexpMore.2.2
      starExp_zero := htoReal_zero ▸ hexp.1
      starExp_strictMono := hexp.2.1
      starLog_starExp := hexp.2.2.1
      starExp_starLog := hexp.2.2.2
      starLog_mul := hlog.1
      starLog_inv := hlog.2.1
      starLog_one := htoReal_one ▸ hlog.2.2
      starLog_le_starLog := hcos.1
      starCos_zero := htoReal_zero ▸ hcos.2.1
      starCos_le_one := hcos.2.2
      neg_one_le_starCos := hcosBnd.2
      starCos_neg := hcosLip.1
      starCos_sub_starCos_le := hcosLip.2
      one_sub_sq_div_two_le_starCos := htrig2.2
      quarter_sq_le_one_sub_starCos := hcosBnd.1
      starCos_sub_two_pi_mul_int := htrig1.1
      starCosh_eq := htrig1.2
      starSinh_eq := htrig2.1 }

/-- Transfers the `LinearOrder`, `Field`, `IsOrderedRing`, and `NonstandardRealExt` structures
from $K$ onto any elementary $\mathcal{L}$-extension $M$ (`e : K ↪ₑ[nonstandardRealLanguage] M`).
-/
noncomputable def nonstandardRealExtDataOfElementaryEmbedding {K M : Type*}
    [LinearOrder K] [Field K] [IsOrderedRing K] [NonstandardRealExt K]
    [instM : nonstandardRealLanguage.Structure M]
    (e : K ↪ₑ[nonstandardRealLanguage] M) :
    Σ' (_ : LinearOrder M) (_ : Field M) (_ : IsOrderedRing M), NonstandardRealExt M :=
  let data := transferOrderedField K e
  ⟨data.instLinearOrder, data.instField, data.instIsOrderedRing,
    @mkTransferredNonstandardRealExt K M _ _ _ _ instM e
      data.instLinearOrder data.instField data.instIsOrderedRing
      data.add_eq data.mul_eq data.neg_eq data.inv_eq
      data.le_iff data.lt_iff⟩

end ElementaryTransfer

end Papers.arxiv_2604_13089
