module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia
   Wang, Aitao Zhang, "Disjoint unions and fixed-parameter algorithms for chromatic villainy",
   arXiv:2610.13556, https://arxiv.org/abs/2610.13556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13556.OrdinaryRepetitionGrowth
public import Papers.arxiv_2610_13556.WeakStabilization
public import Papers.arxiv_2610_13556.Presburger

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eventual Recurrence of Ordinary Repetition and Slope-Gap Dichotomy

Formalization of **Theorem 4.9(c)** (, lines 1162–1166 and
1232–1256) and **Corollary 4.10** (, lines 1262–1280) of Jiang,
Jiang, Li, Wang, and Zhang (`arXiv:2610.13556`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_13556.ordinary_repetition_eventual_recurrence`: **Theorem 4.9(c)**
  establishing effective eventual recurrence $B((m+h)G) = B(mG) + a$ for all $m \ge M$ with
  $a = h\Lambda(G)$ via Presburger definability and quantifier elimination.
- `Papers.arxiv_2610_13556.ordinary_sub_weakVillainy_repGraph_linear_gap`,
  `Papers.arxiv_2610_13556.ordinary_sub_weakVillainy_repGraph_bdd_iff`,
  `Papers.arxiv_2610_13556.ordinary_sub_weakVillainy_repGraph_eventually_periodic_of_eq`,
  `Papers.arxiv_2610_13556.tendsto_ordinary_sub_weakVillainy_repGraph_atTop_of_ne`,
  `Papers.arxiv_2610_13556.decidable_ordinaryRepSlope_eq_fixingNumber`: **Corollary 4.10**
  characterizing the gap $B(mG) - B_{\mathrm w}(mG) = m(\Lambda(G) - F_k(G)) + O_G(1)$, boundedness
  and eventual periodicity when $\Lambda(G) = F_k(G)$, linear divergence to $+\infty$ otherwise,
  and decidability of $\Lambda(G) = F_k(G)$.

## Source correspondence

- `chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`):
  -  (**Theorem 4.9(c)**):
    `ordinary_repetition_eventual_recurrence`.
  -  (**Corollary 4.10**):
    `ordinary_sub_weakVillainy_repGraph_linear_gap`,
    `ordinary_sub_weakVillainy_repGraph_bdd_iff`,
    `ordinary_sub_weakVillainy_repGraph_eventually_periodic_of_eq`,
    `tendsto_ordinary_sub_weakVillainy_repGraph_atTop_of_ne`,
    `decidable_ordinaryRepSlope_eq_fixingNumber`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13556

open SimpleGraph Finset

private lemma intRepairCost_def' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (x : (V → Fin k) → ℕ) :
    intRepairCost G k x = sInf (intRepairSet G k x) := rfl

private lemma colorable_chromaticNumber_toNat' {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.Colorable G.chromaticNumber.toNat :=
  have := Fintype.ofFinite V
  colorable_of_chromaticNumber_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card)

/-! ### Vector quantifiers and Presburger definability of $B(mG)$ -/

section PresburgerRecurrence

private def existsVec {k : ℕ} : (n : ℕ) → PresburgerFormula (k + n) → PresburgerFormula k
  | 0, φ => φ
  | n + 1, φ => existsVec n (PresburgerFormula.existsVar φ)

private def forallVec {k : ℕ} : (n : ℕ) → PresburgerFormula (k + n) → PresburgerFormula k
  | 0, φ => φ
  | n + 1, φ => forallVec n (PresburgerFormula.forallVar φ)

private def padEnv {k n : ℕ} (u : Fin n → ℤ) (env : Fin k → ℤ) : Fin (k + n) → ℤ :=
  fun i ↦ if h : i.1 < n then u ⟨i.1, h⟩ else env ⟨i.1 - n, by omega⟩

private lemma padEnv_cons {k n : ℕ} (x : ℤ) (u : Fin n → ℤ) (env : Fin k → ℤ) :
    padEnv (Fin.cons x u) env = Fin.cons x (padEnv u env) := by
  ext i; cases i using Fin.cases with
  | zero => simp [padEnv]
  | succ j =>
    simp only [padEnv, Fin.val_succ, Fin.cons_succ]
    by_cases h1 : j.1 < n
    · have h1' : j.1 + 1 < n + 1 := by omega
      simp [h1, h1']; rfl
    · have h1' : ¬ j.1 + 1 < n + 1 := by omega
      simp [h1, h1']

private lemma padEnv_add_lt {k n : ℕ} (u : Fin n → ℤ) (env : Fin k → ℤ)
    (idx : Fin (k + n)) (h : idx.1 < n) :
    padEnv u env idx = u ⟨idx.1, h⟩ := by
  simp [padEnv, h]

private lemma padEnv_add_ge {k n : ℕ} (u : Fin n → ℤ) (env : Fin k → ℤ)
    (idx : Fin (k + n)) (h : ¬ idx.1 < n) :
    padEnv u env idx = env ⟨idx.1 - n, by omega⟩ := by
  simp [padEnv, h]

private lemma padEnv_eq_cons_tail {k n : ℕ} (u' : Fin (n + 1) → ℤ) (env : Fin k → ℤ) :
    padEnv u' env = Fin.cons (u' 0) (padEnv (Fin.tail u') env) := by
  rw [← padEnv_cons, Fin.cons_self_tail]

private lemma eval_existsVec {k : ℕ} :
    ∀ (n : ℕ) (φ : PresburgerFormula (k + n)) (env : Fin k → ℤ),
    PresburgerFormula.eval (existsVec n φ) env ↔
      ∃ u : Fin n → ℤ, PresburgerFormula.eval φ (padEnv u env)
  | 0, φ, env => by
    have hpad : ∀ u : Fin 0 → ℤ, padEnv u env = env := fun u ↦ funext fun i ↦ by
      dsimp [padEnv]
    simp [existsVec, hpad]
  | n + 1, φ, env => by
    simp only [existsVec]
    rw [eval_existsVec n (PresburgerFormula.existsVar φ) env]
    constructor
    · rintro ⟨u, x, hx⟩
      exact ⟨Fin.cons x u, by rwa [padEnv_cons]⟩
    · rintro ⟨u', hu'⟩
      rw [padEnv_eq_cons_tail] at hu'
      exact ⟨Fin.tail u', u' 0, hu'⟩

private lemma eval_forallVec {k : ℕ} :
    ∀ (n : ℕ) (φ : PresburgerFormula (k + n)) (env : Fin k → ℤ),
    PresburgerFormula.eval (forallVec n φ) env ↔
      ∀ u : Fin n → ℤ, PresburgerFormula.eval φ (padEnv u env)
  | 0, φ, env => by
    have hpad : ∀ u : Fin 0 → ℤ, padEnv u env = env := fun u ↦ funext fun i ↦ by
      dsimp [padEnv]
    simp [forallVec, hpad]
  | n + 1, φ, env => by
    simp only [forallVec]
    rw [eval_forallVec n (PresburgerFormula.forallVar φ) env]
    constructor
    · intro hall u'
      rw [padEnv_eq_cons_tail]
      exact hall (Fin.tail u') (u' 0)
    · intro hall u x
      rw [← padEnv_cons]
      exact hall (Fin.cons x u)

private lemma exists_presburger_villainy_le {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ φ : PresburgerFormula 2, ∀ (t : ℤ) (m : ℕ), 1 ≤ m →
      (PresburgerFormula.eval φ ![t, (m : ℤ)] ↔ t ≤ (villainy (repGraph m G) : ℤ)) := by
  classical
  let k := G.chromaticNumber.toNat
  have hcol : G.Colorable k := colorable_chromaticNumber_toNat' G
  let W_ty := V → Fin k
  let WP_ty := (V → Fin k) × G.Coloring (Fin k)
  let nW := Fintype.card W_ty
  let nWP := Fintype.card WP_ty
  let eW : Fin nW ≃ W_ty := (Fintype.equivFin W_ty).symm
  let eWP : Fin nWP ≃ WP_ty := (Fintype.equivFin WP_ty).symm
  let A := transportMatrix G k
  let cVec := transportCost G k
  let zAtom : Fin nWP → PresburgerFormula (2 + nW + nWP) := fun j ↦
    PresburgerFormula.leAtom (Pi.single ⟨j.1, by omega⟩ (-1)) 0
  let rowAtom : Fin nW → PresburgerFormula (2 + nW + nWP) := fun i ↦
    PresburgerFormula.eqAtom
      (fun idx : Fin (2 + nW + nWP) ↦
        if h1 : idx.1 < nWP then A (.inl (eW i)) (eWP ⟨idx.1, h1⟩)
        else if idx.1 = nWP + i.1 then -1 else 0) 0
  let colAtom : Fin k → PresburgerFormula (2 + nW + nWP) := fun col ↦
    PresburgerFormula.eqAtom
      (fun idx : Fin (2 + nW + nWP) ↦
        if h1 : idx.1 < nWP then A (.inr col) (eWP ⟨idx.1, h1⟩) else 0) 0
  let zNonneg : List (PresburgerFormula (2 + nW + nWP)) := (List.finRange nWP).map zAtom
  let rowEqs : List (PresburgerFormula (2 + nW + nWP)) := (List.finRange nW).map rowAtom
  let colEqs : List (PresburgerFormula (2 + nW + nWP)) := (List.finRange k).map colAtom
  let isValidZ : PresburgerFormula (2 + nW + nWP) :=
    PresburgerFormula.conjList (zNonneg ++ rowEqs ++ colEqs)
  have heval_isValidZ : ∀ (zVec : Fin nWP → ℤ) (xVec : Fin nW → ℤ) (t mZ : ℤ),
      PresburgerFormula.eval isValidZ (padEnv zVec (padEnv xVec ![t, mZ])) ↔
        (∀ j, 0 ≤ zVec j) ∧
        (∀ w : W_ty, ∑ y : G.Coloring (Fin k), zVec (eWP.symm (w, y)) = xVec (eW.symm w)) ∧
        (∀ col : Fin k, ∑ wy : WP_ty, zVec (eWP.symm wy) *
          ((profile (wy.2 : V → Fin k) col : ℤ) - (profile wy.1 col : ℤ)) = 0) := by
    intro zVec xVec t mZ
    simp only [isValidZ, zNonneg, rowEqs, colEqs, PresburgerFormula.eval_conjList,
      List.mem_append, List.mem_map, List.mem_finRange, true_and]
    have hz_iff : (∀ ψ, (∃ j : Fin nWP, zAtom j = ψ) →
        PresburgerFormula.eval ψ (padEnv zVec (padEnv xVec ![t, mZ]))) ↔
        ∀ j : Fin nWP, 0 ≤ zVec j := by
      constructor
      · intro h j
        have hj := h (zAtom j) ⟨j, rfl⟩
        simp only [zAtom, PresburgerFormula.eval_leAtom, Pi.single_apply, ite_mul, neg_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, padEnv, j.2,
          ↓reduceDIte] at hj
        dsimp at hj; omega
      · intro h ψ ⟨j, hj⟩; subst hj
        simp only [zAtom, PresburgerFormula.eval_leAtom, Pi.single_apply, ite_mul, neg_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, padEnv, j.2,
          ↓reduceDIte]
        have := h j; dsimp; omega
    have hrow_iff : (∀ ψ, (∃ i : Fin nW, rowAtom i = ψ) →
        PresburgerFormula.eval ψ (padEnv zVec (padEnv xVec ![t, mZ]))) ↔
        ∀ w : W_ty, ∑ y : G.Coloring (Fin k), zVec (eWP.symm (w, y)) = xVec (eW.symm w) := by
      have hsum_i : ∀ i : Fin nW,
          (∑ idx : Fin (2 + nW + nWP),
            (if h1 : idx.1 < nWP then A (.inl (eW i)) (eWP ⟨idx.1, h1⟩)
             else if idx.1 = nWP + i.1 then -1 else 0) *
            padEnv zVec (padEnv xVec ![t, mZ]) idx) =
          (∑ y : G.Coloring (Fin k), zVec (eWP.symm (eW i, y))) - xVec i := by
        intro i
        let fR : Fin (2 + nW + nWP) → ℤ := fun idx ↦
          (if h1 : idx.1 < nWP then A (.inl (eW i)) (eWP ⟨idx.1, h1⟩)
           else if idx.1 = nWP + i.1 then -1 else 0) * padEnv zVec (padEnv xVec ![t, mZ]) idx
        rw [← Equiv.sum_comp (finCongr (by omega : nWP + (2 + nW) = 2 + nW + nWP)) fR,
          Fin.sum_univ_add]
        have hleft : (∑ j : Fin nWP,
            fR (finCongr (by omega : nWP + (2 + nW) = 2 + nW + nWP) (Fin.castAdd (2 + nW) j))) =
            ∑ y : G.Coloring (Fin k), zVec (eWP.symm (eW i, y)) := by
          have hs1 : (∑ j : Fin nWP,
              fR (finCongr (by omega : nWP + (2 + nW) = 2 + nW + nWP) (Fin.castAdd (2 + nW) j))) =
              ∑ j : Fin nWP, A (.inl (eW i)) (eWP j) * zVec j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [fR, padEnv, j.2]
          rw [hs1, Fintype.sum_equiv eWP _ (fun wy ↦ A (.inl (eW i)) wy * zVec (eWP.symm wy))
            fun j ↦ by simp]
          rw [Fintype.sum_prod_type_right]
          have hswap : (∑ y : G.Coloring (Fin k), ∑ w : W_ty,
              A (.inl (eW i)) (w, y) * zVec (eWP.symm (w, y))) =
              ∑ y : G.Coloring (Fin k), zVec (eWP.symm (eW i, y)) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_eq_single (eW i) (fun w _ hw ↦ by
              have hA : A (.inl (eW i)) (w, y) = 0 := by simp [A, hw]
              rw [hA, zero_mul])
              (fun h ↦ False.elim (h (mem_univ _)))]
            have hA : A (.inl (eW i)) (eW i, y) = 1 := by simp [A]
            rw [hA, one_mul]
          exact hswap
        have hright : (∑ r : Fin (2 + nW),
            fR (finCongr (by omega : nWP + (2 + nW) = 2 + nW + nWP) (Fin.natAdd nWP r))) =
            -xVec i := by
          let gR : Fin (2 + nW) → ℤ := fun r ↦
            fR (finCongr (by omega : nWP + (2 + nW) = 2 + nW + nWP) (Fin.natAdd nWP r))
          rw [← Equiv.sum_comp (finCongr (by omega : nW + 2 = 2 + nW)) gR, Fin.sum_univ_add]
          have hrl : (∑ u : Fin nW,
              gR (finCongr (by omega : nW + 2 = 2 + nW) (Fin.castAdd 2 u))) = -xVec i := by
            rw [Finset.sum_eq_single i (fun u _ hu ↦ by
              have hu_ne : u.1 ≠ i.1 := fun h ↦ hu (Fin.ext h)
              let idx := finCongr (by omega : nWP + (2 + nW) = 2 + nW + nWP)
                (Fin.natAdd nWP (finCongr (by omega : nW + 2 = 2 + nW) (Fin.castAdd 2 u)))
              have hidx : idx.1 = nWP + u.1 := by dsimp [idx]
              change fR idx = 0
              have h1 : ¬ idx.1 < nWP := by omega
              have h2 : idx.1 ≠ nWP + i.1 := by omega
              dsimp [fR]
              rw [dite_eq_right_iff.mpr fun h ↦ absurd h h1,
                ite_eq_right_iff.mpr fun h ↦ absurd h h2, zero_mul])
              (fun h ↦ False.elim (h (mem_univ _)))]
            let idx := finCongr (by omega : nWP + (2 + nW) = 2 + nW + nWP)
              (Fin.natAdd nWP (finCongr (by omega : nW + 2 = 2 + nW) (Fin.castAdd 2 i)))
            have hidx : idx.1 = nWP + i.1 := by dsimp [idx]
            change fR idx = -xVec i
            have h1 : ¬ idx.1 < nWP := by omega
            have h3 : (⟨idx.1 - nWP, by omega⟩ : Fin (2 + nW)).1 < nW := by dsimp; omega
            have hfin : (⟨(⟨idx.1 - nWP, by omega⟩ : Fin (2 + nW)).1, h3⟩ : Fin nW) = i := by
              apply Fin.ext; dsimp; omega
            dsimp [fR]
            rw [dite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_left_iff.mpr fun h ↦ absurd hidx h,
              padEnv_add_ge _ _ _ h1, padEnv_add_lt _ _ _ h3, hfin]
            ring
          have hrr : (∑ u : Fin 2,
              gR (finCongr (by omega : nW + 2 = 2 + nW) (Fin.natAdd nW u))) = 0 := by
            refine Finset.sum_eq_zero fun u _ ↦ ?_
            let idx := finCongr (by omega : nWP + (2 + nW) = 2 + nW + nWP)
              (Fin.natAdd nWP (finCongr (by omega : nW + 2 = 2 + nW) (Fin.natAdd nW u)))
            have hidx : idx.1 = nWP + nW + u.1 := by dsimp [idx]; omega
            change fR idx = 0
            have h1 : ¬ idx.1 < nWP := by omega
            have h2 : idx.1 ≠ nWP + i.1 := by omega
            dsimp [fR]
            rw [dite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_right_iff.mpr fun h ↦ absurd h h2, zero_mul]
          change (∑ u : Fin nW, gR (finCongr _ (Fin.castAdd 2 u))) +
            (∑ u : Fin 2, gR (finCongr _ (Fin.natAdd nW u))) = -xVec i
          rw [hrl, hrr, add_zero]
        change (∑ j : Fin nWP, fR (finCongr _ (Fin.castAdd (2 + nW) j))) +
          (∑ r : Fin (2 + nW), fR (finCongr _ (Fin.natAdd nWP r))) = _
        rw [hleft, hright]; ring
      constructor
      · intro h w
        have hi := h (rowAtom (eW.symm w)) ⟨eW.symm w, rfl⟩
        simp only [rowAtom, PresburgerFormula.eval_eqAtom] at hi
        rw [hsum_i, Equiv.apply_symm_apply] at hi
        omega
      · intro h ψ ⟨i, hi⟩; subst hi
        simp only [rowAtom, PresburgerFormula.eval_eqAtom]
        rw [hsum_i]
        have := h (eW i); rw [Equiv.symm_apply_apply] at this; omega
    have hcol_iff : (∀ ψ, (∃ col : Fin k, colAtom col = ψ) →
        PresburgerFormula.eval ψ (padEnv zVec (padEnv xVec ![t, mZ]))) ↔
        ∀ col : Fin k, ∑ wy : WP_ty, zVec (eWP.symm wy) *
          ((profile (wy.2 : V → Fin k) col : ℤ) - (profile wy.1 col : ℤ)) = 0 := by
      have hsum_c : ∀ col : Fin k,
          (∑ idx : Fin (2 + nW + nWP),
            (if h1 : idx.1 < nWP then A (.inr col) (eWP ⟨idx.1, h1⟩) else 0) *
            padEnv zVec (padEnv xVec ![t, mZ]) idx) =
          ∑ wy : WP_ty, zVec (eWP.symm wy) *
            ((profile (wy.2 : V → Fin k) col : ℤ) - (profile wy.1 col : ℤ)) := by
        intro col
        let fC : Fin (2 + nW + nWP) → ℤ := fun idx ↦
          (if h1 : idx.1 < nWP then A (.inr col) (eWP ⟨idx.1, h1⟩) else 0) *
            padEnv zVec (padEnv xVec ![t, mZ]) idx
        rw [← Equiv.sum_comp (finCongr (by omega : nWP + (2 + nW) = 2 + nW + nWP)) fC,
          Fin.sum_univ_add]
        have hleft : (∑ j : Fin nWP,
            fC (finCongr (by omega : nWP + (2 + nW) = 2 + nW + nWP) (Fin.castAdd (2 + nW) j))) =
            ∑ wy : WP_ty, zVec (eWP.symm wy) *
              ((profile (wy.2 : V → Fin k) col : ℤ) - (profile wy.1 col : ℤ)) := by
          have hs1 : (∑ j : Fin nWP,
              fC (finCongr (by omega : nWP + (2 + nW) = 2 + nW + nWP) (Fin.castAdd (2 + nW) j))) =
              ∑ j : Fin nWP, A (.inr col) (eWP j) * zVec j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [fC, padEnv, j.2]
          rw [hs1, Fintype.sum_equiv eWP _ (fun wy ↦ A (.inr col) wy * zVec (eWP.symm wy))
            fun j ↦ by simp]
          refine Finset.sum_congr rfl fun wy _ ↦ by simp [A, mul_comm]
        have hright : (∑ r : Fin (2 + nW),
            fC (finCongr (by omega : nWP + (2 + nW) = 2 + nW + nWP) (Fin.natAdd nWP r))) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by simp [fC]
        change (∑ j : Fin nWP, fC (finCongr _ (Fin.castAdd (2 + nW) j))) +
          (∑ r : Fin (2 + nW), fC (finCongr _ (Fin.natAdd nWP r))) = _
        rw [hleft, hright, add_zero]
      constructor
      · intro h col
        have hc := h (colAtom col) ⟨col, rfl⟩
        simp only [colAtom, PresburgerFormula.eval_eqAtom] at hc
        rw [hsum_c] at hc; exact hc
      · intro h ψ ⟨col, hc⟩; subst hc
        simp only [colAtom, PresburgerFormula.eval_eqAtom]
        rw [hsum_c]; exact h col
    constructor
    · intro h
      exact ⟨hz_iff.mp fun ψ hψ ↦ h ψ (Or.inl (Or.inl hψ)),
        hrow_iff.mp fun ψ hψ ↦ h ψ (Or.inl (Or.inr hψ)),
        hcol_iff.mp fun ψ hψ ↦ h ψ (Or.inr hψ)⟩
    · rintro ⟨hz, hr, hc⟩ ψ ((h1 | h2) | h3)
      · exact hz_iff.mpr hz ψ h1
      · exact hrow_iff.mpr hr ψ h2
      · exact hcol_iff.mpr hc ψ h3
  let costGeT : PresburgerFormula (2 + nW + nWP) :=
    PresburgerFormula.leAtom
      (fun idx : Fin (2 + nW + nWP) ↦
        if h1 : idx.1 < nWP then -cVec (eWP ⟨idx.1, h1⟩)
        else if idx.1 = nWP + nW then 1 else 0) 0
  have heval_costGeT : ∀ (zVec : Fin nWP → ℤ) (xVec : Fin nW → ℤ) (t mZ : ℤ),
      PresburgerFormula.eval costGeT (padEnv zVec (padEnv xVec ![t, mZ])) ↔
        t ≤ ∑ wy : WP_ty,
          (hammingDist wy.1 (wy.2 : V → Fin k) : ℤ) * zVec (eWP.symm wy) := by
    intro zVec xVec t mZ
    rw [PresburgerFormula.eval_leAtom]
    have hsum_cost : (∑ idx : Fin (2 + nW + nWP),
        (if h1 : idx.1 < nWP then -cVec (eWP ⟨idx.1, h1⟩)
         else if idx.1 = nWP + nW then 1 else 0) *
        padEnv zVec (padEnv xVec ![t, mZ]) idx) =
        t - ∑ wy : WP_ty, (hammingDist wy.1 (wy.2 : V → Fin k) : ℤ) * zVec (eWP.symm wy) := by
      let fT : Fin (2 + nW + nWP) → ℤ := fun idx ↦
        (if h1 : idx.1 < nWP then -cVec (eWP ⟨idx.1, h1⟩)
         else if idx.1 = nWP + nW then 1 else 0) * padEnv zVec (padEnv xVec ![t, mZ]) idx
      rw [← Equiv.sum_comp (finCongr (by omega : nWP + (2 + nW) = 2 + nW + nWP)) fT,
        Fin.sum_univ_add]
      have hleft : (∑ j : Fin nWP,
          fT (finCongr (by omega : nWP + (2 + nW) = 2 + nW + nWP) (Fin.castAdd (2 + nW) j))) =
          -(∑ wy : WP_ty, (hammingDist wy.1 (wy.2 : V → Fin k) : ℤ) * zVec (eWP.symm wy)) := by
        have hs1 : (∑ j : Fin nWP,
            fT (finCongr (by omega : nWP + (2 + nW) = 2 + nW + nWP) (Fin.castAdd (2 + nW) j))) =
            ∑ j : Fin nWP, -(cVec (eWP j) * zVec j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [fT, padEnv, j.2]
        rw [hs1, Finset.sum_neg_distrib,
          Fintype.sum_equiv eWP _ (fun wy ↦ cVec wy * zVec (eWP.symm wy)) fun j ↦ by simp]
        rfl
      have hright : (∑ r : Fin (2 + nW),
          fT (finCongr (by omega : nWP + (2 + nW) = 2 + nW + nWP) (Fin.natAdd nWP r))) = t := by
        let gT : Fin (2 + nW) → ℤ := fun r ↦
          fT (finCongr (by omega : nWP + (2 + nW) = 2 + nW + nWP) (Fin.natAdd nWP r))
        rw [← Equiv.sum_comp (finCongr (by omega : nW + 2 = 2 + nW)) gT, Fin.sum_univ_add]
        have hrl : (∑ u : Fin nW,
            gT (finCongr (by omega : nW + 2 = 2 + nW) (Fin.castAdd 2 u))) = 0 :=
          Finset.sum_eq_zero fun u _ ↦ by
            let idx := finCongr (by omega : nWP + (2 + nW) = 2 + nW + nWP)
              (Fin.natAdd nWP (finCongr (by omega : nW + 2 = 2 + nW) (Fin.castAdd 2 u)))
            have hidx : idx.1 = nWP + u.1 := by dsimp [idx]
            change fT idx = 0
            dsimp [fT]
            by_cases h1 : idx.1 < nWP
            · exfalso; omega
            · rw [dite_eq_right_iff.mpr fun h ↦ absurd h h1]
              rw [ite_eq_right_iff.mpr fun h ↦ by omega, zero_mul]
        have hrr : (∑ u : Fin 2,
            gT (finCongr (by omega : nW + 2 = 2 + nW) (Fin.natAdd nW u))) = t := by
          rw [Fin.sum_univ_two]
          let i0 := finCongr (by omega : nWP + (2 + nW) = 2 + nW + nWP)
            (Fin.natAdd nWP (finCongr (by omega : nW + 2 = 2 + nW) (Fin.natAdd nW 0)))
          let i1 := finCongr (by omega : nWP + (2 + nW) = 2 + nW + nWP)
            (Fin.natAdd nWP (finCongr (by omega : nW + 2 = 2 + nW) (Fin.natAdd nW 1)))
          have hi0 : i0.1 = nWP + nW := by dsimp [i0]
          have hi1 : i1.1 = nWP + nW + 1 := by dsimp [i1]; omega
          have hf0 : fT i0 = t := by
            have h1 : ¬ i0.1 < nWP := by omega
            have h3 : ¬ (⟨i0.1 - nWP, by omega⟩ : Fin (2 + nW)).1 < nW := by dsimp; omega
            have hfin : (⟨(⟨i0.1 - nWP, by omega⟩ : Fin (2 + nW)).1 - nW, by omega⟩ : Fin 2) = 0 :=
              Fin.ext (by dsimp; omega)
            dsimp [fT]
            rw [dite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_left_iff.mpr fun h ↦ absurd hi0 h,
              padEnv_add_ge _ _ _ h1, padEnv_add_ge _ _ _ h3, hfin, one_mul]; rfl
          have hf1 : fT i1 = 0 := by
            dsimp [fT]
            rw [dite_eq_right_iff.mpr fun h ↦ by omega,
              ite_eq_right_iff.mpr fun h ↦ by omega, zero_mul]
          change fT i0 + fT i1 = t
          rw [hf0, hf1, add_zero]
        change (∑ u : Fin nW, gT (finCongr _ (Fin.castAdd 2 u))) +
          (∑ u : Fin 2, gT (finCongr _ (Fin.natAdd nW u))) = t
        rw [hrl, hrr, zero_add]
      change (∑ j : Fin nWP, fT (finCongr _ (Fin.castAdd (2 + nW) j))) +
        (∑ r : Fin (2 + nW), fT (finCongr _ (Fin.natAdd nWP r))) = _
      rw [hleft, hright]; ring
    rw [hsum_cost]; omega
  let xAtom : Fin nW → PresburgerFormula (2 + nW) := fun i ↦
    PresburgerFormula.leAtom (Pi.single ⟨i.1, by omega⟩ (-1)) 0
  let xNonneg : List (PresburgerFormula (2 + nW)) := (List.finRange nW).map xAtom
  let xSumEq : PresburgerFormula (2 + nW) :=
    PresburgerFormula.eqAtom
      (fun idx : Fin (2 + nW) ↦
        if idx.1 < nW then 1 else if idx.1 = nW + 1 then -1 else 0) 0
  let bodyX : PresburgerFormula (2 + nW) :=
    PresburgerFormula.conjList
      (xNonneg ++ [xSumEq, existsVec nWP isValidZ,
        forallVec nWP (PresburgerFormula.imp isValidZ costGeT)])
  refine ⟨existsVec nW bodyX, fun t m hm_pos ↦ ?_⟩
  rw [eval_existsVec]
  have heval_body : ∀ xVec : Fin nW → ℤ,
      PresburgerFormula.eval bodyX (padEnv xVec ![t, (m : ℤ)]) ↔
        (∀ i : Fin nW, 0 ≤ xVec i) ∧
        (∑ i : Fin nW, xVec i = (m : ℤ)) ∧
        intRepairFeasible G k (fun w ↦ (xVec (eW.symm w)).toNat) ∧
        ∀ z : WP_ty → ℕ, IsIntTransport G k (fun w ↦ (xVec (eW.symm w)).toNat) z →
          t ≤ ∑ wy : WP_ty, (hammingDist wy.1 (wy.2 : V → Fin k) : ℤ) * (z wy : ℤ) := by
    intro xVec
    simp only [bodyX, xNonneg, PresburgerFormula.eval_conjList, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map, List.mem_finRange, true_and]
    have hx_nn : (∀ ψ, (∃ i : Fin nW, xAtom i = ψ) →
        PresburgerFormula.eval ψ (padEnv xVec ![t, (m : ℤ)])) ↔
        ∀ i : Fin nW, 0 ≤ xVec i := by
      constructor
      · intro h i; have hi := h (xAtom i) ⟨i, rfl⟩
        simp only [xAtom, PresburgerFormula.eval_leAtom, Pi.single_apply, ite_mul, neg_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, padEnv, i.2,
          ↓reduceDIte] at hi
        dsimp at hi; omega
      · intro h ψ ⟨i, hi⟩; subst hi
        simp only [xAtom, PresburgerFormula.eval_leAtom, Pi.single_apply, ite_mul, neg_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, padEnv, i.2,
          ↓reduceDIte]
        have := h i; dsimp; omega
    have hx_sum : PresburgerFormula.eval xSumEq (padEnv xVec ![t, (m : ℤ)]) ↔
        ∑ i : Fin nW, xVec i = (m : ℤ) := by
      rw [PresburgerFormula.eval_eqAtom]
      let fSum : Fin (2 + nW) → ℤ := fun idx ↦
        (if idx.1 < nW then (1 : ℤ) else if idx.1 = nW + 1 then -1 else 0) *
          padEnv xVec ![t, (m : ℤ)] idx
      have hs : ∑ idx : Fin (2 + nW), fSum idx = (∑ i : Fin nW, xVec i) - (m : ℤ) := by
        rw [← Equiv.sum_comp (finCongr (by omega : nW + 2 = 2 + nW)) fSum, Fin.sum_univ_add,
          Fin.sum_univ_two]
        have hl : ∑ i : Fin nW,
            fSum (finCongr (by omega : nW + 2 = 2 + nW) (Fin.castAdd 2 i)) =
            ∑ i : Fin nW, xVec i :=
          Finset.sum_congr rfl fun i _ ↦ by simp [fSum, padEnv, i.2]
        have hr :
            fSum (finCongr (by omega : nW + 2 = 2 + nW) (Fin.natAdd nW 0)) +
            fSum (finCongr (by omega : nW + 2 = 2 + nW) (Fin.natAdd nW 1)) = -(m : ℤ) := by
          let j0 := finCongr (by omega : nW + 2 = 2 + nW) (Fin.natAdd nW 0)
          let j1 := finCongr (by omega : nW + 2 = 2 + nW) (Fin.natAdd nW 1)
          have hj0 : j0.1 = nW := by dsimp [j0]
          have hj1 : j1.1 = nW + 1 := by dsimp [j1]
          have hf0 : fSum j0 = 0 := by
            dsimp [fSum]
            rw [ite_eq_right_iff.mpr fun h ↦ by omega,
              ite_eq_right_iff.mpr fun h ↦ by omega, zero_mul]
          have hf1 : fSum j1 = -(m : ℤ) := by
            have h1 : ¬ j1.1 < nW := by omega
            have hfin : (⟨j1.1 - nW, by omega⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
            dsimp [fSum]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_left_iff.mpr fun h ↦ absurd hj1 h,
              padEnv_add_ge _ _ _ h1, hfin]
            change (-1) * (m : ℤ) = -(m : ℤ); ring
          change fSum j0 + fSum j1 = -(m : ℤ)
          rw [hf0, hf1, zero_add]
        change (∑ i : Fin nW, fSum (finCongr _ (Fin.castAdd 2 i))) +
          (fSum (finCongr _ (Fin.natAdd nW 0)) + fSum (finCongr _ (Fin.natAdd nW 1))) = _
        rw [hl, hr]; ring
      rw [hs]; omega
    constructor
    · intro h
      have hnn := hx_nn.mp fun ψ hψ ↦ h ψ (Or.inl hψ)
      have hsum := hx_sum.mp (h xSumEq (Or.inr (Or.inl rfl)))
      have hexZ := (eval_existsVec nWP isValidZ _).mp
        (h (existsVec nWP isValidZ) (Or.inr (Or.inr (Or.inl rfl))))
      have hallZ := (eval_forallVec nWP (PresburgerFormula.imp isValidZ costGeT) _).mp
        (h _ (Or.inr (Or.inr (Or.inr rfl))))
      obtain ⟨z₀Vec, hz₀⟩ := hexZ
      obtain ⟨hz₀_nn, hz₀_row, hz₀_col⟩ := (heval_isValidZ z₀Vec xVec t (m : ℤ)).mp hz₀
      have hfeas : intRepairFeasible G k (fun w ↦ (xVec (eW.symm w)).toNat) := by
        refine ⟨fun wy ↦ (z₀Vec (eWP.symm wy)).toNat, fun w ↦ ?_, fun col ↦ ?_⟩
        · refine Int.ofNat_inj.mp ?_; push_cast
          have hcast_z : ∀ y, ((z₀Vec (eWP.symm (w, y))).toNat : ℤ) = z₀Vec (eWP.symm (w, y)) :=
            fun y ↦ Int.toNat_of_nonneg (hz₀_nn _)
          simp only [hcast_z, hz₀_row w, Int.toNat_of_nonneg (hnn _)]
        · have hcast_z : ∀ wy, ((z₀Vec (eWP.symm wy)).toNat : ℤ) = z₀Vec (eWP.symm wy) :=
            fun wy ↦ Int.toNat_of_nonneg (hz₀_nn _)
          simp only [hcast_z]; exact hz₀_col col
      refine ⟨hnn, hsum, hfeas, fun z hz ↦ ?_⟩
      let zVec : Fin nWP → ℤ := fun j ↦ (z (eWP j) : ℤ)
      have hz_val : PresburgerFormula.eval isValidZ (padEnv zVec (padEnv xVec ![t, (m : ℤ)])) := by
        rw [heval_isValidZ]
        refine ⟨fun j ↦ Nat.cast_nonneg _, fun w ↦ ?_, fun col ↦ ?_⟩
        · simp only [zVec, Equiv.apply_symm_apply]
          exact (by exact_mod_cast hz.1 w :
            ∑ x, (z (w, x) : ℤ) = ((xVec (eW.symm w)).toNat : ℤ)).trans
            (Int.toNat_of_nonneg (hnn _))
        · simp only [zVec, Equiv.apply_symm_apply]; exact hz.2 col
      have hcost := (heval_costGeT zVec xVec t (m : ℤ)).mp
        ((PresburgerFormula.eval_imp isValidZ costGeT _).mp (hallZ zVec) hz_val)
      simpa [zVec] using hcost
    · rintro ⟨hnn, hsum, ⟨z₀, hz₀⟩, hall⟩ ψ (h1 | rfl | rfl | rfl)
      · exact hx_nn.mpr hnn ψ h1
      · exact hx_sum.mpr hsum
      · rw [eval_existsVec]
        refine ⟨fun j ↦ (z₀ (eWP j) : ℤ), (heval_isValidZ _ xVec t (m : ℤ)).mpr
          ⟨fun j ↦ Nat.cast_nonneg _, fun w ↦ ?_, fun col ↦ ?_⟩⟩
        · simp only [Equiv.apply_symm_apply]
          exact (by exact_mod_cast hz₀.1 w :
            ∑ x, (z₀ (w, x) : ℤ) = ((xVec (eW.symm w)).toNat : ℤ)).trans
            (Int.toNat_of_nonneg (hnn _))
        · simp only [Equiv.apply_symm_apply]; exact hz₀.2 col
      · rw [eval_forallVec]; intro zVec
        rw [PresburgerFormula.eval_imp, heval_isValidZ, heval_costGeT]
        rintro ⟨hz_nn, hz_row, hz_col⟩
        let z : WP_ty → ℕ := fun wy ↦ (zVec (eWP.symm wy)).toNat
        have hz_tr : IsIntTransport G k (fun w ↦ (xVec (eW.symm w)).toNat) z := by
          refine ⟨fun w ↦ Int.ofNat_inj.mp ?_, fun col ↦ ?_⟩
          · push_cast
            have hc : ∀ y, ((zVec (eWP.symm (w, y))).toNat : ℤ) = zVec (eWP.symm (w, y)) :=
              fun y ↦ Int.toNat_of_nonneg (hz_nn _)
            simp only [z, hc, hz_row w, Int.toNat_of_nonneg (hnn _)]
          · have hc : ∀ wy, ((zVec (eWP.symm wy)).toNat : ℤ) = zVec (eWP.symm wy) :=
              fun wy ↦ Int.toNat_of_nonneg (hz_nn _)
            simp only [z, hc]; exact hz_col col
        have hcost := hall z hz_tr
        have hc : ∀ wy, (z wy : ℤ) = zVec (eWP.symm wy) := fun wy ↦ Int.toNat_of_nonneg (hz_nn _)
        simpa [hc] using hcost
  simp only [heval_body]
  have : Nonempty (Fin m × V) := ⟨⟨⟨0, hm_pos⟩, Classical.arbitrary V⟩⟩
  have hchr_m : (repGraph m G).chromaticNumber.toNat = k :=
    congrArg ENat.toNat (chromaticNumber_repGraph hm_pos G)
  constructor
  · rintro ⟨xVec, hnn, hsum, hfeas, hall⟩
    let x : W_ty → ℕ := fun w ↦ (xVec (eW.symm w)).toNat
    have hxsum_nat : ∑ w : W_ty, x w = m := by
      refine Int.ofNat_inj.mp ?_; push_cast
      have hc : ∀ w, ((xVec (eW.symm w)).toNat : ℤ) = xVec (eW.symm w) :=
        fun w ↦ Int.toNat_of_nonneg (hnn _)
      simp only [x, hc]
      rw [Equiv.sum_comp eW.symm xVec]; exact hsum
    obtain ⟨zOpt, hzOpt, hOpt_eq⟩ :=
      Nat.sInf_mem (s := intRepairSet G k x) (let ⟨z, hz⟩ := hfeas; ⟨_, z, hz, rfl⟩)
    have ht_le_opt : t ≤ (intRepairCost G k x : ℤ) := by
      rw [intRepairCost_def', hOpt_eq]; exact_mod_cast hall zOpt hzOpt
    have hopt_le_vil : (intRepairCost G k x : ℤ) ≤ (villainy (repGraph m G) : ℤ) := by
      exact_mod_cast intRepairCost_le_villainy_repGraph hm_pos G rfl hxsum_nat hfeas
    exact ht_le_opt.trans hopt_le_vil
  · intro ht_le
    have hp_ne : (feasibleProfilesOf (repGraph m G) k).Nonempty :=
      (feasibleProfilesOf_nonempty_iff (repGraph m G) k).mpr (repGraph_colorable hcol)
    obtain ⟨p, hp_mem, hp_max⟩ :=
      Finset.exists_mem_eq_sup' hp_ne (repairRadiusOf (repGraph m G) k)
    obtain ⟨W₀, hW₀⟩ := wordClass_nonempty_of_mem_allProfiles
      (feasibleProfilesOf_subset_allProfiles (repGraph m G) k hp_mem)
    obtain ⟨W, hW_mem, hW_max⟩ :=
      Finset.exists_mem_eq_sup' ⟨W₀, hW₀⟩ (minProperDistWithProfile (repGraph m G) k p)
    have hWp : profile W = p := (mem_wordClass_iff (repGraph m G) k p W).mp hW_mem
    have hvil_eq : villainy (repGraph m G) = intRepairCost G k (wordCounts W) := by
      have hrr : repairRadiusOf (repGraph m G) k p =
          (wordClass (repGraph m G) k p).sup (minProperDistWithProfile (repGraph m G) k p) := rfl
      rw [villainy_eq_sup_of_chromaticNumber_toNat (repGraph m G) hchr_m,
        ← Finset.sup'_eq_sup hp_ne, hp_max, hrr,
        ← Finset.sup'_eq_sup ⟨W₀, hW₀⟩ (minProperDistWithProfile (repGraph m G) k p),
        hW_max, ← hWp]
      exact (minProperDistWithProfile_repGraph_eq_intRepairCost G W (hWp ▸ hp_mem)).2
    obtain ⟨hfeas_W, _⟩ :=
      minProperDistWithProfile_repGraph_eq_intRepairCost G W (hWp ▸ hp_mem)
    refine ⟨fun i ↦ (wordCounts W (eW i) : ℤ), fun _ ↦ Nat.cast_nonneg _, ?_, ?_, ?_⟩
    · rw [Equiv.sum_comp eW fun w ↦ (wordCounts W w : ℤ)]
      exact_mod_cast sum_wordCounts W
    · simpa [Equiv.symm_apply_apply] using hfeas_W
    · intro z hz
      have hz' : IsIntTransport G k (wordCounts W) z := by
        simpa [Equiv.symm_apply_apply] using hz
      let S : Set ℕ := {v : ℕ | ∃ z', IsIntTransport G k (wordCounts W) z' ∧
        v = ∑ wy, hammingDist wy.1 (wy.2 : V → Fin k) * z' wy}
      have hcost_le : (intRepairCost G k (wordCounts W) : ℤ) ≤
          ∑ wy, (hammingDist wy.1 (wy.2 : V → Fin k) : ℤ) * (z wy : ℤ) := by
        exact_mod_cast Nat.sInf_le (s := S) ⟨z, hz', rfl⟩
      rw [hvil_eq] at ht_le
      exact ht_le.trans hcost_le

/-- **Theorem 4.9(c) (eventual recurrence)**: for every finite graph `G`, there exist integers
$h \ge 1$, $a \ge 0$, and $M \ge 1$ such that $a = h\Lambda(G)$ and
$B((m+h)G) = B(mG) + a$ for all $m \ge M$. -/
theorem ordinary_repetition_eventual_recurrence {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ (h a M : ℕ), 1 ≤ h ∧ 1 ≤ M ∧
      (a : ℝ) = (h : ℝ) * ordinaryRepSlope G ∧
      ∀ m : ℕ, M ≤ m → villainy (repGraph (m + h) G) = villainy (repGraph m G) + a := by
  classical
  by_cases hV : IsEmpty V
  · refine ⟨1, 0, 1, le_rfl, le_rfl, ?_, fun m _ ↦ ?_⟩
    · simp [ordinaryRepSlope_eq_zero_of_isEmpty G]
    · have hv : ∀ n : ℕ, villainy (repGraph n G) = 0 := fun n ↦
        Nat.eq_zero_of_le_zero
          ((villainy_le_card (repGraph n G)).trans (by simp [Fintype.card_eq_zero]))
      rw [hv (m + 1), hv m]
  · have : Nonempty V := not_isEmpty_iff.mp hV
    obtain ⟨q, hq_eq⟩ := ordinaryRepSlope_rational G
    have hq_nn : 0 ≤ q :=
      Rat.cast_nonneg.mp (hq_eq.symm ▸ ordinaryRepSlope_nonneg G)
    let h₀ : ℕ := q.den
    let a₀ : ℕ := q.num.toNat
    have hh₀_pos : 1 ≤ h₀ := q.pos
    have ha₀_eq : (a₀ : ℝ) = (h₀ : ℝ) * ordinaryRepSlope G := by
      have hnum : (a₀ : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq_nn)
      have hq_mul : (a₀ : ℚ) = (h₀ : ℚ) * q := by
        rw [← Int.cast_natCast, hnum]
        conv_rhs => rw [← Rat.num_div_den q]
        have hden_ne : ((q.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        dsimp [h₀]; field_simp [hden_ne]
      rw [← hq_eq]; exact_mod_cast hq_mul
    obtain ⟨D, hD_nn, hgrowth⟩ := ordinary_repetition_linear_growth G
    let B_err : ℕ := Nat.ceil ((h₀ : ℝ) * D)
    have herr_mem : ∀ m : ℕ,
        (h₀ : ℤ) * (villainy (repGraph m G) : ℤ) - (a₀ : ℤ) * (m : ℤ) ∈
          Finset.Icc (-(B_err : ℤ)) (B_err : ℤ) := by
      intro m
      rw [Finset.mem_Icc]
      have h1 : (((h₀ : ℤ) * (villainy (repGraph m G) : ℤ) - (a₀ : ℤ) * (m : ℤ) : ℤ) : ℝ) =
          (h₀ : ℝ) * ((villainy (repGraph m G) : ℝ) - (m : ℝ) * ordinaryRepSlope G) := by
        push_cast; rw [ha₀_eq]; ring
      have habs : |(((h₀ : ℤ) * (villainy (repGraph m G) : ℤ) - (a₀ : ℤ) * (m : ℤ) : ℤ) : ℝ)| ≤
          (B_err : ℝ) := by
        rw [h1, abs_mul, abs_of_nonneg (Nat.cast_nonneg h₀)]
        exact (mul_le_mul_of_nonneg_left (hgrowth m) (Nat.cast_nonneg h₀)).trans
          (Nat.le_ceil _)
      have habsZ : |(h₀ : ℤ) * (villainy (repGraph m G) : ℤ) - (a₀ : ℤ) * (m : ℤ)| ≤
          (B_err : ℤ) := by
        exact_mod_cast habs
      exact abs_le.mp habsZ
    obtain ⟨P, hP⟩ := exists_presburger_villainy_le G
    let errFormula (e : ℤ) : PresburgerFormula 1 :=
      PresburgerFormula.existsVar (PresburgerFormula.existsVar
        (PresburgerFormula.conjList
          [ PresburgerFormula.eqAtom ![1, -1, 0] 1,
            PresburgerFormula.eqAtom ![0, (h₀ : ℤ), -(a₀ : ℤ)] e,
            PresburgerFormula.reindex ![1, 2] P,
            PresburgerFormula.not (PresburgerFormula.reindex ![0, 2] P) ]))
    have heval_err : ∀ (e : ℤ) (m : ℕ), 1 ≤ m →
        (PresburgerFormula.eval (errFormula e) (fun _ ↦ (m : ℤ)) ↔
          (h₀ : ℤ) * (villainy (repGraph m G) : ℤ) - (a₀ : ℤ) * (m : ℤ) = e) := by
      intro e m hm_pos
      simp only [errFormula, PresburgerFormula.eval_existsVar, PresburgerFormula.eval_conjList,
        List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨b, b₁, hhall⟩
        have h1 := hhall _ (Or.inl rfl)
        have h2 := hhall _ (Or.inr (Or.inl rfl))
        have h3 := hhall _ (Or.inr (Or.inr (Or.inl rfl)))
        have h4 := hhall _ (Or.inr (Or.inr (Or.inr rfl)))
        rw [PresburgerFormula.eval_eqAtom] at h1 h2
        let v : Fin 3 → ℤ := Fin.cons b₁ (Fin.cons b fun _ : Fin 1 ↦ (m : ℤ))
        have hv0 : v 0 = b₁ := rfl
        have hv1 : v 1 = b := rfl
        have hv2 : v 2 = (m : ℤ) := rfl
        have hs1 : (∑ i : Fin 3, ![1, (-1 : ℤ), 0] i * v i) = b₁ - b := by
          rw [Fin.sum_univ_three]
          change 1 * v 0 + (-1) * v 1 + 0 * v 2 = b₁ - b
          rw [hv0, hv1, hv2]; ring
        have hs2 : (∑ i : Fin 3, ![0, (h₀ : ℤ), -(a₀ : ℤ)] i * v i) =
            (h₀ : ℤ) * b - (a₀ : ℤ) * (m : ℤ) := by
          rw [Fin.sum_univ_three]
          change 0 * v 0 + (h₀ : ℤ) * v 1 + (-(a₀ : ℤ)) * v 2 =
            (h₀ : ℤ) * b - (a₀ : ℤ) * (m : ℤ)
          rw [hv0, hv1, hv2]; ring
        change ∑ i : Fin 3, ![1, (-1 : ℤ), 0] i * v i = 1 at h1
        change ∑ i : Fin 3, ![0, (h₀ : ℤ), -(a₀ : ℤ)] i * v i = e at h2
        rw [hs1] at h1; rw [hs2] at h2
        rw [PresburgerFormula.eval_reindex] at h3
        rw [PresburgerFormula.eval_not, PresburgerFormula.eval_reindex] at h4
        let f12 : Fin 2 → Fin 3 := ![1, 2]
        let f02 : Fin 2 → Fin 3 := ![0, 2]
        have hv3 : (fun i : Fin 2 ↦ v (f12 i)) = ![b, (m : ℤ)] := by
          ext i; fin_cases i
          · change v 1 = b; rfl
          · change v 2 = (m : ℤ); rfl
        have hv4 : (fun i : Fin 2 ↦ v (f02 i)) = ![b₁, (m : ℤ)] := by
          ext i; fin_cases i
          · change v 0 = b₁; rfl
          · change v 2 = (m : ℤ); rfl
        have h3' : PresburgerFormula.eval P ![b, (m : ℤ)] := by
          change PresburgerFormula.eval P (fun i ↦ v (f12 i)) at h3
          rwa [hv3] at h3
        have h4' : ¬ PresburgerFormula.eval P ![b₁, (m : ℤ)] := by
          change ¬ PresburgerFormula.eval P (fun i ↦ v (f02 i)) at h4
          rwa [hv4] at h4
        rw [hP b m hm_pos] at h3'
        rw [hP b₁ m hm_pos] at h4'
        have hb_eq : b = (villainy (repGraph m G) : ℤ) := by omega
        subst hb_eq; linarith
      · intro heq
        let b : ℤ := (villainy (repGraph m G) : ℤ)
        refine ⟨b, b + 1, ?_⟩
        let v : Fin 3 → ℤ := Fin.cons (b + 1) (Fin.cons b fun _ : Fin 1 ↦ (m : ℤ))
        let f12 : Fin 2 → Fin 3 := ![1, 2]
        let f02 : Fin 2 → Fin 3 := ![0, 2]
        have hv3 : (fun i : Fin 2 ↦ v (f12 i)) = ![b, (m : ℤ)] := by
          ext i; fin_cases i
          · change v 1 = b; rfl
          · change v 2 = (m : ℤ); rfl
        have hv4 : (fun i : Fin 2 ↦ v (f02 i)) = ![b + 1, (m : ℤ)] := by
          ext i; fin_cases i
          · change v 0 = b + 1; rfl
          · change v 2 = (m : ℤ); rfl
        rintro ψ (rfl | rfl | rfl | rfl)
        · rw [PresburgerFormula.eval_eqAtom, Fin.sum_univ_three]
          change ![1, (-1 : ℤ), 0] 0 * v 0 + ![1, (-1 : ℤ), 0] 1 * v 1 +
            ![1, (-1 : ℤ), 0] 2 * v 2 = 1
          change 1 * (b + 1) + (-1) * b + 0 * (m : ℤ) = 1; ring
        · rw [PresburgerFormula.eval_eqAtom, Fin.sum_univ_three]
          change ![0, (h₀ : ℤ), -(a₀ : ℤ)] 0 * v 0 + ![0, (h₀ : ℤ), -(a₀ : ℤ)] 1 * v 1 +
            ![0, (h₀ : ℤ), -(a₀ : ℤ)] 2 * v 2 = e
          change 0 * (b + 1) + (h₀ : ℤ) * b + (-(a₀ : ℤ)) * (m : ℤ) = e; linarith
        · rw [PresburgerFormula.eval_reindex]
          change PresburgerFormula.eval P (fun i ↦ v (f12 i))
          rw [hv3, hP b m hm_pos]
        · rw [PresburgerFormula.eval_not, PresburgerFormula.eval_reindex]
          change ¬ PresburgerFormula.eval P (fun i ↦ v (f02 i))
          rw [hv4, hP (b + 1) m hm_pos]; omega
    let E : Finset ℤ := Finset.Icc (-(B_err : ℤ)) (B_err : ℤ)
    have hex_per : ∀ e : ℤ, ∃ (he Me : ℕ), 1 ≤ he ∧ 1 ≤ Me ∧
        ∀ m : ℕ, Me ≤ m →
          (PresburgerFormula.eval (errFormula e) (fun _ ↦ (m + he : ℤ)) ↔
            PresburgerFormula.eval (errFormula e) (fun _ ↦ (m : ℤ))) := fun e ↦
      PresburgerFormula.exists_eventually_periodic_of_oneVar (errFormula e)
    choose he Me hhe_pos hMe_pos hper_e using hex_per
    let H_lcm : ℕ := E.lcm he
    have hHlcm_pos : 1 ≤ H_lcm := by
      refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      obtain ⟨e, he_mem, he0⟩ := (Finset.lcm_eq_zero_iff).mp h0
      exact (Nat.ne_of_gt (hhe_pos e)) he0
    let h : ℕ := h₀ * H_lcm
    let a : ℕ := a₀ * H_lcm
    let M : ℕ := max 1 (E.sup Me)
    have hh_pos : 1 ≤ h := Nat.mul_pos hh₀_pos hHlcm_pos
    have hM_pos : 1 ≤ M := le_max_left 1 _
    have ha_eq : (a : ℝ) = (h : ℝ) * ordinaryRepSlope G := by
      dsimp [a, h]; push_cast; rw [ha₀_eq]; ring
    refine ⟨h, a, M, hh_pos, hM_pos, ha_eq, fun m hm ↦ ?_⟩
    let e₀ : ℤ := (h₀ : ℤ) * (villainy (repGraph m G) : ℤ) - (a₀ : ℤ) * (m : ℤ)
    have he₀_mem : e₀ ∈ E := herr_mem m
    have hMe₀_le : Me e₀ ≤ m := le_trans (le_trans (Finset.le_sup he₀_mem) (le_max_right 1 _)) hm
    have hhe₀_dvd : he e₀ ∣ h := dvd_mul_of_dvd_right (Finset.dvd_lcm he₀_mem) h₀
    obtain ⟨q_step, hq_step⟩ := hhe₀_dvd
    have hper_step : ∀ s : ℕ,
        PresburgerFormula.eval (errFormula e₀) (fun _ ↦ ((m + s * he e₀ : ℕ) : ℤ)) ↔
          PresburgerFormula.eval (errFormula e₀) (fun _ ↦ (m : ℤ)) := by
      intro s; induction s with
      | zero => simp
      | succ s ih =>
        have hrew : ((m + (s + 1) * he e₀ : ℕ) : ℤ) =
            ((m + s * he e₀ : ℕ) : ℤ) + (he e₀ : ℤ) := by push_cast; ring
        rw [hrew, hper_e e₀ (m + s * he e₀) (by omega), ih]
    have hlhs_eval : PresburgerFormula.eval (errFormula e₀) (fun _ ↦ ((m + h : ℕ) : ℤ)) := by
      rw [hq_step, mul_comm (he e₀) q_step, hper_step q_step,
        heval_err e₀ m (le_trans hM_pos hm)]
    have heq_mh := (heval_err e₀ (m + h) (by omega)).mp hlhs_eval
    have ha_mul : (a₀ : ℤ) * (h : ℤ) = (h₀ : ℤ) * (a : ℤ) := by
      dsimp [a, h]; ring
    have hmul_eq : (h₀ : ℤ) * (villainy (repGraph (m + h) G) : ℤ) =
        (h₀ : ℤ) * ((villainy (repGraph m G) : ℤ) + (a : ℤ)) := by
      push_cast at heq_mh; dsimp [e₀] at heq_mh; linarith
    exact Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_left (by omega) hmul_eq)

end PresburgerRecurrence

/-! ### Slope gap between ordinary and weak repetition (Corollary 4.10) -/

section SlopeGap

/-- **Corollary 4.10 (linear slope gap)**: for every finite graph `G` with
$k = \chi(G)$, $B(mG) - B_{\mathrm w}(mG) = m(\Lambda(G) - F_k(G)) + O_G(1)$. -/
theorem ordinary_sub_weakVillainy_repGraph_linear_gap {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    let k := G.chromaticNumber.toNat
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      |((villainy (repGraph m G) : ℝ) - (weakVillainy (repGraph m G) : ℝ)) -
        (m : ℝ) * (ordinaryRepSlope G - (fixingNumber G k : ℝ))| ≤ C := by
  intro k
  by_cases hV : IsEmpty V
  · obtain ⟨D, hD_nn, hgrowth⟩ := ordinary_repetition_linear_growth G
    refine ⟨D, hD_nn, fun m ↦ ?_⟩
    have hw0 : weakVillainy (repGraph m G) = 0 :=
      Nat.eq_zero_of_le_zero ((weakVillainy_le_villainy _).trans
        ((villainy_le_card (repGraph m G)).trans (by simp [Fintype.card_eq_zero])))
    have hF0 : fixingNumber G k = 0 :=
      Nat.eq_zero_of_le_zero ((fixingNumber_le_card G _).trans (by simp [Fintype.card_eq_zero]))
    rw [hw0, hF0]; simpa using hgrowth m
  · have : Nonempty V := not_isEmpty_iff.mp hV
    have hcol : G.Colorable k := colorable_chromaticNumber_toNat' G
    have hk_pos : 1 ≤ k := by
      by_contra hlt; have hk0 : k = 0 := by omega
      rw [hk0] at hcol; obtain ⟨y⟩ := hcol; exact Fin.elim0 (y (Classical.arbitrary V))
    obtain ⟨D, hD_nn, hgrowth⟩ := ordinary_repetition_linear_growth G
    let C : ℝ := D + (k : ℝ) * (fixingNumber G k : ℝ)
    refine ⟨C, add_nonneg hD_nn (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _)), fun m ↦ ?_⟩
    by_cases hm0 : m = 0
    · subst hm0
      have hv0 : villainy (repGraph 0 G) = 0 :=
        Nat.eq_zero_of_le_zero ((villainy_le_card (repGraph 0 G)).trans (by simp))
      have hw0 : weakVillainy (repGraph 0 G) = 0 :=
        Nat.eq_zero_of_le_zero ((weakVillainy_le_villainy (repGraph 0 G)).trans (by rw [hv0]))
      rw [hv0, hw0]; simp only [Nat.cast_zero, sub_self, zero_mul, abs_zero]
      exact add_nonneg hD_nn (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _))
    · have hm_pos : 1 ≤ m := by omega
      have : Nonempty (Fin m × V) := ⟨⟨⟨0, hm_pos⟩, Classical.arbitrary V⟩⟩
      have hw_eq : weakVillainy (repGraph m G) = paletteWeakVillainy (repGraph m G) k := by
        have := (paletteWeakVillainy_chromaticNumber (repGraph m G)).symm
        rwa [chromaticNumber_repGraph hm_pos G] at this
      have hqr : (m / k) * k + (m % k) = m := Nat.div_add_mod' m k
      obtain ⟨hlow_w, hup_w⟩ := paletteWeakVillainy_repGraph_bounds
        (q := m / k) (r := m % k) hk_pos (Nat.mod_lt m hk_pos) hcol
      rw [hqr] at hlow_w hup_w
      have hw_diff_nn : (0 : ℝ) ≤ (m : ℝ) * (fixingNumber G k : ℝ) -
          (weakVillainy (repGraph m G) : ℝ) := by
        rw [hw_eq]; exact_mod_cast hlow_w
      have hw_diff_le : (m : ℝ) * (fixingNumber G k : ℝ) - (weakVillainy (repGraph m G) : ℝ) ≤
          (k : ℝ) * (fixingNumber G k : ℝ) := by
        have h1Z : ((m * fixingNumber G k : ℤ) - (paletteWeakVillainy (repGraph m G) k : ℤ)) ≤
            ((m % k : ℕ) : ℤ) * ((fixingNumber G k : ℤ) - (paletteWeakVillainy G k : ℤ)) := by
          simpa only [Int.subNatNat_eq_coe] using hup_w
        have h1 : (m : ℝ) * (fixingNumber G k : ℝ) - (paletteWeakVillainy (repGraph m G) k : ℝ) ≤
            ((m % k : ℕ) : ℝ) * ((fixingNumber G k : ℝ) - (paletteWeakVillainy G k : ℝ)) := by
          have h1R := Int.cast_le (R := ℝ).mpr h1Z
          push_cast at h1R
          exact h1R
        have h2 : ((m % k : ℕ) : ℝ) * ((fixingNumber G k : ℝ) - (paletteWeakVillainy G k : ℝ)) ≤
            (k : ℝ) * (fixingNumber G k : ℝ) := by
          have hβ_nn : (0 : ℝ) ≤ (paletteWeakVillainy G k : ℝ) := Nat.cast_nonneg _
          have hr_lt : ((m % k : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.mod_lt m hk_pos).le
          nlinarith [Nat.cast_nonneg (α := ℝ) (fixingNumber G k)]
        rw [hw_eq]; linarith
      have hg := abs_le.mp (hgrowth m)
      rw [abs_le]; constructor <;> dsimp [C] <;> linarith

/-- **Corollary 4.10 (boundedness criterion)**: $B(mG) - B_{\mathrm w}(mG)$ is bounded over
$m \ge 0$ if and only if $\Lambda(G) = F_{\chi(G)}(G)$. -/
theorem ordinary_sub_weakVillainy_repGraph_bdd_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    let k := G.chromaticNumber.toNat
    (∃ C : ℝ, ∀ m : ℕ,
      |(villainy (repGraph m G) : ℝ) - (weakVillainy (repGraph m G) : ℝ)| ≤ C) ↔
      ordinaryRepSlope G = (fixingNumber G k : ℝ) := by
  intro k
  obtain ⟨C₀, _, hgap⟩ := ordinary_sub_weakVillainy_repGraph_linear_gap G
  constructor
  · rintro ⟨C, hC⟩
    have hle : (fixingNumber G k : ℝ) ≤ ordinaryRepSlope G := fixingNumber_le_ordinaryRepSlope G
    by_contra hne
    let δ : ℝ := ordinaryRepSlope G - (fixingNumber G k : ℝ)
    have hδ_pos : 0 < δ := sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm hne))
    obtain ⟨m, hm⟩ := exists_nat_gt ((|C| + C₀) / δ)
    have h1 := (abs_le.mp (hgap m)).1
    have h2 := (abs_le.mp (hC m)).2
    have hmul : |C| + C₀ < (m : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hm
    have hC_le : C ≤ |C| := le_abs_self C
    dsimp [δ] at hmul; linarith
  · intro heq
    refine ⟨C₀, fun m ↦ ?_⟩
    have hm := hgap m
    rw [heq, sub_self, mul_zero, sub_zero] at hm
    exact hm

/-- **Corollary 4.10 (eventual periodicity at equal slopes)**: whenever
$\Lambda(G) = F_{\chi(G)}(G)$, the difference $B(mG) - B_{\mathrm w}(mG)$ is eventually
periodic. -/
theorem ordinary_sub_weakVillainy_repGraph_eventually_periodic_of_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    (heq : ordinaryRepSlope G = (fixingNumber G G.chromaticNumber.toNat : ℝ)) :
    ∃ (H M : ℕ), 1 ≤ H ∧ 1 ≤ M ∧ ∀ m : ℕ, M ≤ m →
      villainy (repGraph (m + H) G) - weakVillainy (repGraph (m + H) G) =
        villainy (repGraph m G) - weakVillainy (repGraph m G) := by
  by_cases hV : IsEmpty V
  · refine ⟨1, 1, le_rfl, le_rfl, fun m _ ↦ ?_⟩
    have hv : ∀ n : ℕ, villainy (repGraph n G) = 0 := fun n ↦
      Nat.eq_zero_of_le_zero
        ((villainy_le_card (repGraph n G)).trans (by simp [Fintype.card_eq_zero]))
    have hw : ∀ n : ℕ, weakVillainy (repGraph n G) = 0 := fun n ↦
      Nat.eq_zero_of_le_zero ((weakVillainy_le_villainy _).trans (hv n ▸ le_rfl))
    rw [hv (m + 1), hw (m + 1), hv m, hw m]
  · have : Nonempty V := not_isEmpty_iff.mp hV
    let k := G.chromaticNumber.toNat
    have hcol : G.Colorable k := colorable_chromaticNumber_toNat' G
    have hk_pos : 1 ≤ k := by
      by_contra hlt; have hk0 : k = 0 := by omega
      rw [hk0] at hcol; obtain ⟨y⟩ := hcol; exact Fin.elim0 (y (Classical.arbitrary V))
    obtain ⟨h₁, a₁, M₁, hh₁_pos, hM₁_pos, ha₁_eq, hrec₁⟩ :=
      ordinary_repetition_eventual_recurrence G
    have ha₁_nat : a₁ = h₁ * fixingNumber G k :=
      Nat.cast_injective (R := ℝ) (by rw [ha₁_eq, heq, Nat.cast_mul])
    have hex_weak : ∃ (h₂ N₂ : ℕ), 1 ≤ h₂ ∧ 1 ≤ N₂ ∧ ∀ m : ℕ, N₂ ≤ m →
        weakVillainy (repGraph (m + h₂) G) =
          weakVillainy (repGraph m G) + h₂ * fixingNumber G k := by
      by_cases hk1 : k = 1
      · refine ⟨1, 1, le_rfl, le_rfl, fun m hm ↦ ?_⟩
        have : Nonempty (Fin m × V) := ⟨⟨⟨0, hm⟩, Classical.arbitrary V⟩⟩
        have : Nonempty (Fin (m + 1) × V) := ⟨⟨⟨0, by omega⟩, Classical.arbitrary V⟩⟩
        have h1 := (fixingNumber_one_and_paletteWeakVillainy_repGraph_one (hk1 ▸ hcol) m).1
        have hw1 : weakVillainy (repGraph m G) = 0 := by
          have := (paletteWeakVillainy_chromaticNumber (repGraph m G)).symm
          rw [chromaticNumber_repGraph hm G] at this
          rw [this, show G.chromaticNumber.toNat = 1 from hk1]
          exact (fixingNumber_one_and_paletteWeakVillainy_repGraph_one (hk1 ▸ hcol) m).2
        have hw2 : weakVillainy (repGraph (m + 1) G) = 0 := by
          have := (paletteWeakVillainy_chromaticNumber (repGraph (m + 1) G)).symm
          rw [chromaticNumber_repGraph (by omega) G] at this
          rw [this, show G.chromaticNumber.toNat = 1 from hk1]
          exact (fixingNumber_one_and_paletteWeakVillainy_repGraph_one (hk1 ▸ hcol) (m + 1)).2
        rw [hw1, hw2, show fixingNumber G k = fixingNumber G 1 by rw [hk1], h1, mul_zero]; rfl
      · have hk2 : 2 ≤ k := by omega
        obtain ⟨_, hh₂_pos, _, hdef_per, _, _, _⟩ := effective_weak_repetition hk2 hcol
        let h₂ := weakRepetitionPeriod G k
        let N₂ := max 1 ((k - 1) * (2 * (k - 1) * Fintype.card V + 1) ^ (k - 1))
        refine ⟨h₂, N₂, hh₂_pos, le_max_left 1 _, fun m hm ↦ ?_⟩
        have hm1 : 1 ≤ m := le_trans (le_max_left 1 _) hm
        have : Nonempty (Fin m × V) := ⟨⟨⟨0, hm1⟩, Classical.arbitrary V⟩⟩
        have : Nonempty (Fin (m + h₂) × V) := ⟨⟨⟨0, by omega⟩, Classical.arbitrary V⟩⟩
        have hdef := hdef_per m (le_trans (le_max_right 1 _) hm)
        rw [weakDefectSeq_def, weakDefectSeq_def] at hdef
        have hw_m : weakVillainy (repGraph m G) = paletteWeakVillainy (repGraph m G) k := by
          have := (paletteWeakVillainy_chromaticNumber (repGraph m G)).symm
          rwa [chromaticNumber_repGraph hm1 G] at this
        have hw_mh : weakVillainy (repGraph (m + h₂) G) =
            paletteWeakVillainy (repGraph (m + h₂) G) k := by
          have := (paletteWeakVillainy_chromaticNumber (repGraph (m + h₂) G)).symm
          rwa [chromaticNumber_repGraph (by omega) G] at this
        have hle_m := paletteWeakVillainy_repGraph_le (m := m) hcol
        have hle_mh := paletteWeakVillainy_repGraph_le (m := m + h₂) hcol
        dsimp only [h₂] at hdef hw_mh hle_mh ⊢
        rw [hw_m, hw_mh]
        have hadd : (m + weakRepetitionPeriod G k) * fixingNumber G k =
            m * fixingNumber G k + weakRepetitionPeriod G k * fixingNumber G k :=
          Nat.add_mul m _ _
        omega
    obtain ⟨h₂, N₂, hh₂_pos, hN₂_pos, hrec₂⟩ := hex_weak
    let H : ℕ := h₁ * h₂
    let M : ℕ := max M₁ N₂
    refine ⟨H, M, Nat.mul_pos hh₁_pos hh₂_pos, le_max_of_le_left hM₁_pos, fun m hm ↦ ?_⟩
    have hm_ge1 : 1 ≤ m := le_trans (le_max_of_le_left hM₁_pos) hm
    have hv_step : ∀ s : ℕ, villainy (repGraph (m + s * h₁) G) =
        villainy (repGraph m G) + s * a₁ := by
      intro s; induction s with
      | zero => rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero]
      | succ s ih =>
        rw [show m + (s + 1) * h₁ = (m + s * h₁) + h₁ by ring,
          hrec₁ (m + s * h₁) (by have := le_trans (le_max_left M₁ N₂) hm; omega), ih]
        ring
    have hw_step : ∀ s : ℕ, weakVillainy (repGraph (m + s * h₂) G) =
        weakVillainy (repGraph m G) + s * (h₂ * fixingNumber G k) := by
      intro s; induction s with
      | zero => rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero]
      | succ s ih =>
        rw [show m + (s + 1) * h₂ = (m + s * h₂) + h₂ by ring,
          hrec₂ (m + s * h₂) (by have := le_trans (le_max_right M₁ N₂) hm; omega), ih]
        ring
    have hvH : villainy (repGraph (m + H) G) =
        villainy (repGraph m G) + H * fixingNumber G k := by
      rw [show H = h₂ * h₁ from Nat.mul_comm h₁ h₂, hv_step h₂, ha₁_nat]; ring
    have hwH : weakVillainy (repGraph (m + H) G) =
        weakVillainy (repGraph m G) + H * fixingNumber G k := by
      dsimp [H]; rw [hw_step h₁]; ring
    have hle_m := weakVillainy_le_villainy (repGraph m G)
    rw [hvH, hwH]; omega

/-- **Corollary 4.10 (linear divergence at unequal slopes)**: whenever
$\Lambda(G) \ne F_{\chi(G)}(G)$, $B(mG) - B_{\mathrm w}(mG) \to +\infty$ linearly as
$m \to \infty$. -/
theorem tendsto_ordinary_sub_weakVillainy_repGraph_atTop_of_ne {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    (hne : ordinaryRepSlope G ≠ (fixingNumber G G.chromaticNumber.toNat : ℝ)) :
    Filter.Tendsto
      (fun m : ℕ ↦ (villainy (repGraph m G) : ℝ) - (weakVillainy (repGraph m G) : ℝ))
      Filter.atTop Filter.atTop := by
  let k := G.chromaticNumber.toNat
  have hle : (fixingNumber G k : ℝ) ≤ ordinaryRepSlope G := fixingNumber_le_ordinaryRepSlope G
  let δ : ℝ := ordinaryRepSlope G - (fixingNumber G k : ℝ)
  have hδ_pos : 0 < δ := sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm hne))
  obtain ⟨C, _, hgap⟩ := ordinary_sub_weakVillainy_repGraph_linear_gap G
  have hlin : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) * δ + (-C)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add (tendsto_natCast_atTop_atTop.atTop_mul_const hδ_pos)
      tendsto_const_nhds
  refine Filter.tendsto_atTop_mono (fun m ↦ ?_) hlin
  have h1 := (abs_le.mp (hgap m)).1
  dsimp [δ]; linarith

/-- **Corollary 4.10 (decidability of bounded gap)**: equality $\Lambda(G) = F_{\chi(G)}(G)$
(equivalently, boundedness of $B(mG) - B_{\mathrm w}(mG)$) is decidable via the rational linear
program `computeOrdinaryRepSlope`. -/
noncomputable def decidable_ordinaryRepSlope_eq_fixingNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    Decidable (ordinaryRepSlope G = (fixingNumber G G.chromaticNumber.toNat : ℝ)) := by
  classical
  let k := G.chromaticNumber.toNat
  exact decidable_of_iff (computeOrdinaryRepSlope G k = (fixingNumber G k : ℚ)) (by
    rw [← Rat.cast_inj (α := ℝ), computeOrdinaryRepSlope_spec G rfl, Rat.cast_natCast])

end SlopeGap

end Papers.arxiv_2610_13556
