module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Ratschan, Anggha Nugraha, Mikoláš
   Janota, Marek Dančo, "Inductive Satisfiability Certification for Universal Quantifiers and
   Uninterpreted Function Symbols", arXiv:2602.16335, https://arxiv.org/abs/2602.16335. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16335.Certificate
public import Papers.arxiv_2602_16335.Uflia
public import Papers.arxiv_2602_16335.UfliaBridge

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases

/-!
# Interval Satisfiability Certificates (Theorem 2)

This module formalizes Theorem 2 (`thm:interval-certificate-param`, `main.tex:656-665`, proof at
`main.tex:1074-1162`) of Stefan Ratschan, Anggha Nugraha, Mikoláš Janota, and Marek Dančo,
*Inductive Satisfiability Certification for Universal Quantifiers and Uninterpreted Function
Symbols* (`arXiv:2602.16335`).

Given a non-empty integer interval `B = [b_min, b_max]` and a model satisfying the base conjunction
`F ∧ ⋀_{x ∈ B} Q[x]` together with `Ψ^+(B, S)` and `Ψ^-(B, S')` for subsets `S, S' ⊆ 𝒯`, we
construct a genuine Section 5 `SatCert` with a finite pre-satisfiability certificate `I` for
`F ∧ (⋀_{x ∈ B} Q[x]) ∧ ∀ x. (x ∉ B → Q)` and deduce satisfiability of `φ` via Theorem 1
(`satCert_implies_satisfiable`).

## Main definitions

- `intervalRank`, `intervalLt`: explicit well-order on `ℤ` ordering `B` first, then `bMax + 1`,
  `bMax + 2`, …, and finally `bMin - 1`, `bMin - 2`, … (`main.tex:1086-1087`).
- `buildIntervalSatCert`: explicit construction of a Section 5 `SatCert` for
  `φ.toIntervalFormula B`.

## Main results

- `intervalLt_isWellOrder`: `intervalLt B` is a strict well-order on `Fin 1 → ℤ`.
- `buildIntervalSatCert_isFinite`: the constructed pre-satisfiability certificate has finite
  domain (`main.tex:1084`).
- `interval_sat_cert` and `interval_satisfiability`: Theorem 2 (`thm:interval-certificate-param`,
  `main.tex:656-665`).
-/

public section

namespace Papers.arxiv_2602_16335

universe uC uF

/-! ### Explicit well-order on `ℤ` relative to an interval `B` (`main.tex:1086-1087`) -/

/-- Lexicographic strict order on `ℕ × ℕ`. -/
private def lexNatLt (p q : ℕ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

private theorem lexNatLt_wf : WellFounded lexNatLt := by
  refine WellFounded.intro fun ⟨a, b⟩ ↦ ?_
  induction a using Nat.strong_induction_on generalizing b with
  | ind a iha =>
    induction b using Nat.strong_induction_on with
    | ind b ihb =>
      refine Acc.intro (a, b) fun ⟨a', b'⟩ hlt ↦ ?_
      rcases hlt with h1 | ⟨rfl, h2⟩
      · exact iha a' h1 b'
      · exact ihb b' h2

/-- Rank map `ℤ → ℕ × ℕ` placing `B = [bMin, bMax]` in block `0`, integers `> bMax` in block `1`
(increasing), and integers `< bMin` in block `2` (decreasing) (`main.tex:1086-1087`). -/
def intervalRank (B : IntInterval) (z : ℤ) : ℕ × ℕ :=
  if B.bMin ≤ z ∧ z ≤ B.bMax then
    (0, (z - B.bMin).toNat)
  else if B.bMax < z then
    (1, (z - (B.bMax + 1)).toNat)
  else
    (2, (B.bMin - 1 - z).toNat)

theorem intervalRank_injective (B : IntInterval) :
    Function.Injective (intervalRank B) := by
  intro z₁ z₂ h
  simp only [intervalRank] at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  · have hEq : (z₁ - B.bMin).toNat = (z₂ - B.bMin).toNat := congrArg Prod.snd h
    omega
  · cases congrArg Prod.fst h
  · cases congrArg Prod.fst h
  · cases congrArg Prod.fst h
  · have hEq : (z₁ - (B.bMax + 1)).toNat = (z₂ - (B.bMax + 1)).toNat := congrArg Prod.snd h
    omega
  · cases congrArg Prod.fst h
  · cases congrArg Prod.fst h
  · cases congrArg Prod.fst h
  · have hEq : (B.bMin - 1 - z₁).toNat = (B.bMin - 1 - z₂).toNat := congrArg Prod.snd h
    omega

/-- Strict well-order `≺` on `Fin 1 → ℤ` induced by `intervalRank B` (`main.tex:1086-1087`). -/
def intervalLt (B : IntInterval) (z₁ z₂ : Fin 1 → ℤ) : Prop :=
  lexNatLt (intervalRank B (z₁ 0)) (intervalRank B (z₂ 0))

theorem intervalLt_isWellOrder (B : IntInterval) :
    IsWellOrder (Fin 1 → ℤ) (intervalLt B) where
  trichotomous a b hab hba := by
    have hr : intervalRank B (a 0) = intervalRank B (b 0) := by
      simp only [intervalLt, lexNatLt] at hab hba
      ext <;> omega
    have h0 : a 0 = b 0 := intervalRank_injective B hr
    funext i
    fin_cases i
    exact h0
  wf := InvImage.wf (fun z : Fin 1 → ℤ ↦ intervalRank B (z 0)) lexNatLt_wf

/-- If `z > bMax` and `z' ≺ z`, then `z' < z` (`main.tex:1122`). -/
theorem intervalLt_imp_lt_of_gt_bMax {B : IntInterval} {z' z : Fin 1 → ℤ}
    (hz : B.bMax < z 0) (hlt : intervalLt B z' z) : z' 0 < z 0 := by
  simp only [intervalLt, lexNatLt, intervalRank] at hlt
  split_ifs at hlt <;> omega

/-- If `z < bMin` and `z' ≺ z`, then `z < z'` (`main.tex:1146`). -/
theorem intervalLt_imp_gt_of_lt_bMin {B : IntInterval} (hB : B.IsNonempty) {z' z : Fin 1 → ℤ}
    (hz : z 0 < B.bMin) (hlt : intervalLt B z' z) : z 0 < z' 0 := by
  rw [IntInterval.isNonempty_iff] at hB
  simp only [intervalLt, lexNatLt, intervalRank] at hlt
  split_ifs at hlt <;> omega

/-! ### Finite pre-satisfiability certificate `I` and propagated cells `X_z` -/

section BuildCertificate

variable {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
variable (φ : UfliaProblem C F) (B : IntInterval) (ρ : C → ℤ) (fVal : F → ℤ → ℤ)

/-- All uninterpreted constant symbols appearing in `φ`. -/
private def baseConsts : Finset C :=
  φ.ground.consts ∪ φ.body.consts

/-- All `(f, n)` cells appearing in `F` or in `Q[x]` for `x ∈ B` (`main.tex:1082`). -/
private def baseAppCells : Finset (F × ℤ) :=
  (φ.ground.ufApps.image fun p ↦ (p.1, p.2.eval ρ 0)) ∪
    ((φ.body.ufApps ×ˢ B.toFinset).image fun q ↦ (q.1.1, q.1.2.eval ρ q.2))

/-- The finite cell interpretation `I` built from `(ρ, fVal)` on `B` (`main.tex:1079-1085`). -/
private def intervalCellInterp : CellInterp ℤ ℤ C (UnaryUF F) where
  toFun
    | .const c => if c ∈ baseConsts φ then some (ρ c) else none
    | .app (.sym f) args =>
      if (f, args 0) ∈ baseAppCells φ B ρ then some (fVal f (args 0)) else none

private theorem intervalCellInterp_isFinite : (intervalCellInterp φ B ρ fVal).IsFinite := by
  rw [CellInterp.isFinite_iff]
  let Sconst : Set (Cell ℤ C (UnaryUF F)) := Cell.const '' (baseConsts φ : Set C)
  let Sapp : Set (Cell ℤ C (UnaryUF F)) :=
    (fun p : F × ℤ ↦ Cell.app (UnaryUF.sym p.1) (fun _ ↦ p.2)) '' (baseAppCells φ B ρ : Set (F × ℤ))
  have hsub : (intervalCellInterp φ B ρ fVal).dom ⊆ Sconst ∪ Sapp := by
    intro u hu
    rw [CellInterp.mem_dom_iff] at hu
    obtain ⟨v, hv⟩ := hu
    cases u with
    | const c =>
      simp only [intervalCellInterp] at hv
      split_ifs at hv with hc
      exact Or.inl ⟨c, hc, rfl⟩
    | app f args =>
      cases f with
      | sym f₀ =>
        simp only [intervalCellInterp] at hv
        split_ifs at hv with hf
        refine Or.inr ⟨(f₀, args 0), hf, ?_⟩
        change Cell.app (UnaryUF.sym f₀) (fun _ ↦ args 0) = Cell.app (UnaryUF.sym f₀) args
        congr 1
        funext i
        fin_cases i
        rfl
  exact ((Finset.finite_toSet _).image _ |>.union ((Finset.finite_toSet _).image _)).subset hsub

private theorem intervalCellInterp_compatible_star :
    (intervalCellInterp φ B ρ fVal).Compatible (toSection5Interp ρ fVal) := by
  rw [CellInterp.compatible_iff]
  intro u v hv
  cases u with
  | const c =>
    change (if c ∈ baseConsts φ then some (ρ c) else none) = some v at hv
    split_ifs at hv with hc
    cases hv
    exact toSection5Interp_evalConst ρ fVal c
  | app f args =>
    cases f with
    | sym f₀ =>
      change (if (f₀, args 0) ∈ baseAppCells φ B ρ then some (fVal f₀ (args 0)) else none) =
        some v at hv
      split_ifs at hv with hf
      cases hv
      have hargs : args = (fun _ : Fin 1 ↦ args 0) := by
        funext i
        fin_cases i
        rfl
      rw [hargs, ← ofSection5Fun_eq_evalCell]
      exact ofSection5Fun_toSection5Interp ρ fVal f₀ (args 0)

omit [DecidableEq C] [DecidableEq F] in
private theorem cell_app_sym_inj {f₁ f₂ : F} {g₁ g₂ : Fin 1 → ℤ}
    (h : (Cell.app (UnaryUF.sym f₁) g₁ : Cell ℤ C (UnaryUF F)) =
      Cell.app (UnaryUF.sym f₂) g₂) : f₁ = f₂ ∧ g₁ 0 = g₂ 0 := by
  injection h with _ huf hargs
  exact ⟨by injection huf, congrFun hargs 0⟩

private theorem compatible_evalConst_eq {ℐ : Interp ℤ ℤ C (UnaryUF F)}
    (hℐ : (intervalCellInterp φ B ρ fVal).Compatible ℐ) {c : C} (hc : c ∈ baseConsts φ) :
    ℐ.evalConst c = ρ c := by
  have hv : (intervalCellInterp φ B ρ fVal).toFun (.const c) = some (ρ c) := by
    change (if c ∈ baseConsts φ then some (ρ c) else none) = some (ρ c)
    simp [hc]
  exact (CellInterp.compatible_iff _ _).mp hℐ (.const c) (ρ c) hv

private theorem compatible_evalFun_eq {ℐ : Interp ℤ ℤ C (UnaryUF F)}
    (hℐ : (intervalCellInterp φ B ρ fVal).Compatible ℐ) {f : F} {n : ℤ}
    (hf : (f, n) ∈ baseAppCells φ B ρ) :
    ofSection5Fun ℐ f n = fVal f n := by
  have hv : (intervalCellInterp φ B ρ fVal).toFun (.app (.sym f) (fun _ ↦ n)) =
      some (fVal f n) := by
    change (if (f, n) ∈ baseAppCells φ B ρ then some (fVal f n) else none) = some (fVal f n)
    simp [hf]
  rw [ofSection5Fun_eq_evalCell]
  exact (CellInterp.compatible_iff _ _).mp hℐ (.app (.sym f) (fun _ ↦ n)) (fVal f n) hv

private theorem intervalCellInterp_satisfies_ground
    (hBase : φ.BaseSatisfiedBy B ρ fVal) :
    (intervalCellInterp φ B ρ fVal).SatisfiesQF (φ.toIntervalFormula B).ground := by
  rw [UfliaProblem.baseSatisfiedBy_iff] at hBase
  rw [CellInterp.satisfiesQF_iff]
  intro ℐ hℐ
  simp only [UfliaProblem.toIntervalFormula_ground, QFFormula.eval_and, QFFormula.eval_subst,
    UfliaQF.eval_toQFFormula, qfAndList_eval, List.mem_map, Finset.mem_toList,
    IntInterval.mem_toFinset_iff]
  constructor
  · refine (UfliaQF.eval_congr ?_ ?_).mpr hBase.1
    · intro c hc
      exact compatible_evalConst_eq φ B ρ fVal hℐ (Finset.mem_union_left _ hc)
    · intro f t ht
      have hct : t.eval ℐ.evalConst 0 = t.eval ρ 0 :=
        LinTerm.eval_congr (fun c hc ↦ compatible_evalConst_eq φ B ρ fVal hℐ
          (Finset.mem_union_left _ (UfliaQF.consts_subset_of_mem_ufApps ht hc))) 0
      rw [hct]
      refine compatible_evalFun_eq φ B ρ fVal hℐ (Finset.mem_union_left _ ?_)
      exact Finset.mem_image.mpr ⟨(f, t), ht, rfl⟩
  · rintro _ ⟨x, hxB, rfl⟩
    simp only [QFFormula.eval_subst, UfliaQF.eval_toQFFormula]
    refine (UfliaQF.eval_congr ?_ ?_).mpr (hBase.2 x hxB)
    · intro c hc
      exact compatible_evalConst_eq φ B ρ fVal hℐ (Finset.mem_union_right _ hc)
    · intro f t ht
      have hct : t.eval ℐ.evalConst x = t.eval ρ x :=
        LinTerm.eval_congr (fun c hc ↦ compatible_evalConst_eq φ B ρ fVal hℐ
          (Finset.mem_union_right _ (UfliaQF.consts_subset_of_mem_ufApps ht hc))) x
      rw [hct]
      refine compatible_evalFun_eq φ B ρ fVal hℐ (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.mpr ⟨((f, t), x),
        Finset.mem_product.mpr ⟨ht, (IntInterval.mem_toFinset_iff B x).mpr hxB⟩, rfl⟩

/-- Pre-satisfiability certificate `I` for `φ.toIntervalFormula B` (`main.tex:1079-1085`). -/
private def intervalPreCert (hBase : φ.BaseSatisfiedBy B ρ fVal) :
    PreSatCert (φ.toIntervalFormula B) where
  interp := intervalCellInterp φ B ρ fVal
  satisfies_ground := intervalCellInterp_satisfies_ground φ B ρ fVal hBase
  args_determined := by
    intro z k f ts hmem i
    simp only [UfliaProblem.toIntervalFormula_body, QFFormula.ufApps_imp, notMemIntervalQF_ufApps,
      Set.empty_union] at hmem
    obtain ⟨f₀, t, ht, heq⟩ := (UfliaQF.ufApps_toQFFormula φ.body ⟨k, f, ts⟩).mp hmem
    cases heq
    fin_cases i
    refine ⟨t.eval ρ (z 0), (CellInterp.domTermDet_iff _ _ _).mpr
      ⟨⟨toSection5Interp ρ fVal, intervalCellInterp_compatible_star φ B ρ fVal⟩, fun ℐ hℐ ↦ ?_⟩⟩
    rw [DomTerm.eval_subst]
    change t.toDomTerm.eval ℐ z = t.eval ρ (z 0)
    rw [LinTerm.eval_toDomTerm]
    exact LinTerm.eval_congr (fun c hc ↦ compatible_evalConst_eq φ B ρ fVal hℐ
      (Finset.mem_union_right _ (UfliaQF.consts_subset_of_mem_ufApps ht hc))) (z 0)

private theorem intervalPreCert_evalArg_eq (hBase : φ.BaseSatisfiedBy B ρ fVal)
    (z : Fin 1 → ℤ) {f₀ : F} {t : LinTerm C}
    (hmem : ⟨1, UnaryUF.sym f₀, ![t.toDomTerm]⟩ ∈ (φ.toIntervalFormula B).body.ufApps)
    (i : Fin 1) :
    (intervalPreCert φ B ρ fVal hBase).evalArg z hmem i = t.eval ρ (z 0) := by
  have hdet := (CellInterp.domTermDet_iff _ _ _).mp
    ((intervalPreCert φ B ρ fVal hBase).evalArg_spec z hmem i)
  have hstar := hdet.2 (toSection5Interp ρ fVal) (intervalCellInterp_compatible_star φ B ρ fVal)
  fin_cases i
  rw [DomTerm.eval_subst] at hstar
  change t.toDomTerm.eval (toSection5Interp ρ fVal) z = _ at hstar
  rw [LinTerm.eval_toDomTerm, toSection5Interp_evalConst_eq] at hstar
  exact hstar.symm

private theorem mem_relevantCells_of_mem_terms (hBase : φ.BaseSatisfiedBy B ρ fVal)
    (z : Fin 1 → ℤ) {f₀ : F} {t : LinTerm C} (ht : (f₀, t) ∈ φ.terms) :
    Cell.app (UnaryUF.sym f₀) (fun _ ↦ t.eval ρ (z 0)) ∈
      relevantCells (φ.toIntervalFormula B) (intervalPreCert φ B ρ fVal hBase) z := by
  rw [UfliaProblem.terms_eq] at ht
  have hmem : ⟨1, UnaryUF.sym f₀, ![t.toDomTerm]⟩ ∈ (φ.toIntervalFormula B).body.ufApps := by
    simp only [UfliaProblem.toIntervalFormula_body, QFFormula.ufApps_imp, notMemIntervalQF_ufApps,
      Set.empty_union]
    exact (UfliaQF.ufApps_toQFFormula φ.body _).mpr ⟨f₀, t, ht, rfl⟩
  rw [mem_relevantCells_iff]
  refine Or.inr ⟨1, UnaryUF.sym f₀, ![t.toDomTerm], hmem, ?_⟩
  congr 1
  funext i
  exact (intervalPreCert_evalArg_eq φ B ρ fVal hBase z hmem i).symm

/-- Propagated cell set `X_z` for each instantiation `z : Fin 1 → ℤ` (`main.tex:1089-1097`). -/
private def intervalPropCells (S S' : Finset (F × LinTerm C)) (z : Fin 1 → ℤ) :
    Set (Cell ℤ C (UnaryUF F)) :=
  if B.bMin ≤ z 0 ∧ z 0 ≤ B.bMax then
    ∅
  else if B.bMax < z 0 then
    { u | ∃ f t, (f, t) ∈ S ∧ u = .app (.sym f) (fun _ ↦ t.eval ρ (z 0)) }
  else
    { u | ∃ f t, (f, t) ∈ S' ∧ u = .app (.sym f) (fun _ ↦ t.eval ρ (z 0)) }

/-- Monotonicity helper: given `Φ^s_ext(S)` for `(f, t) ∈ S` and `(f, t') ∈ 𝒯`, we have
`t'(0) ⋚^{σ(f)s} t(0)`. -/
private theorem phiExt_le_zero {s : Sign} {S : Finset (F × LinTerm C)}
    (hExt : φ.phiExt s S ρ) {f : F} {t t' : LinTerm C}
    (ht : (f, t) ∈ S) (ht' : (f, t') ∈ φ.terms) :
    ((φ.coeffSign f).mul s).le (t'.eval ρ 0) (t.eval ρ 0) := by
  rw [UfliaProblem.phiExt_iff] at hExt
  by_cases hmem : (f, t') ∈ S
  · rw [hExt.1 f t' t hmem ht]
    exact Sign.le_refl _ _
  · exact Sign.le_of_lt (hExt.2 f t t' ht (Finset.mem_sdiff.mpr ⟨ht', hmem⟩))

/-- Strict comparison between `t'(z')` and `t(z)` for upward propagation (`z' < z`). -/
private theorem upward_arg_ne {S : Finset (F × LinTerm C)} (hS : S ⊆ φ.terms)
    (hExt : φ.phiExt .pos S ρ) {f : F} {t t' : LinTerm C}
    (ht : (f, t) ∈ S) (ht' : (f, t') ∈ φ.terms) {z' z : ℤ} (hlt : z' < z) :
    t'.eval ρ z' ≠ t.eval ρ z := by
  have ht_body : (f, t) ∈ φ.body.ufApps := by rw [← UfliaProblem.terms_eq]; exact hS ht
  have ht'_body : (f, t') ∈ φ.body.ufApps := by rw [← UfliaProblem.terms_eq]; exact ht'
  have hc_ne : φ.coeff f ≠ 0 := φ.coeff_ne_zero f t ht_body
  have h1 : t'.eval ρ z' = φ.coeff f * z' + t'.eval ρ 0 := by
    rw [LinTerm.eval_eq, φ.uniform_coeff f t' ht'_body]
  have h2 : t.eval ρ z = φ.coeff f * z + t.eval ρ 0 := by
    rw [LinTerm.eval_eq, φ.uniform_coeff f t ht_body]
  rw [h1, h2]
  have hmul : ((φ.coeffSign f).mul .pos).lt (φ.coeff f * z') (φ.coeff f * z) := by
    rw [UfliaProblem.coeffSign_eq]
    exact Sign.lt_mul_pos hc_ne hlt
  have hle : ((φ.coeffSign f).mul .pos).le (t'.eval ρ 0) (t.eval ρ 0) :=
    phiExt_le_zero φ ρ hExt ht ht'
  exact Sign.ne_of_lt (Sign.lt_add_of_lt_of_le hmul hle)

/-- Strict comparison between `t'(z')` and `t(z)` for downward propagation (`z < z'`). -/
private theorem downward_arg_ne {S' : Finset (F × LinTerm C)} (hS' : S' ⊆ φ.terms)
    (hExt : φ.phiExt .neg S' ρ) {f : F} {t t' : LinTerm C}
    (ht : (f, t) ∈ S') (ht' : (f, t') ∈ φ.terms) {z' z : ℤ} (hlt : z < z') :
    t'.eval ρ z' ≠ t.eval ρ z := by
  have ht_body : (f, t) ∈ φ.body.ufApps := by rw [← UfliaProblem.terms_eq]; exact hS' ht
  have ht'_body : (f, t') ∈ φ.body.ufApps := by rw [← UfliaProblem.terms_eq]; exact ht'
  have hc_ne : φ.coeff f ≠ 0 := φ.coeff_ne_zero f t ht_body
  have h1 : t'.eval ρ z' = φ.coeff f * z' + t'.eval ρ 0 := by
    rw [LinTerm.eval_eq, φ.uniform_coeff f t' ht'_body]
  have h2 : t.eval ρ z = φ.coeff f * z + t.eval ρ 0 := by
    rw [LinTerm.eval_eq, φ.uniform_coeff f t ht_body]
  rw [h1, h2]
  have hmul : ((φ.coeffSign f).mul .neg).lt (φ.coeff f * z') (φ.coeff f * z) := by
    rw [UfliaProblem.coeffSign_eq]
    exact Sign.lt_mul_neg hc_ne hlt
  have hle : ((φ.coeffSign f).mul .neg).le (t'.eval ρ 0) (t.eval ρ 0) :=
    phiExt_le_zero φ ρ hExt ht ht'
  exact Sign.ne_of_lt (Sign.lt_add_of_lt_of_le hmul hle)

/-- Disjointness `X_z ∩ def(I) = ∅` (`main.tex:1110-1118`). -/
private theorem intervalPropCells_disjoint_dom
    {S S' : Finset (F × LinTerm C)} (hS : S ⊆ φ.terms) (hS' : S' ⊆ φ.terms)
    (hPos : φ.psi B .pos S ρ) (hNeg : φ.psi B .neg S' ρ) (z : Fin 1 → ℤ) :
    Disjoint (intervalPropCells B ρ S S' z) (intervalCellInterp φ B ρ fVal).dom := by
  rw [UfliaProblem.psi_iff] at hPos hNeg
  refine Set.disjoint_left.mpr fun u huX huDom ↦ ?_
  rw [CellInterp.mem_dom_iff] at huDom
  obtain ⟨v, hv⟩ := huDom
  simp only [intervalPropCells] at huX
  split_ifs at huX with hmem hgt
  · exact huX
  · rcases huX with ⟨f, t, htS, rfl⟩
    simp only [intervalCellInterp] at hv
    split_ifs at hv with hbase
    simp only [baseAppCells, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      IntInterval.mem_toFinset_iff, Prod.exists] at hbase
    rcases hbase with ⟨f', a, ha, hpair⟩ | ⟨f', t', w, ⟨ht', hwB⟩, hpair⟩
    · simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨hfeq, hval⟩
      subst hfeq
      have hclash : ((φ.coeffSign f').mul .pos).lt (a.eval ρ 0) (t.eval ρ B.bMax) := by
        simpa [IntInterval.bound_pos] using
          (UfliaProblem.clashCond_iff φ B .pos S ρ).mp hPos.2.2 f' t a htS
            (UfliaQF.mem_argsOf_iff.mpr ha)
      have ht_body : (f', t) ∈ φ.body.ufApps := by rw [← UfliaProblem.terms_eq]; exact hS htS
      have hstep : ((φ.coeffSign f').mul .pos).lt (t.eval ρ B.bMax) (t.eval ρ (z 0)) := by
        rw [LinTerm.eval_eq t ρ B.bMax, LinTerm.eval_eq t ρ (z 0),
          φ.uniform_coeff f' t ht_body]
        refine Sign.lt_add_of_lt_of_le ?_ (Sign.le_refl _ _)
        rw [UfliaProblem.coeffSign_eq]
        exact Sign.lt_mul_pos (φ.coeff_ne_zero f' t ht_body) hgt
      exact Sign.ne_of_lt (Sign.lt_trans hclash hstep) hval
    · simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨hfeq, hval⟩
      subst hfeq
      rw [IntInterval.mem_iff] at hwB
      have hwlt : w < z 0 := by omega
      exact upward_arg_ne φ ρ hS hPos.1 htS (by rw [UfliaProblem.terms_eq]; exact ht') hwlt hval
  · have hlt : z 0 < B.bMin := by omega
    rcases huX with ⟨f, t, htS', rfl⟩
    simp only [intervalCellInterp] at hv
    split_ifs at hv with hbase
    simp only [baseAppCells, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      IntInterval.mem_toFinset_iff, Prod.exists] at hbase
    rcases hbase with ⟨f', a, ha, hpair⟩ | ⟨f', t', w, ⟨ht', hwB⟩, hpair⟩
    · simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨hfeq, hval⟩
      subst hfeq
      have hclash : ((φ.coeffSign f').mul .neg).lt (a.eval ρ 0) (t.eval ρ B.bMin) := by
        simpa [IntInterval.bound_neg] using
          (UfliaProblem.clashCond_iff φ B .neg S' ρ).mp hNeg.2.2 f' t a htS'
            (UfliaQF.mem_argsOf_iff.mpr ha)
      have ht_body : (f', t) ∈ φ.body.ufApps := by rw [← UfliaProblem.terms_eq]; exact hS' htS'
      have hstep : ((φ.coeffSign f').mul .neg).lt (t.eval ρ B.bMin) (t.eval ρ (z 0)) := by
        rw [LinTerm.eval_eq t ρ B.bMin, LinTerm.eval_eq t ρ (z 0),
          φ.uniform_coeff f' t ht_body]
        refine Sign.lt_add_of_lt_of_le ?_ (Sign.le_refl _ _)
        rw [UfliaProblem.coeffSign_eq]
        exact Sign.lt_mul_neg (φ.coeff_ne_zero f' t ht_body) hlt
      exact Sign.ne_of_lt (Sign.lt_trans hclash hstep) hval
    · simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨hfeq, hval⟩
      subst hfeq
      rw [IntInterval.mem_iff] at hwB
      have hwgt : z 0 < w := by omega
      exact downward_arg_ne φ ρ hS' hNeg.1 htS' (by rw [UfliaProblem.terms_eq]; exact ht') hwgt hval

/-- Disjointness `X_z ∩ Γ_{I,z'}(φ_B) = ∅` for `z' ≺ z` (`main.tex:1121-1146`). -/
private theorem intervalPropCells_disjoint_prev (hB : B.IsNonempty)
    (hBase : φ.BaseSatisfiedBy B ρ fVal)
    {S S' : Finset (F × LinTerm C)} (hS : S ⊆ φ.terms) (hS' : S' ⊆ φ.terms)
    (hPos : φ.psi B .pos S ρ) (hNeg : φ.psi B .neg S' ρ)
    (z z' : Fin 1 → ℤ) (hlt : intervalLt B z' z) :
    Disjoint (intervalPropCells B ρ S S' z)
      (relevantCells (φ.toIntervalFormula B) (intervalPreCert φ B ρ fVal hBase) z') := by
  rw [UfliaProblem.psi_iff] at hPos hNeg
  refine Set.disjoint_left.mpr fun u huX huRel ↦ ?_
  simp only [intervalPropCells] at huX
  split_ifs at huX with hmem hgt
  · exact huX
  · rcases huX with ⟨f, t, htS, rfl⟩
    rw [mem_relevantCells_iff] at huRel
    rcases huRel with ⟨c, _, hEq⟩ | ⟨k, f', ts, hmem', hEq⟩
    · cases hEq
    · have hmemBody : ⟨k, f', ts⟩ ∈ φ.body.toQFFormula.ufApps := by
        simpa only [UfliaProblem.toIntervalFormula_body, QFFormula.ufApps_imp,
          notMemIntervalQF_ufApps, Set.empty_union] using hmem'
      obtain ⟨f₁, t', ht', heq⟩ := (UfliaQF.ufApps_toQFFormula φ.body ⟨k, f', ts⟩).mp hmemBody
      cases heq
      have harg0 : (intervalPreCert φ B ρ fVal hBase).evalArg z' hmem' 0 = t'.eval ρ (z' 0) :=
        intervalPreCert_evalArg_eq φ B ρ fVal hBase z' hmem' 0
      obtain ⟨rfl, hval0⟩ := cell_app_sym_inj hEq
      have hval : t'.eval ρ (z' 0) = t.eval ρ (z 0) := by
        rw [harg0] at hval0
        exact hval0.symm
      have hzlt : z' 0 < z 0 := intervalLt_imp_lt_of_gt_bMax hgt hlt
      exact upward_arg_ne φ ρ hS hPos.1 htS (by rw [UfliaProblem.terms_eq]; exact ht') hzlt hval
  · have hlt_bMin : z 0 < B.bMin := by
      have hB' := (IntInterval.isNonempty_iff B).mp hB
      omega
    rcases huX with ⟨f, t, htS', rfl⟩
    rw [mem_relevantCells_iff] at huRel
    rcases huRel with ⟨c, _, hEq⟩ | ⟨k, f', ts, hmem', hEq⟩
    · cases hEq
    · have hmemBody : ⟨k, f', ts⟩ ∈ φ.body.toQFFormula.ufApps := by
        simpa only [UfliaProblem.toIntervalFormula_body, QFFormula.ufApps_imp,
          notMemIntervalQF_ufApps, Set.empty_union] using hmem'
      obtain ⟨f₁, t', ht', heq⟩ := (UfliaQF.ufApps_toQFFormula φ.body ⟨k, f', ts⟩).mp hmemBody
      cases heq
      have harg0 : (intervalPreCert φ B ρ fVal hBase).evalArg z' hmem' 0 = t'.eval ρ (z' 0) :=
        intervalPreCert_evalArg_eq φ B ρ fVal hBase z' hmem' 0
      obtain ⟨rfl, hval0⟩ := cell_app_sym_inj hEq
      have hval : t'.eval ρ (z' 0) = t.eval ρ (z 0) := by
        rw [harg0] at hval0
        exact hval0.symm
      have hzgt : z 0 < z' 0 := intervalLt_imp_gt_of_lt_bMin hB hlt_bMin hlt
      exact downward_arg_ne φ ρ hS' hNeg.1 htS' (by rw [UfliaProblem.terms_eq]; exact ht') hzgt hval

/-- Propagator construction for a single direction (`s = +` with `S`, or `s = -` with `S'`)
when `z ∉ B` (`main.tex:1103`). -/
private theorem propagator_of_direction (hBase : φ.BaseSatisfiedBy B ρ fVal)
    {s : Sign} {S : Finset (F × LinTerm C)} (hS : S ⊆ φ.terms)
    (hExt : φ.phiExt s S ρ) (hProp : φ.phiProp S ρ)
    (z : Fin 1 → ℤ)
    (X : Set (Cell ℤ C (UnaryUF F)))
    (hX : X = { u | ∃ f t, (f, t) ∈ S ∧ u = .app (.sym f) (fun _ ↦ t.eval ρ (z 0)) })
    (hDisjDom : Disjoint X (intervalCellInterp φ B ρ fVal).dom)
    (I' : CellInterp ℤ ℤ C (UnaryUF F))
    (hI' : I'.dom =
      (relevantCells (φ.toIntervalFormula B) (intervalPreCert φ B ρ fVal hBase) z \
        (intervalCellInterp φ B ρ fVal).dom) \ X) :
    ∃ IX : CellInterp ℤ ℤ C (UnaryUF F),
      IX.dom = X ∧
      (((intervalCellInterp φ B ρ fVal).override I').override IX).SatisfiesQF
        ((φ.toIntervalFormula B).body.subst z) := by
  classical
  let Ibase := intervalCellInterp φ B ρ fVal
  let uAssign : F × LinTerm C → ℤ := fun p ↦
    match (Ibase.override I').toFun (.app (.sym p.1) (fun _ ↦ p.2.eval ρ (z 0))) with
    | some w => w
    | none => 0
  obtain ⟨v, hv⟩ := (UfliaProblem.phiProp_iff φ S ρ).mp hProp (z 0) uAssign
  let IX : CellInterp ℤ ℤ C (UnaryUF F) :=
    { toFun := fun u ↦
        match u with
        | .const _ => none
        | .app (.sym f) args =>
          if Cell.app (UnaryUF.sym f) args ∈ X then some (v f) else none }
  have hIX_dom : IX.dom = X := by
    ext u
    rw [CellInterp.mem_dom_iff]
    cases u with
    | const c =>
      simp only [IX, reduceCtorEq, exists_false, false_iff]
      rw [hX]
      rintro ⟨f, t, _, hc⟩
      cases hc
    | app f args =>
      cases f with
      | sym f₀ =>
        simp only [IX]
        split_ifs with huX
        · exact ⟨fun _ ↦ huX, fun _ ↦ ⟨v f₀, rfl⟩⟩
        · exact ⟨fun ⟨_, h⟩ ↦ h.elim, fun h ↦ absurd h huX⟩
  refine ⟨IX, hIX_dom, ?_⟩
  have hdisj1 : Disjoint Ibase.dom I'.dom := by
    rw [hI']
    exact Set.disjoint_left.mpr fun u hu hmem ↦ hmem.1.2 hu
  have hdisj2 : Disjoint (Ibase.override I').dom IX.dom := by
    rw [hIX_dom]
    refine Set.disjoint_left.mpr fun u hu huX ↦ ?_
    rw [CellInterp.mem_dom_iff] at hu
    obtain ⟨w, hw⟩ := hu
    rw [CellInterp.override_toFun] at hw
    cases h1 : Ibase.toFun u with
    | some w₁ =>
      exact Set.disjoint_left.mp hDisjDom huX (CellInterp.mem_dom_iff.mpr ⟨w₁, h1⟩)
    | none =>
      simp only [h1, Option.none_or] at hw
      have huI' : u ∈ I'.dom := CellInterp.mem_dom_iff.mpr ⟨w, hw⟩
      rw [hI'] at huI'
      exact huI'.2 huX
  rw [CellInterp.satisfiesQF_iff]
  intro ℐ hCompatAll
  rw [CellInterp.override_compatible_of_disjoint hdisj2,
    CellInterp.override_compatible_of_disjoint hdisj1] at hCompatAll
  rcases hCompatAll with ⟨⟨hCompatI, hCompatI'⟩, hCompatIX⟩
  have hCompatBase : (Ibase.override I').Compatible ℐ :=
    (CellInterp.override_compatible_of_disjoint hdisj1).mpr ⟨hCompatI, hCompatI'⟩
  rw [QFFormula.eval_subst]
  simp only [UfliaProblem.toIntervalFormula_body, QFFormula.eval_imp, UfliaQF.eval_toQFFormula]
  intro _
  have hρ_eq : ∀ c ∈ φ.body.consts, ℐ.evalConst c = ρ c := fun c hc ↦
    compatible_evalConst_eq φ B ρ fVal hCompatI (Finset.mem_union_right _ hc)
  have hbody_congr : φ.body.eval ℐ.evalConst (ofSection5Fun ℐ) (z 0) ↔
      φ.body.eval ρ (ofSection5Fun ℐ) (z 0) := by
    refine UfliaQF.eval_congr hρ_eq fun f t ht ↦ ?_
    have hteq : t.eval ℐ.evalConst (z 0) = t.eval ρ (z 0) :=
      LinTerm.eval_congr (fun c hc ↦ hρ_eq c (UfliaQF.consts_subset_of_mem_ufApps ht hc)) (z 0)
    rw [hteq]
  rw [hbody_congr]
  refine (UfliaQF.eval_iff_evalReplaced ?_ ?_).mpr hv
  · intro f t _ htS
    have huX : Cell.app (UnaryUF.sym f) (fun _ ↦ t.eval ρ (z 0)) ∈ X := by
      rw [hX]
      exact ⟨f, t, htS, rfl⟩
    have hIXu : IX.toFun (.app (.sym f) (fun _ ↦ t.eval ρ (z 0))) = some (v f) := by
      change (if Cell.app (UnaryUF.sym f) (fun _ ↦ t.eval ρ (z 0)) ∈ X then some (v f) else none) =
        some (v f)
      simp [huX]
    rw [ofSection5Fun_eq_evalCell]
    exact (CellInterp.compatible_iff _ _).mp hCompatIX
      (.app (.sym f) (fun _ ↦ t.eval ρ (z 0))) (v f) hIXu
  · intro f t ht htNotS
    let u₀ : Cell ℤ C (UnaryUF F) := .app (.sym f) (fun _ ↦ t.eval ρ (z 0))
    have hu₀NotX : u₀ ∉ X := by
      rw [hX]
      rintro ⟨f₁, t₁, ht₁S, hEq⟩
      obtain ⟨rfl, hval⟩ := cell_app_sym_inj hEq
      have ht₁_body : (f, t₁) ∈ φ.body.ufApps := by rw [← UfliaProblem.terms_eq]; exact hS ht₁S
      have h0 : t.eval ρ 0 = t₁.eval ρ 0 := by
        rw [LinTerm.eval_eq t ρ (z 0), LinTerm.eval_eq t₁ ρ (z 0),
          φ.uniform_coeff f t ht, φ.uniform_coeff f t₁ ht₁_body] at hval
        omega
      have hstrict := ((UfliaProblem.phiExt_iff φ s S ρ).mp hExt).2 f t₁ t ht₁S
        (Finset.mem_sdiff.mpr ⟨by rw [UfliaProblem.terms_eq]; exact ht, htNotS⟩)
      exact Sign.ne_of_lt hstrict h0
    have hu₀Rel : u₀ ∈ relevantCells (φ.toIntervalFormula B) (intervalPreCert φ B ρ fVal hBase) z :=
      mem_relevantCells_of_mem_terms φ B ρ fVal hBase z (by rw [UfliaProblem.terms_eq]; exact ht)
    have hu₀Dom : u₀ ∈ (Ibase.override I').dom := by
      by_cases hInI : u₀ ∈ Ibase.dom
      · rw [CellInterp.mem_dom_iff] at hInI ⊢
        obtain ⟨w, hw⟩ := hInI
        exact ⟨w, by rw [CellInterp.override_toFun, hw]; rfl⟩
      · have hInI' : u₀ ∈ I'.dom := by
          rw [hI']
          exact ⟨⟨hu₀Rel, hInI⟩, hu₀NotX⟩
        rw [CellInterp.mem_dom_iff] at hInI' ⊢
        obtain ⟨w, hw⟩ := hInI'
        have hNone : Ibase.toFun u₀ = none := by
          cases h1 : Ibase.toFun u₀ with
          | none => rfl
          | some w₁ => exact absurd (CellInterp.mem_dom_iff.mpr ⟨w₁, h1⟩) hInI
        exact ⟨w, by rw [CellInterp.override_toFun, hNone, Option.none_or, hw]⟩
    rw [CellInterp.mem_dom_iff] at hu₀Dom
    obtain ⟨w, hw⟩ := hu₀Dom
    have hvalI : ofSection5Fun ℐ f (t.eval ρ (z 0)) = w := by
      rw [ofSection5Fun_eq_evalCell]
      exact (CellInterp.compatible_iff _ _).mp hCompatBase u₀ w hw
    have huAssign : uAssign (f, t) = w := by
      dsimp only [uAssign]
      have hw' : (Ibase.override I').toFun (.app (.sym f) (fun _ ↦ t.eval ρ (z 0))) = some w := hw
      rw [hw']
    rw [hvalI, huAssign]

/-- Explicit Section 5 satisfiability certificate for `φ.toIntervalFormula B` constructed from
a witness `(ρ, fVal)` and subsets `S, S' ⊆ 𝒯` (`thm:interval-certificate-param`,
`main.tex:1074-1162`). -/
noncomputable def buildIntervalSatCert (hB : B.IsNonempty)
    {S S' : Finset (F × LinTerm C)} (hS : S ⊆ φ.terms) (hS' : S' ⊆ φ.terms)
    (hBase : φ.BaseSatisfiedBy B ρ fVal)
    (hPos : φ.psi B .pos S ρ) (hNeg : φ.psi B .neg S' ρ) :
    SatCert (φ.toIntervalFormula B) where
  preCert := intervalPreCert φ B ρ fVal hBase
  lt := intervalLt B
  isWellOrder := intervalLt_isWellOrder B
  propCells := intervalPropCells B ρ S S'
  propCells_subset := by
    intro z u hu
    simp only [intervalPropCells] at hu
    split_ifs at hu with hmem hgt
    · exact False.elim hu
    · rcases hu with ⟨f, t, htS, rfl⟩
      exact mem_relevantCells_of_mem_terms φ B ρ fVal hBase z (hS htS)
    · rcases hu with ⟨f, t, htS', rfl⟩
      exact mem_relevantCells_of_mem_terms φ B ρ fVal hBase z (hS' htS')
  propCells_disjoint_dom :=
    intervalPropCells_disjoint_dom φ B ρ fVal hS hS' hPos hNeg
  propCells_disjoint_prev :=
    intervalPropCells_disjoint_prev φ B ρ fVal hB hBase hS hS' hPos hNeg
  propagator := by
    intro z I' hI'
    by_cases hmem : B.bMin ≤ z 0 ∧ z 0 ≤ B.bMax
    · have hXempty : intervalPropCells B ρ S S' z = ∅ := by
        simp [intervalPropCells, hmem]
      refine ⟨CellInterp.empty ℤ ℤ C (UnaryUF F), by simp [hXempty], ?_⟩
      rw [CellInterp.satisfiesQF_iff]
      intro ℐ _
      rw [QFFormula.eval_subst]
      simp only [UfliaProblem.toIntervalFormula_body, QFFormula.eval_imp, notMemIntervalQF_eval]
      intro hnot
      exact absurd ((IntInterval.mem_iff B (z 0)).mpr hmem) hnot
    · by_cases hgt : B.bMax < z 0
      · have hX : intervalPropCells B ρ S S' z =
            { u | ∃ f t, (f, t) ∈ S ∧ u = .app (.sym f) (fun _ ↦ t.eval ρ (z 0)) } := by
          simp [intervalPropCells, hmem, hgt]
        exact propagator_of_direction φ B ρ fVal hBase hS
          ((UfliaProblem.psi_iff φ B .pos S ρ).mp hPos).1
          ((UfliaProblem.psi_iff φ B .pos S ρ).mp hPos).2.1 z _ hX
          (intervalPropCells_disjoint_dom φ B ρ fVal hS hS' hPos hNeg z) I' hI'
      · have hX : intervalPropCells B ρ S S' z =
            { u | ∃ f t, (f, t) ∈ S' ∧ u = .app (.sym f) (fun _ ↦ t.eval ρ (z 0)) } := by
          simp [intervalPropCells, hmem, hgt]
        exact propagator_of_direction φ B ρ fVal hBase hS'
          ((UfliaProblem.psi_iff φ B .neg S' ρ).mp hNeg).1
          ((UfliaProblem.psi_iff φ B .neg S' ρ).mp hNeg).2.1 z _ hX
          (intervalPropCells_disjoint_dom φ B ρ fVal hS hS' hPos hNeg z) I' hI'

/-- The pre-satisfiability certificate constructed by `buildIntervalSatCert` has finite domain
(`main.tex:1084`). -/
theorem buildIntervalSatCert_isFinite (hB : B.IsNonempty)
    {S S' : Finset (F × LinTerm C)} (hS : S ⊆ φ.terms) (hS' : S' ⊆ φ.terms)
    (hBase : φ.BaseSatisfiedBy B ρ fVal)
    (hPos : φ.psi B .pos S ρ) (hNeg : φ.psi B .neg S' ρ) :
    (buildIntervalSatCert φ B ρ fVal hB hS hS' hBase hPos hNeg).preCert.interp.IsFinite :=
  intervalCellInterp_isFinite φ B ρ fVal

end BuildCertificate

/-! ### Theorem 2 (`thm:interval-certificate-param`, `main.tex:656-665`) -/

/-- **Theorem 2, Part 1 (`thm:interval-certificate-param`, `main.tex:656-665`)**: if `B` is a
non-empty integer interval and `(F ∧ ⋀_{x ∈ B} Q[x]) ∧ (⋁_S Ψ^+(B, S)) ∧ (⋁_{S'} Ψ^-(B, S'))` is
satisfiable, then `F ∧ (⋀_{x ∈ B} Q[x]) ∧ ∀ x. (x ∉ B → Q)` admits a Section 5 satisfiability
certificate with finite pre-satisfiability certificate `I`. -/
theorem interval_sat_cert {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (φ : UfliaProblem C F) (B : IntInterval) (hB : B.IsNonempty)
    (hSat : ∃ (ρ : C → ℤ) (fVal : F → ℤ → ℤ),
      φ.BaseSatisfiedBy B ρ fVal ∧
      (∃ S ⊆ φ.terms, φ.psi B .pos S ρ) ∧
      (∃ S' ⊆ φ.terms, φ.psi B .neg S' ρ)) :
    ∃ cert : SatCert (φ.toIntervalFormula B), cert.preCert.interp.IsFinite := by
  obtain ⟨ρ, fVal, hBase, ⟨S, hS, hPos⟩, ⟨S', hS', hNeg⟩⟩ := hSat
  exact ⟨buildIntervalSatCert φ B ρ fVal hB hS hS' hBase hPos hNeg,
    buildIntervalSatCert_isFinite φ B ρ fVal hB hS hS' hBase hPos hNeg⟩

/-- **Theorem 2, Part 2 (`thm:interval-certificate-param`, `main.tex:656-665`)**: under the same
interval satisfiability premise, `φ` is satisfiable (proved via Theorem 1
`satCert_implies_satisfiable`). -/
theorem interval_satisfiability {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (φ : UfliaProblem C F) (B : IntInterval) (hB : B.IsNonempty)
    (hSat : ∃ (ρ : C → ℤ) (fVal : F → ℤ → ℤ),
      φ.BaseSatisfiedBy B ρ fVal ∧
      (∃ S ⊆ φ.terms, φ.psi B .pos S ρ) ∧
      (∃ S' ⊆ φ.terms, φ.psi B .neg S' ρ)) :
    φ.IsSatisfiable := by
  obtain ⟨cert, _⟩ := interval_sat_cert φ B hB hSat
  exact (φ.toIntervalFormula_isSatisfiable_iff B).mp (satCert_implies_satisfiable cert)

end Papers.arxiv_2602_16335
