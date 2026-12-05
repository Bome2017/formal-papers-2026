module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshul Majumdar, "Constrained Nonnegative
   Gram Feasibility is $\exists\mathbb{R}$-Complete", arXiv:2603.19976,
   https://arxiv.org/abs/2603.19976v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2603_19976.Defs
public import Papers.arxiv_2603_19976.TokenParsers

import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time $\exists\mathbb{R}$ Membership of Constrained Gram Feasibility

Formalizes the polynomial-time many-one reduction from constrained nonnegative Gram feasibility
to the existential theory of the reals ($\exists\mathbb{R}$) in Proposition
`\label{prop:er-membership}` of *Constrained Nonnegative Gram Feasibility is
$\exists\mathbb{R}$-Complete* (`arXiv:2603.19976`):

1. **Linear-size polynomial translation** (`reduceGramToETRLinear`): encodes `H ∈ ℝ_+^{n × r}`
   via `n * r` nonnegative variables `H_{i, t}` and introduces `k + 1` auxiliary variables
   `z_0, ..., z_k` per affine constraint `∑_{ℓ < k} (p_ℓ / q_ℓ) W_{i_ℓ, j_ℓ} = p_0 / q_0`
   (`q_0 z_0 - p_0 = 0`, `q_ℓ z_{ℓ + 1} - p_ℓ ∑_{t < r} H_{i_ℓ, t} H_{j_ℓ, t} = 0`,
   `∑_{ℓ < k} z_{ℓ + 1} - z_0 = 0`) so that every integer polynomial coefficient is bounded by the
   input numerators and denominators (avoiding exponential common-denominator bit-length blowup).
2. **Equisatisfiability** (`isFeasibleInRank_iff_reduceGramToETRLinear`).
3. **Polynomial-time computability & $\exists\mathbb{R}$ membership**
   (`computableInPolyTime_reduceGramToETRLinear`, `constrainedGramFeasAnyRankLanguage_inER`,
   `constrainedGramFeasLanguage_inER`).

## Main declarations

- `reduceGramToETRLinear`, `isFeasibleInRank_iff_reduceGramToETRLinear`
- `computableInPolyTime_reduceGramToETRLinear`
- `constrainedGramFeasAnyRankLanguage_inER`, `constrainedGramFeasLanguage_inER`

## Source correspondence

- `02_background.tex` (Proposition `\label{prop:er-membership}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_19976

open Computability

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

/-! ### Variable indexing and linear-size $\exists\mathbb{R}$ translation -/

/-- Variable index `i * r + t` for factor entry `H_{i, t}` (`i < n`, `t < r`). -/
def gramEntryIndex (n r : ℕ) (i : Fin n) (t : Fin r) : ℕ :=
  i.val * r + t.val

lemma gramEntryIndex_lt {n r : ℕ} (i : Fin n) (t : Fin r) :
    gramEntryIndex n r i t < n * r := by
  dsimp only [gramEntryIndex]
  calc i.val * r + t.val < i.val * r + r := Nat.add_lt_add_left t.isLt _
    _ = (i.val + 1) * r := by ring
    _ ≤ n * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt i.isLt)

/-- Starting variable index for auxiliary variables of the next affine constraint after `prev`. -/
def affAuxOffset {n : ℕ} (r : ℕ) (prev : List (AffineGramConstraint n)) : ℕ :=
  n * r + (prev.map fun ac ↦ ac.terms.length + 1).sum

/-- Total number of real variables in `reduceGramToETRLinear P`. -/
def reduceGramToETRLinearTotalVars (P : RankedConstrainedGramInstance) : ℕ :=
  affAuxOffset P.rank P.inst.affineConstraints

lemma affAuxOffset_add_lt_totalVars (P : RankedConstrainedGramInstance)
    {cIdx u : ℕ} (hc : cIdx < P.inst.affineConstraints.length)
    (hu : u < P.inst.affineConstraints[cIdx].terms.length + 1) :
    affAuxOffset P.rank (P.inst.affineConstraints.take cIdx) + u <
      reduceGramToETRLinearTotalVars P := by
  dsimp only [reduceGramToETRLinearTotalVars, affAuxOffset]
  have hsplit : P.inst.affineConstraints =
      P.inst.affineConstraints.take cIdx ++
        (P.inst.affineConstraints[cIdx] :: P.inst.affineConstraints.drop (cIdx + 1)) := by
    rw [← List.drop_eq_getElem_cons hc, List.take_append_drop]
  conv_rhs => rw [hsplit]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

/-- Linear-size polynomial translation from `RankedConstrainedGramInstance` to `ETRInstance`,
introducing `k + 1` auxiliary variables `z_0, ..., z_k` per
affine constraint so every integer polynomial coefficient stays bounded by input numerators and
denominators. -/
def reduceGramToETRLinear (P : RankedConstrainedGramInstance) : ETRInstance :=
  let r := P.rank
  let n := P.inst.numRows
  let N := reduceGramToETRLinearTotalVars P
  let hVar (i : Fin n) (t : Fin r) : Fin N :=
    ⟨gramEntryIndex n r i t, lt_of_lt_of_le (gramEntryIndex_lt i t)
      (Nat.le_add_right (n * r) _)⟩
  let specEqs : List (PolyExpr N) :=
    P.inst.specifiedEntries.map fun e ↦
      ((List.finRange r).map fun t ↦
        ⟨(e.val.den : ℤ), [hVar e.row t, hVar e.col t]⟩) ++
        [⟨-e.val.num, []⟩]
  let affEqs : List (PolyExpr N) :=
    (List.finRange P.inst.affineConstraints.length).flatMap
      fun (cIdx : Fin P.inst.affineConstraints.length) ↦
        let ac := P.inst.affineConstraints[cIdx]
        let zVar (u : ℕ) (hu : u < ac.terms.length + 1) : Fin N :=
          ⟨affAuxOffset r (P.inst.affineConstraints.take cIdx) + u,
            affAuxOffset_add_lt_totalVars P cIdx.isLt hu⟩
        let rhsEq : PolyExpr N :=
          [⟨(ac.rhs.den : ℤ), [zVar 0 (by omega)]⟩, ⟨-ac.rhs.num, []⟩]
        let termEqs : List (PolyExpr N) :=
          (List.finRange ac.terms.length).map fun (ℓ : Fin ac.terms.length) ↦
            let t := ac.terms[ℓ]
            ⟨(t.coeff.den : ℤ), [zVar (ℓ.val + 1) (by omega)]⟩ ::
              ((List.finRange r).map fun s ↦ ⟨-t.coeff.num, [hVar t.row s, hVar t.col s]⟩)
        let sumEq : PolyExpr N :=
          ((List.finRange ac.terms.length).map fun (ℓ : Fin ac.terms.length) ↦
            ⟨1, [zVar (ℓ.val + 1) (by omega)]⟩) ++
          [⟨-1, [zVar 0 (by omega)]⟩]
        rhsEq :: (termEqs ++ [sumEq])
  let gePolys : List (PolyExpr N) :=
    (List.finRange n).flatMap fun i ↦
      (List.finRange r).map fun t ↦
        [⟨1, [hVar i t]⟩]
  { numVars := N
    eqPolys := specEqs ++ affEqs
    gePolys := gePolys }

/-! ### Soundness and completeness of `reduceGramToETRLinear` -/

private noncomputable def evalAuxVar {n r : ℕ} (H : Matrix (Fin n) (Fin r) ℝ) :
    List (AffineGramConstraint n) → ℕ → ℝ
  | [], _ => 0
  | ac :: rest, idx =>
    if idx0 : idx = 0 then (ac.rhs : ℝ)
    else if h : idx ≤ ac.terms.length then
      let t := ac.terms[idx - 1]'(by omega)
      (t.coeff : ℝ) * gramMatrix H t.row t.col
    else
      evalAuxVar H rest (idx - (ac.terms.length + 1))

private lemma evalAuxVar_append_add {n r : ℕ} (H : Matrix (Fin n) (Fin r) ℝ)
    (prev : List (AffineGramConstraint n)) (ac : AffineGramConstraint n)
    (rest : List (AffineGramConstraint n)) (u : ℕ) (hu : u < ac.terms.length + 1) :
    evalAuxVar H (prev ++ ac :: rest)
      ((prev.map fun c ↦ c.terms.length + 1).sum + u) =
      if hu0 : u = 0 then (ac.rhs : ℝ)
      else
        let t := ac.terms[u - 1]'(by omega)
        (t.coeff : ℝ) * gramMatrix H t.row t.col := by
  induction prev with
  | nil =>
    simp only [List.nil_append, List.map_nil, List.sum_nil, Nat.zero_add, evalAuxVar]
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hle : u ≤ ac.terms.length := by omega
      simp [hu0, hle]
  | cons p ps ih =>
    have hne0 : p.terms.length + 1 + (ps.map fun c ↦ c.terms.length + 1).sum + u ≠ 0 := by omega
    have hnle : ¬ (p.terms.length + 1 + (ps.map fun c ↦ c.terms.length + 1).sum + u ≤
        p.terms.length) := by omega
    simp only [List.cons_append, List.map_cons, List.sum_cons, evalAuxVar, hne0, hnle, ↓reduceDIte]
    have hsub : p.terms.length + 1 + (ps.map fun c ↦ c.terms.length + 1).sum + u -
          (p.terms.length + 1) = (ps.map fun c ↦ c.terms.length + 1).sum + u := by
      omega
    rw [hsub]
    exact ih

private lemma eval_gramInner {N r : ℕ} (x : Fin N → ℝ) (c : ℤ)
    (rowIdx colIdx : Fin r → Fin N) :
    PolyExpr.eval x ((List.finRange r).map fun t ↦ ⟨c, [rowIdx t, colIdx t]⟩) =
      (c : ℝ) * ∑ t : Fin r, x (rowIdx t) * x (colIdx t) := by
  have hsum : ∀ (l : List (Fin r)),
      PolyExpr.eval x (l.map fun t ↦ ⟨c, [rowIdx t, colIdx t]⟩) =
        (c : ℝ) * (l.map fun t ↦ x (rowIdx t) * x (colIdx t)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.map_nil, PolyExpr.eval_cons, PolyMonomial.eval_def,
        List.prod_cons, List.prod_nil, mul_one, ← mul_assoc, List.sum_cons, ih]
      ring
  rw [hsum, ← List.ofFn_eq_map, List.sum_ofFn]

private lemma isFeasibleInRank_imp_reduceGramToETRLinear (P : RankedConstrainedGramInstance)
    (h : P.inst.IsFeasibleInRank P.rank) : (reduceGramToETRLinear P).IsSatisfiable := by
  let r := P.rank
  let n := P.inst.numRows
  let N := reduceGramToETRLinearTotalVars P
  rcases h with ⟨H, hnn, hspec, haff⟩
  let x : Fin N → ℝ := fun v ↦
    if hv : v.val < n * r then
      have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at hv
      H ⟨v.val / r, (Nat.div_lt_iff_lt_mul hr).mpr hv⟩ ⟨v.val % r, Nat.mod_lt _ hr⟩
    else
      evalAuxVar H P.inst.affineConstraints (v.val - n * r)
  have hx_entry : ∀ (i : Fin n) (t : Fin r),
      x ⟨gramEntryIndex n r i t, lt_of_lt_of_le (gramEntryIndex_lt i t)
        (Nat.le_add_right (n * r) _)⟩ = H i t := by
    intro i t
    have hv : i.val * r + t.val < n * r := gramEntryIndex_lt i t
    have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at hv
    simp only [x, gramEntryIndex, hv, ↓reduceDIte]
    have hdiv : (i.val * r + t.val) / r = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt t.isLt, Nat.zero_add]
    have hmod : (i.val * r + t.val) % r = t.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.isLt]
    have hi_eq : (⟨(i.val * r + t.val) / r, (Nat.div_lt_iff_lt_mul hr).mpr hv⟩ : Fin n) = i :=
      Fin.ext hdiv
    have ht_eq : (⟨(i.val * r + t.val) % r, Nat.mod_lt _ hr⟩ : Fin r) = t :=
      Fin.ext hmod
    rw [hi_eq, ht_eq]
  have hx_aux : ∀ (cIdx : Fin P.inst.affineConstraints.length) (u : ℕ)
      (hu : u < P.inst.affineConstraints[cIdx].terms.length + 1),
      x ⟨affAuxOffset r (P.inst.affineConstraints.take cIdx) + u,
        affAuxOffset_add_lt_totalVars P cIdx.isLt hu⟩ =
        if hu0 : u = 0 then (P.inst.affineConstraints[cIdx].rhs : ℝ)
        else
          let t := P.inst.affineConstraints[cIdx].terms[u - 1]'(by omega)
          (t.coeff : ℝ) * gramMatrix H t.row t.col := by
    intro cIdx u hu
    have hge : ¬ (affAuxOffset r (P.inst.affineConstraints.take cIdx) + u < n * r) := by
      dsimp only [affAuxOffset, n, r]; omega
    simp only [x, hge, ↓reduceDIte]
    have hsub : affAuxOffset r (P.inst.affineConstraints.take cIdx) + u - n * r =
        ((P.inst.affineConstraints.take cIdx).map fun c ↦ c.terms.length + 1).sum + u := by
      dsimp only [affAuxOffset, n, r]; omega
    rw [hsub]
    have hdrop : P.inst.affineConstraints.drop cIdx.val =
        P.inst.affineConstraints[cIdx.val] :: P.inst.affineConstraints.drop (cIdx.val + 1) :=
      List.drop_eq_getElem_cons cIdx.isLt
    have hsplit : P.inst.affineConstraints =
        P.inst.affineConstraints.take cIdx.val ++
          (P.inst.affineConstraints[cIdx.val] ::
            P.inst.affineConstraints.drop (cIdx.val + 1)) := by
      rw [← hdrop, List.take_append_drop]
    conv_lhs => arg 2; rw [hsplit]
    exact evalAuxVar_append_add H _ _ _ u hu
  dsimp only [r, n] at hx_entry hx_aux
  rw [ETRInstance.isSatisfiable_iff]
  unfold reduceGramToETRLinear
  dsimp only
  refine ⟨x, ?_, ?_⟩
  · intro p hp
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · rw [List.mem_map] at hp
      rcases hp with ⟨e, he, rfl⟩
      rw [PolyExpr.eval_append, eval_gramInner]
      simp only [PolyExpr.eval_cons, PolyExpr.eval_nil, PolyMonomial.eval_def, List.map_nil,
        List.prod_nil, mul_one, add_zero]
      have hsum_gram : (∑ t : Fin r, x ⟨gramEntryIndex n r e.row t,
            lt_of_lt_of_le (gramEntryIndex_lt e.row t) (Nat.le_add_right (n * r) _)⟩ *
          x ⟨gramEntryIndex n r e.col t,
            lt_of_lt_of_le (gramEntryIndex_lt e.col t) (Nat.le_add_right (n * r) _)⟩) =
          gramMatrix H e.row e.col := by
        simp only [hx_entry, n, r]; rfl
      rw [hsum_gram, hspec e he, Rat.cast_def]
      have hden : (e.val.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr e.val.den_nz
      field_simp [hden]
      simp only [Int.cast_neg, Int.cast_natCast]
      ring
    · rw [List.mem_flatMap] at hp
      rcases hp with ⟨cIdx, _, hp⟩
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | ⟨ℓ, _, rfl⟩ | rfl
      · have hx0 := hx_aux cIdx 0 (Nat.zero_lt_succ _)
        simp only [Nat.add_zero, ↓reduceDIte] at hx0
        simp only [PolyExpr.eval_cons, PolyExpr.eval_nil, PolyMonomial.eval_def, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, add_zero, hx0, Rat.cast_def]
        have hden : (P.inst.affineConstraints[cIdx].rhs.den : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr P.inst.affineConstraints[cIdx].rhs.den_nz
        field_simp [hden]
        simp only [Int.cast_neg, Int.cast_natCast]
        ring
      · simp only [PolyExpr.eval_cons, PolyMonomial.eval_def, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, eval_gramInner, hx_entry,
          ← gramMatrix_apply]
        rw [hx_aux cIdx (ℓ.val + 1) (Nat.add_lt_add_right ℓ.isLt 1)]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel,
          Fin.getElem_fin, Rat.cast_def]
        have hden : (P.inst.affineConstraints[cIdx].terms[ℓ].coeff.den : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr P.inst.affineConstraints[cIdx].terms[ℓ].coeff.den_nz
        field_simp [hden]
        simp only [Int.cast_neg, Int.cast_natCast]
        ring
      · rw [PolyExpr.eval_append]
        have hterms_sum :
            PolyExpr.eval x ((List.finRange P.inst.affineConstraints[cIdx].terms.length).map
              fun ℓ ↦ ⟨1,
                [⟨affAuxOffset P.rank (P.inst.affineConstraints.take cIdx) + (ℓ.val + 1),
                  affAuxOffset_add_lt_totalVars P cIdx.isLt
                    (Nat.add_lt_add_right ℓ.isLt 1)⟩]⟩) =
            (P.inst.affineConstraints[cIdx].terms.map
              fun t ↦ (t.coeff : ℝ) * gramMatrix H t.row t.col).sum := by
          have h1 : ∀ (l : List (Fin P.inst.affineConstraints[cIdx].terms.length)),
              PolyExpr.eval x (l.map fun ℓ ↦
                ⟨1, [⟨affAuxOffset P.rank (P.inst.affineConstraints.take cIdx) + (ℓ.val + 1),
                  affAuxOffset_add_lt_totalVars P cIdx.isLt
                    (Nat.add_lt_add_right ℓ.isLt 1)⟩]⟩) =
              (l.map fun ℓ ↦
                let t := P.inst.affineConstraints[cIdx].terms[ℓ]
                (t.coeff : ℝ) * gramMatrix H t.row t.col).sum := by
            intro l
            induction l with
            | nil => simp
            | cons ℓ ls ih =>
              simp only [List.map_cons, List.map_nil, PolyExpr.eval_cons, PolyMonomial.eval_def,
                List.prod_cons, List.prod_nil, mul_one, Int.cast_one, one_mul, List.sum_cons, ih]
              rw [hx_aux cIdx (ℓ.val + 1) (Nat.add_lt_add_right ℓ.isLt 1)]
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                Nat.add_sub_cancel]
              rfl
          rw [h1]
          have hfin_eq : ∀ (ts : List (AffineGramTerm P.inst.numRows)),
              ((List.finRange ts.length).map fun ℓ ↦
                (ts[ℓ].coeff : ℝ) * gramMatrix H ts[ℓ].row ts[ℓ].col) =
              ts.map fun t ↦ (t.coeff : ℝ) * gramMatrix H t.row t.col := by
            intro ts
            induction ts with
            | nil => rfl
            | cons t ts ih =>
              simp only [List.length_cons, List.finRange_succ, List.map_cons, List.map_map,
                Function.comp_def, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero,
                Fin.val_succ, List.getElem_cons_succ]
              congr 1
          rw [hfin_eq]
        rw [hterms_sum]
        have hx0 := hx_aux cIdx 0 (Nat.zero_lt_succ _)
        simp only [Nat.add_zero, ↓reduceDIte] at hx0
        have haff_c :
            (P.inst.affineConstraints[cIdx].terms.map
              fun t ↦ (t.coeff : ℝ) * gramMatrix H t.row t.col).sum =
            (P.inst.affineConstraints[cIdx].rhs : ℝ) :=
          haff _ (List.getElem_mem cIdx.isLt)
        simp only [PolyExpr.eval_cons, PolyExpr.eval_nil, PolyMonomial.eval_def, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, Int.cast_neg, Int.cast_one,
          neg_mul, one_mul, add_zero, hx0, haff_c]
        ring
  · intro q hq
    simp only [List.mem_flatMap, List.mem_map] at hq
    rcases hq with ⟨i, _, t, _, rfl⟩
    simp only [PolyExpr.eval_cons, PolyExpr.eval_nil, PolyMonomial.eval_def, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, Int.cast_one, one_mul, add_zero,
      hx_entry]
    exact hnn i t

private lemma reduceGramToETRLinear_imp_isFeasibleInRank (P : RankedConstrainedGramInstance)
    (h : (reduceGramToETRLinear P).IsSatisfiable) : P.inst.IsFeasibleInRank P.rank := by
  let r := P.rank
  let n := P.inst.numRows
  let N := reduceGramToETRLinearTotalVars P
  rcases h with ⟨x0, heq0, hge0⟩
  let x : Fin N → ℝ := x0
  have heq : ∀ p ∈ (reduceGramToETRLinear P).eqPolys, PolyExpr.eval x p = 0 := heq0
  have hge : ∀ q ∈ (reduceGramToETRLinear P).gePolys, 0 ≤ PolyExpr.eval x q := hge0
  dsimp only [reduceGramToETRLinear] at heq hge
  let H : Matrix (Fin n) (Fin r) ℝ := fun i t ↦
    x ⟨gramEntryIndex n r i t, lt_of_lt_of_le (gramEntryIndex_lt i t)
      (Nat.le_add_right (n * r) _)⟩
  rw [ConstrainedGramInstance.isFeasibleInRank_iff]
  · refine ⟨H, ?_, ?_, ?_⟩
    · intro i t
      have h0 := hge _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩⟩)
      simp only [PolyExpr.eval_cons, PolyExpr.eval_nil, PolyMonomial.eval_def, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, Int.cast_one, one_mul, add_zero] at h0
      exact h0
    · intro e he
      have h0 := heq _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))
      rw [PolyExpr.eval_append, eval_gramInner] at h0
      simp only [PolyExpr.eval_cons, PolyExpr.eval_nil, PolyMonomial.eval_def,
        List.map_nil, List.prod_nil, mul_one, Int.cast_neg, add_zero] at h0
      have hsum_gram : (∑ t : Fin r,
          x ⟨gramEntryIndex n r e.row t, lt_of_lt_of_le (gramEntryIndex_lt e.row t)
            (Nat.le_add_right (n * r) _)⟩ *
          x ⟨gramEntryIndex n r e.col t, lt_of_lt_of_le (gramEntryIndex_lt e.col t)
            (Nat.le_add_right (n * r) _)⟩) = gramMatrix H e.row e.col := rfl
      rw [hsum_gram] at h0
      have hden : (e.val.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr e.val.den_nz
      rw [Rat.cast_def]
      field_simp [hden] at h0 ⊢
      simp only [Int.cast_natCast] at h0
      nlinarith
    · intro ac hac
      obtain ⟨cIdx, hcIdx⟩ := List.mem_iff_getElem.mp hac
      let cFin : Fin P.inst.affineConstraints.length := ⟨cIdx, hcIdx.1⟩
      have hsub : ∀ p ∈
          (let ac := P.inst.affineConstraints[cFin]
           let zVar (u : ℕ) (hu : u < ac.terms.length + 1) :
               Fin N :=
             ⟨affAuxOffset r (P.inst.affineConstraints.take cFin) + u,
               affAuxOffset_add_lt_totalVars P cFin.isLt hu⟩
           let rhsEq : PolyExpr N :=
             [⟨(ac.rhs.den : ℤ), [zVar 0 (by omega)]⟩, ⟨-ac.rhs.num, []⟩]
           let termEqs : List (PolyExpr N) :=
             (List.finRange ac.terms.length).map fun ℓ ↦
               let t := ac.terms[ℓ]
               ⟨(t.coeff.den : ℤ), [zVar (ℓ.val + 1) (Nat.add_lt_add_right ℓ.isLt 1)]⟩ ::
                 ((List.finRange r).map fun s ↦
                   ⟨-t.coeff.num,
                     [⟨gramEntryIndex n r t.row s, lt_of_lt_of_le (gramEntryIndex_lt t.row s)
                        (Nat.le_add_right (n * r) _)⟩,
                      ⟨gramEntryIndex n r t.col s, lt_of_lt_of_le (gramEntryIndex_lt t.col s)
                        (Nat.le_add_right (n * r) _)⟩]⟩)
           let sumEq : PolyExpr N :=
             ((List.finRange ac.terms.length).map fun ℓ ↦
               ⟨1, [zVar (ℓ.val + 1) (Nat.add_lt_add_right ℓ.isLt 1)]⟩) ++
             [⟨-1, [zVar 0 (by omega)]⟩]
           rhsEq :: (termEqs ++ [sumEq])),
          PolyExpr.eval x p = 0 := by
        intro p hp
        exact heq p (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨cFin, List.mem_finRange cFin, hp⟩))
      have hz0 : x ⟨affAuxOffset r (P.inst.affineConstraints.take cFin),
          affAuxOffset_add_lt_totalVars P cFin.isLt (Nat.zero_lt_succ _)⟩ =
          (P.inst.affineConstraints[cFin].rhs : ℝ) := by
        have h0 := hsub _ (List.mem_cons_self ..)
        change PolyExpr.eval x
          [⟨(P.inst.affineConstraints[cFin].rhs.den : ℤ),
             [⟨affAuxOffset r (P.inst.affineConstraints.take cFin) + 0,
                affAuxOffset_add_lt_totalVars P cFin.isLt (Nat.zero_lt_succ _)⟩]⟩,
           ⟨-P.inst.affineConstraints[cFin].rhs.num, []⟩] = 0 at h0
        simp only [PolyExpr.eval_cons, PolyExpr.eval_nil, PolyMonomial.eval_def, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, Int.cast_neg, add_zero] at h0
        have hden : (P.inst.affineConstraints[cFin].rhs.den : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr P.inst.affineConstraints[cFin].rhs.den_nz
        rw [Rat.cast_def]
        field_simp [hden] at h0 ⊢
        simp only [Int.cast_natCast] at h0
        nlinarith
      have hz_term : ∀ ℓ : Fin P.inst.affineConstraints[cFin].terms.length,
          x ⟨affAuxOffset r (P.inst.affineConstraints.take cFin) + (ℓ.val + 1),
            affAuxOffset_add_lt_totalVars P cFin.isLt (Nat.add_lt_add_right ℓ.isLt 1)⟩ =
            (P.inst.affineConstraints[cFin].terms[ℓ].coeff : ℝ) *
              gramMatrix H P.inst.affineConstraints[cFin].terms[ℓ].row
                P.inst.affineConstraints[cFin].terms[ℓ].col := by
        intro ℓ
        have h0 := hsub _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map.mpr ⟨ℓ, List.mem_finRange ℓ, rfl⟩)))
        change PolyExpr.eval x
          (⟨(P.inst.affineConstraints[cFin].terms[ℓ].coeff.den : ℤ),
             [⟨affAuxOffset r (P.inst.affineConstraints.take cFin) + (ℓ.val + 1),
                affAuxOffset_add_lt_totalVars P cFin.isLt (Nat.add_lt_add_right ℓ.isLt 1)⟩]⟩ ::
           ((List.finRange r).map fun s ↦
             ⟨-P.inst.affineConstraints[cFin].terms[ℓ].coeff.num,
               [⟨gramEntryIndex n r P.inst.affineConstraints[cFin].terms[ℓ].row s,
                  lt_of_lt_of_le (gramEntryIndex_lt _ s) (Nat.le_add_right (n * r) _)⟩,
                ⟨gramEntryIndex n r P.inst.affineConstraints[cFin].terms[ℓ].col s,
                  lt_of_lt_of_le (gramEntryIndex_lt _ s) (Nat.le_add_right (n * r) _)⟩]⟩)) =
          0 at h0
        simp only [PolyExpr.eval_cons, PolyMonomial.eval_def, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, eval_gramInner, Int.cast_neg] at h0
        have hsum_gram : (∑ s : Fin r,
            x ⟨gramEntryIndex n r P.inst.affineConstraints[cFin].terms[ℓ].row s,
              lt_of_lt_of_le (gramEntryIndex_lt _ s) (Nat.le_add_right (n * r) _)⟩ *
            x ⟨gramEntryIndex n r P.inst.affineConstraints[cFin].terms[ℓ].col s,
              lt_of_lt_of_le (gramEntryIndex_lt _ s) (Nat.le_add_right (n * r) _)⟩) =
            gramMatrix H P.inst.affineConstraints[cFin].terms[ℓ].row
              P.inst.affineConstraints[cFin].terms[ℓ].col := rfl
        rw [hsum_gram] at h0
        have hden : (P.inst.affineConstraints[cFin].terms[ℓ].coeff.den : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr P.inst.affineConstraints[cFin].terms[ℓ].coeff.den_nz
        rw [Rat.cast_def]
        field_simp [hden] at h0 ⊢
        simp only [Int.cast_natCast] at h0
        nlinarith
      have hsum0 := hsub _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_singleton.mpr rfl)))
      change PolyExpr.eval x
        (((List.finRange P.inst.affineConstraints[cFin].terms.length).map fun ℓ ↦
           ⟨1, [⟨affAuxOffset r (P.inst.affineConstraints.take cFin) + (ℓ.val + 1),
                  affAuxOffset_add_lt_totalVars P cFin.isLt
                    (Nat.add_lt_add_right ℓ.isLt 1)⟩]⟩) ++
         [⟨-1, [⟨affAuxOffset r (P.inst.affineConstraints.take cFin) + 0,
                 affAuxOffset_add_lt_totalVars P cFin.isLt (by omega)⟩]⟩]) = 0 at hsum0
      rw [PolyExpr.eval_append] at hsum0
      simp only [PolyExpr.eval_cons, PolyExpr.eval_nil, PolyMonomial.eval_def, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul, add_zero] at hsum0
      rw [hz0] at hsum0
      have hterms_eq :
          PolyExpr.eval x ((List.finRange P.inst.affineConstraints[cFin].terms.length).map
            fun ℓ ↦ ⟨1, [⟨affAuxOffset r (P.inst.affineConstraints.take cFin) + (ℓ.val + 1),
              affAuxOffset_add_lt_totalVars P cFin.isLt
                (Nat.add_lt_add_right ℓ.isLt 1)⟩]⟩) =
          (P.inst.affineConstraints[cFin].terms.map
            fun t ↦ (t.coeff : ℝ) * gramMatrix H t.row t.col).sum := by
        have h1 : ∀ (l : List (Fin P.inst.affineConstraints[cFin].terms.length)),
            PolyExpr.eval x (l.map fun ℓ ↦
              ⟨1, [⟨affAuxOffset r (P.inst.affineConstraints.take cFin) + (ℓ.val + 1),
                affAuxOffset_add_lt_totalVars P cFin.isLt
                  (Nat.add_lt_add_right ℓ.isLt 1)⟩]⟩) =
            (l.map fun ℓ ↦
              let t := P.inst.affineConstraints[cFin].terms[ℓ]
              (t.coeff : ℝ) * gramMatrix H t.row t.col).sum := by
          intro l
          induction l with
          | nil => simp
          | cons ℓ ls ih =>
            simp only [List.map_cons, List.map_nil, PolyExpr.eval_cons, PolyMonomial.eval_def,
              List.prod_cons, List.prod_nil, mul_one, Int.cast_one, one_mul, List.sum_cons, ih,
              hz_term ℓ]
        have hfin_map : ∀ (ts : List (AffineGramTerm P.inst.numRows))
            (g : AffineGramTerm P.inst.numRows → ℝ),
            ((List.finRange ts.length).map fun ℓ ↦ g ts[ℓ]) = ts.map g := by
          intro ts g
          induction ts with
          | nil => rfl
          | cons t ts ih =>
            simp only [List.length_cons, List.finRange_succ, List.map_cons, List.map_map,
              Function.comp_def, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero,
              Fin.val_succ, List.getElem_cons_succ]
            congr 1
        rw [h1, hfin_map P.inst.affineConstraints[cFin].terms
          (fun t ↦ (t.coeff : ℝ) * gramMatrix H t.row t.col)]
      rw [hterms_eq] at hsum0
      clear heq hge hsub
      have hget : P.inst.affineConstraints[cFin.val] = ac := hcIdx.2
      simp only [Fin.getElem_fin, hget] at hsum0
      linarith

/-- Equisatisfiability of a ranked constrained Gram instance `P` and the linear existential
theory of the reals instance `reduceGramToETRLinear P`. -/
theorem isFeasibleInRank_iff_reduceGramToETRLinear (P : RankedConstrainedGramInstance) :
    P.inst.IsFeasibleInRank P.rank ↔ (reduceGramToETRLinear P).IsSatisfiable :=
  ⟨isFeasibleInRank_imp_reduceGramToETRLinear P,
   reduceGramToETRLinear_imp_isFeasibleInRank P⟩

/-! ### Bit-level polynomial-time compiler for `reduceGramToETRLinear` -/

/-- Sign bit of `-q.num` computed from the sign bit and numerator magnitude of `q : ℚ`. -/
def negateRatSignBit (sign numAbs : ℕ) : ℕ :=
  if sign = 1 then 0 else if numAbs = 0 then 0 else 1

lemma negateRatSignBit_spec (q : ℚ) :
    negateRatSignBit (if q < 0 then 1 else 0) q.num.natAbs =
      if (-q.num) < 0 then 1 else 0 := by
  dsimp only [negateRatSignBit]
  have hden : (0 : ℚ) < q.den := Nat.cast_pos.mpr q.pos
  have hq : (q.num : ℚ) / q.den = q := Rat.num_div_den q
  rcases lt_trichotomy q 0 with hlt | rfl | hgt
  · have hnum_q : (q.num : ℚ) < 0 := by
      have : (q.num : ℚ) / q.den < 0 := hq.symm ▸ hlt
      exact (div_neg_iff.mp this).resolve_left (fun h ↦ by linarith) |>.1
    have hnum : q.num < 0 := Int.cast_lt.mp hnum_q
    have hnot : ¬ (-q.num < 0) := by omega
    simp [hlt, le_of_lt hlt]
  · simp
  · have hnum_q : (0 : ℚ) < q.num := by
      have : (0 : ℚ) < (q.num : ℚ) / q.den := hq.symm ▸ hgt
      exact (div_pos_iff.mp this).resolve_right (fun h ↦ by linarith) |>.1
    have hnum : 0 < q.num := Int.cast_lt.mp hnum_q
    have hnotlt : ¬ (q < 0) := not_lt_of_gt hgt
    have hne0 : q.num.natAbs ≠ 0 := by omega
    have hneg : -q.num < 0 := by omega
    simp [hnotlt, hne0, hgt]

private lemma negateRatSignBit_computableInPolyTime :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p ↦ negateRatSignBit p.1 p.2) := by
  dsimp only [negateRatSignBit]
  let u2 := encodeProdList unaryUnit unaryUnit
  have h1 : ComputableInPolyTime u2 encodeBool (fun p : ℕ × ℕ ↦ decide (p.1 = 1)) :=
    ((computableInPolyTime_fst unaryUnit unaryUnit).prodMk
      (computableInPolyTime_const u2 unaryUnit 1)).comp
      computableInPolyTime_eq_unary
  have h2 : ComputableInPolyTime u2 encodeBool (fun p : ℕ × ℕ ↦ decide (p.2 = 0)) :=
    ((computableInPolyTime_snd unaryUnit unaryUnit).prodMk
      (computableInPolyTime_const u2 unaryUnit 0)).comp
      computableInPolyTime_eq_unary
  exact (h1.ite (computableInPolyTime_const u2 unaryUnit 0)
    (h2.ite (computableInPolyTime_const u2 unaryUnit 0)
      (computableInPolyTime_const u2 unaryUnit 1))).of_eq fun p ↦ by simp

private lemma encodeSignedInt_def (c : ℤ) :
    encodeSignedInt c =
      encodeUnaryNat (if c < 0 then 1 else 0) ++ encodeBinaryNatToken c.natAbs := rfl

lemma negateRatSignBit_bitLen_spec (q : ℚ) :
    negateRatSignBit (if q < 0 then 1 else 0) (encodeBinaryNat q.num.natAbs).length =
      if (-q.num) < 0 then 1 else 0 := by
  have h0 : ((encodeBinaryNat q.num.natAbs).length = 0) ↔ q.num.natAbs = 0 := by
    rw [List.length_eq_zero_iff]
    exact ⟨fun h ↦ encodeBinaryNat_injective (h.trans encodeBinaryNat_zero.symm),
      fun h ↦ by rw [h, encodeBinaryNat_zero]⟩
  rw [← negateRatSignBit_spec q]
  dsimp only [negateRatSignBit]
  simp only [h0]

/-- Extract `encodeSignedInt (q.den : ℤ)` from `encodeRatTokens q` starting at `rPos` in `L`. -/
def ratDenSignedBits (L : List Bool) (rPos : ℕ) : List Bool :=
  encodeUnaryNat 0 ++ readBinaryTokenRaw L (stepBinaryToken L (skipUnaryTokens L rPos 1))

/-- Definitional unfolding of `ratDenSignedBits`. -/
theorem ratDenSignedBits_def (L : List Bool) (rPos : ℕ) :
    ratDenSignedBits L rPos =
      encodeUnaryNat 0 ++
        readBinaryTokenRaw L (stepBinaryToken L (skipUnaryTokens L rPos 1)) := rfl

/-- `ratDenSignedBits` is computable in polynomial time. -/
theorem ratDenSignedBits_computableInPolyTime :
    ComputableInPolyTime PairBitsNat BitsEnc (fun p ↦ ratDenSignedBits p.1 p.2) := by
  have hNumPos : ComputableInPolyTime PairBitsNat unaryUnit
      (fun p ↦ skipUnaryTokens p.1 p.2 1) :=
    ((computableInPolyTime_id PairBitsNat).prodMk (pconst 1)).comp
      skipUnaryTokens_computableInPolyTime
  have hDenPos : ComputableInPolyTime PairBitsNat unaryUnit
      (fun p ↦ stepBinaryToken p.1 (skipUnaryTokens p.1 p.2 1)) :=
    (pfst.prodMk hNumPos).comp stepBinaryToken_computableInPolyTime
  have hDenTok : ComputableInPolyTime PairBitsNat BitsEnc
      (fun p ↦ readBinaryTokenRaw p.1 (stepBinaryToken p.1 (skipUnaryTokens p.1 p.2 1))) :=
    (pfst.prodMk hDenPos).comp readBinaryTokenRaw_computableInPolyTime
  exact appendBits_computableInPolyTime (pconst (encodeUnaryNat 0)) hDenTok

/-- Correctness of `ratDenSignedBits` at an exact `encodeRatTokens` boundary `pre.length`. -/
theorem ratDenSignedBits_encodeRatTokens_append (pre : List Bool) (q : ℚ) (rest : List Bool) :
    ratDenSignedBits (pre ++ (encodeRatTokens q ++ rest)) pre.length =
      encodeSignedInt (q.den : ℤ) := by
  rw [ratDenSignedBits_def, encodeRatTokens_def]
  set s := if q < 0 then 1 else 0
  have h1 : pre ++ ((encodeUnaryNat s ++ encodeBinaryNatToken q.num.natAbs ++
      encodeBinaryNatToken q.den) ++ rest) =
      pre ++ (encodeUnaryNat s ++
        (encodeBinaryNatToken q.num.natAbs ++ (encodeBinaryNatToken q.den ++ rest))) := by
    simp [List.append_assoc]
  have h2 : pre ++ (encodeUnaryNat s ++
      (encodeBinaryNatToken q.num.natAbs ++ (encodeBinaryNatToken q.den ++ rest))) =
      (pre ++ encodeUnaryNat s) ++
        (encodeBinaryNatToken q.num.natAbs ++ (encodeBinaryNatToken q.den ++ rest)) := by
    simp [List.append_assoc]
  have h3 : (pre ++ encodeUnaryNat s) ++
      (encodeBinaryNatToken q.num.natAbs ++ (encodeBinaryNatToken q.den ++ rest)) =
      (pre ++ encodeUnaryNat s ++ encodeBinaryNatToken q.num.natAbs) ++
        (encodeBinaryNatToken q.den ++ rest) := by
    simp [List.append_assoc]
  have hlen1 : pre.length + s + 1 = (pre ++ encodeUnaryNat s).length := by
    simp [length_encodeUnaryNat]; omega
  rw [h1, skipUnaryTokens_one_encodeUnaryNat, hlen1, h2,
    stepBinaryToken_encodeBinaryNatToken_append, h3,
    readBinaryTokenRaw_encodeBinaryNatToken_append]
  simp [encodeSignedInt_def, show ¬ ((q.den : ℤ) < 0) by omega]

/-- Extract `encodeSignedInt (-q.num)` from `encodeRatTokens q` starting at `rPos` in `L`. -/
def ratNegNumSignedBits (L : List Bool) (rPos : ℕ) : List Bool :=
  let numPos := skipUnaryTokens L rPos 1
  let sign := negateRatSignBit (readUnaryToken L rPos) (binaryTokenBitLen L numPos)
  encodeUnaryNat sign ++ readBinaryTokenRaw L numPos

/-- Definitional unfolding of `ratNegNumSignedBits`. -/
theorem ratNegNumSignedBits_def (L : List Bool) (rPos : ℕ) :
    ratNegNumSignedBits L rPos =
      let numPos := skipUnaryTokens L rPos 1
      let sign := negateRatSignBit (readUnaryToken L rPos) (binaryTokenBitLen L numPos)
      encodeUnaryNat sign ++ readBinaryTokenRaw L numPos := rfl

/-- `ratNegNumSignedBits` is computable in polynomial time. -/
theorem ratNegNumSignedBits_computableInPolyTime :
    ComputableInPolyTime PairBitsNat BitsEnc (fun p ↦ ratNegNumSignedBits p.1 p.2) := by
  have hNumPos : ComputableInPolyTime PairBitsNat unaryUnit
      (fun p ↦ skipUnaryTokens p.1 p.2 1) :=
    ((computableInPolyTime_id PairBitsNat).prodMk (pconst 1)).comp
      skipUnaryTokens_computableInPolyTime
  have hSignIn : ComputableInPolyTime PairBitsNat unaryUnit
      (fun p ↦ readUnaryToken p.1 p.2) :=
    readUnaryToken_computableInPolyTime
  have hBitLen : ComputableInPolyTime PairBitsNat unaryUnit
      (fun p ↦ binaryTokenBitLen p.1 (skipUnaryTokens p.1 p.2 1)) :=
    (pfst.prodMk hNumPos).comp binaryTokenBitLen_computableInPolyTime
  have hSignOut : ComputableInPolyTime PairBitsNat BitsEnc
      (fun p ↦ encodeUnaryNat (negateRatSignBit (readUnaryToken p.1 p.2)
        (binaryTokenBitLen p.1 (skipUnaryTokens p.1 p.2 1)))) :=
    ((hSignIn.prodMk hBitLen).comp negateRatSignBit_computableInPolyTime).comp
      encodeUnaryNat_computableInPolyTime
  have hNumTok : ComputableInPolyTime PairBitsNat BitsEnc
      (fun p ↦ readBinaryTokenRaw p.1 (skipUnaryTokens p.1 p.2 1)) :=
    (pfst.prodMk hNumPos).comp readBinaryTokenRaw_computableInPolyTime
  exact appendBits_computableInPolyTime hSignOut hNumTok

/-- Correctness of `ratNegNumSignedBits` at an exact `encodeRatTokens` boundary `pre.length`. -/
theorem ratNegNumSignedBits_encodeRatTokens_append (pre : List Bool) (q : ℚ) (rest : List Bool) :
    ratNegNumSignedBits (pre ++ (encodeRatTokens q ++ rest)) pre.length =
      encodeSignedInt (-q.num) := by
  rw [ratNegNumSignedBits_def, encodeRatTokens_def]
  dsimp only
  set s := if q < 0 then 1 else 0
  have h1 : pre ++ ((encodeUnaryNat s ++ encodeBinaryNatToken q.num.natAbs ++
      encodeBinaryNatToken q.den) ++ rest) =
      pre ++ (encodeUnaryNat s ++
        (encodeBinaryNatToken q.num.natAbs ++ (encodeBinaryNatToken q.den ++ rest))) := by
    simp [List.append_assoc]
  have h2 : pre ++ (encodeUnaryNat s ++
      (encodeBinaryNatToken q.num.natAbs ++ (encodeBinaryNatToken q.den ++ rest))) =
      (pre ++ encodeUnaryNat s) ++
        (encodeBinaryNatToken q.num.natAbs ++ (encodeBinaryNatToken q.den ++ rest)) := by
    simp [List.append_assoc]
  have hlen1 : pre.length + s + 1 = (pre ++ encodeUnaryNat s).length := by
    simp [length_encodeUnaryNat]; omega
  rw [h1, readUnaryToken_encodeUnaryNat_append, skipUnaryTokens_one_encodeUnaryNat, hlen1, h2,
    binaryTokenBitLen_encodeBinaryNatToken_append,
    readBinaryTokenRaw_encodeBinaryNatToken_append]
  dsimp only [s]
  rw [negateRatSignBit_bitLen_spec]
  simp [encodeSignedInt_def]

/-- Advance `pos` past one encoded `AffineGramConstraint` (`k`, `k` `(row, col, q)` terms,
and `rhs` rational). -/
def stepAffineBits (L : List Bool) (pos : ℕ) : ℕ :=
  let k := readUnaryToken L pos
  stepRatTokens L (skipGramPairRats L (skipUnaryTokens L pos 1) k)

/-- Definitional unfolding of `stepAffineBits`. -/
theorem stepAffineBits_def (L : List Bool) (pos : ℕ) :
    stepAffineBits L pos =
      let k := readUnaryToken L pos
      stepRatTokens L (skipGramPairRats L (skipUnaryTokens L pos 1) k) := rfl

private lemma stepAffineBits_le_add (L : List Bool) (pos : ℕ) :
    stepAffineBits L pos ≤ pos + (7 * L.length ^ 2 + 13 * L.length + 6) := by
  dsimp only [stepAffineBits]
  set k := readUnaryToken L pos
  have hk : k ≤ L.length := readUnaryToken_le_length L pos
  have h1 := skipUnaryTokens_le_add L pos 1
  have h2 := skipGramPairRats_le_add L (skipUnaryTokens L pos 1) k
  have h3 := stepRatTokens_le_add L (skipGramPairRats L (skipUnaryTokens L pos 1) k)
  have hmul : k * (7 * L.length + 7) ≤ L.length * (7 * L.length + 7) :=
    Nat.mul_le_mul_right _ hk
  have hsq : L.length * (7 * L.length + 7) = 7 * L.length ^ 2 + 7 * L.length := by ring
  omega

private lemma stepAffineBits_computableInPolyTime :
    ComputableInPolyTime PairBitsNat unaryUnit (fun p ↦ stepAffineBits p.1 p.2) := by
  have hK : ComputableInPolyTime PairBitsNat unaryUnit (fun p ↦ readUnaryToken p.1 p.2) :=
    readUnaryToken_computableInPolyTime
  have hP1 : ComputableInPolyTime PairBitsNat unaryUnit
      (fun p ↦ skipUnaryTokens p.1 p.2 1) :=
    ((computableInPolyTime_id PairBitsNat).prodMk (pconst 1)).comp
      skipUnaryTokens_computableInPolyTime
  have hP2 : ComputableInPolyTime PairBitsNat unaryUnit
      (fun p ↦ skipGramPairRats p.1 (skipUnaryTokens p.1 p.2 1) (readUnaryToken p.1 p.2)) :=
    ((pfst.prodMk hP1).prodMk hK).comp skipGramPairRats_computableInPolyTime
  exact (pfst.prodMk hP2).comp stepRatTokens_computableInPolyTime

/-- Advance `(pos, termSum)` across `cIdx` encoded `AffineGramConstraint` records starting at
`aStart`, where each constraint has `k + 1` auxiliary variables. -/
def scanAffineAt (L : List Bool) (aStart cIdx : ℕ) : ℕ × ℕ :=
  Nat.iterate
    (fun st : ℕ × ℕ ↦
      let k := readUnaryToken L st.1
      (stepAffineBits L st.1, st.2 + (k + 1)))
    cIdx (aStart, 0)

private lemma scanAffineAt_zero (L : List Bool) (aStart : ℕ) :
    scanAffineAt L aStart 0 = (aStart, 0) := rfl

private lemma scanAffineAt_succ_right (L : List Bool) (aStart cIdx : ℕ) :
    scanAffineAt L aStart (cIdx + 1) =
      let st := scanAffineAt L aStart cIdx
      let k := readUnaryToken L st.1
      (stepAffineBits L st.1, st.2 + (k + 1)) :=
  Function.iterate_succ_apply' _ cIdx (aStart, 0)

private lemma scanAffineAt_bounds (L : List Bool) (aStart j : ℕ) :
    (scanAffineAt L aStart j).1 ≤
        aStart + j * (7 * L.length ^ 2 + 13 * L.length + 6) ∧
      (scanAffineAt L aStart j).2 ≤ j * (L.length + 1) := by
  induction j with
  | zero => simp [scanAffineAt_zero]
  | succ j ih =>
    rw [scanAffineAt_succ_right]
    dsimp only
    set st := scanAffineAt L aStart j
    have hk : readUnaryToken L st.1 ≤ L.length := readUnaryToken_le_length L st.1
    have hstep := stepAffineBits_le_add L st.1
    have hmul1 : (j + 1) * (7 * L.length ^ 2 + 13 * L.length + 6) =
        j * (7 * L.length ^ 2 + 13 * L.length + 6) +
          (7 * L.length ^ 2 + 13 * L.length + 6) := by
      ring
    have hmul2 : (j + 1) * (L.length + 1) = j * (L.length + 1) + (L.length + 1) := by ring
    exact ⟨by omega, by omega⟩

private lemma scanAffineAt_computableInPolyTime :
    ComputableInPolyTime (encodeProdList PairBitsNat unaryUnit)
      (encodeProdList unaryUnit unaryUnit)
      (fun q ↦ scanAffineAt q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList PairBitsNat unaryUnit
  let encStep := encodeProdList (encodeProdList enc unaryUnit) BitsEnc
  let init : (List Bool × ℕ) × ℕ → List Bool := fun q ↦ encodeUnaryNat q.1.2
  let step : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool → List Bool := fun w ↦
    let pos := readUnaryToken w.2 0
    let sum := w.2.length - (pos + 1)
    let k := readUnaryToken w.1.1.1.1 pos
    encodeUnaryNat (stepAffineBits w.1.1.1.1 pos) ++
      List.replicate (sum + (k + 1)) true
  have hinv : ∀ (q : (List Bool × ℕ) × ℕ) (j : ℕ),
      iterUnary step init q j =
        encodeUnaryNat (scanAffineAt q.1.1 q.1.2 j).1 ++
          List.replicate (scanAffineAt q.1.1 q.1.2 j).2 true := by
    intro ⟨⟨L, aStart⟩, cIdx⟩ j
    induction j with
    | zero => simp [iterUnary_zero, init, scanAffineAt_zero]
    | succ j ih =>
      rw [iterUnary_succ, ih, scanAffineAt_succ_right]
      dsimp only [step]
      have hpos : readUnaryToken
          (encodeUnaryNat (scanAffineAt L aStart j).1 ++
            List.replicate (scanAffineAt L aStart j).2 true) 0 =
          (scanAffineAt L aStart j).1 := by
        simpa using readUnaryToken_encodeUnaryNat_append [] (scanAffineAt L aStart j).1
          (List.replicate (scanAffineAt L aStart j).2 true)
      rw [hpos]
      have hlen : (encodeUnaryNat (scanAffineAt L aStart j).1 ++
          List.replicate (scanAffineAt L aStart j).2 true).length -
          ((scanAffineAt L aStart j).1 + 1) = (scanAffineAt L aStart j).2 := by
        simp [length_encodeUnaryNat]
      rw [hlen]
  have hL : ComputableInPolyTime encStep BitsEnc (fun w ↦ w.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have hPos : ComputableInPolyTime encStep unaryUnit (fun w ↦ readUnaryToken w.2 0) :=
    (psnd.prodMk (pconst 0)).comp readUnaryToken_computableInPolyTime
  have hSum : ComputableInPolyTime encStep unaryUnit
      (fun w ↦ w.2.length - (readUnaryToken w.2 0 + 1)) :=
    ((psnd.comp (computableInPolyTime_length BitsEnc)).prodMk
      (hPos.comp computableInPolyTime_succ_unary)).comp computableInPolyTime_sub_unary
  have hK : ComputableInPolyTime encStep unaryUnit
      (fun w ↦ readUnaryToken w.1.1.1.1 (readUnaryToken w.2 0)) :=
    (hL.prodMk hPos).comp readUnaryToken_computableInPolyTime
  have hNextPos : ComputableInPolyTime encStep BitsEnc
      (fun w ↦ encodeUnaryNat (stepAffineBits w.1.1.1.1 (readUnaryToken w.2 0))) :=
    ((hL.prodMk hPos).comp stepAffineBits_computableInPolyTime).comp
      encodeUnaryNat_computableInPolyTime
  have hNextSum : ComputableInPolyTime encStep BitsEnc
      (fun w ↦ List.replicate
        ((w.2.length - (readUnaryToken w.2 0 + 1)) +
          (readUnaryToken w.1.1.1.1 (readUnaryToken w.2 0) + 1)) true) :=
    (((hSum.prodMk (hK.comp computableInPolyTime_succ_unary)).comp
      computableInPolyTime_add_unary).prodMk (pconst true)).comp computableInPolyTime_list_replicate
  let X := Polynomial.X (R := ℕ)
  let boundPoly : Polynomial ℕ :=
    (X + Polynomial.C 1) +
      X * (Polynomial.C 7 * X ^ 2 + Polynomial.C 13 * X + Polynomial.C 6) +
      X * (X + Polynomial.C 1)
  have hiter := psnd.iterate_unary (ea := enc) (init := init) (step := step)
    ((pfst.comp psnd).comp encodeUnaryNat_computableInPolyTime)
    (appendBits_computableInPolyTime hNextPos hNextSum) boundPoly
    fun ⟨⟨L, aStart⟩, cIdx⟩ j hj ↦ by
      rw [hinv ((L, aStart), cIdx) j]
      have hlen_enc : (enc ((L, aStart), cIdx)).length = L.length + aStart + cIdx := by
        dsimp only [enc]
        rw [length_encodeProdList, pairBitsNat_def, length_encodeProdList, bitsEnc_def]
        simp [length_unaryUnit]
      dsimp only [enc] at hj
      rcases scanAffineAt_bounds L aStart j with ⟨hb1, hb2⟩
      simp only [List.length_append, length_encodeUnaryNat, List.length_replicate]
      rw [hlen_enc]
      set M := L.length + aStart + cIdx
      have hpoly : boundPoly.eval M =
          (M + 1) + M * (7 * M ^ 2 + 13 * M + 6) + M * (M + 1) := by
        simp [boundPoly, X]
      rw [hpoly]
      have hsq : L.length ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hmul1 : j * (7 * L.length ^ 2 + 13 * L.length + 6) ≤
          M * (7 * M ^ 2 + 13 * M + 6) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hmul2 : j * (L.length + 1) ≤ M * (M + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
  have hFinalBits : ComputableInPolyTime enc BitsEnc
      (fun q ↦ encodeUnaryNat (scanAffineAt q.1.1 q.1.2 q.2).1 ++
        List.replicate (scanAffineAt q.1.1 q.1.2 q.2).2 true) :=
    hiter.of_eq fun q ↦ hinv q q.2
  have hOut1 : ComputableInPolyTime enc unaryUnit (fun q ↦ (scanAffineAt q.1.1 q.1.2 q.2).1) :=
    ((hFinalBits.prodMk (pconst 0)).comp readUnaryToken_computableInPolyTime).of_eq fun q ↦ by
      dsimp only [Function.comp_apply]
      simpa using readUnaryToken_encodeUnaryNat_append [] (scanAffineAt q.1.1 q.1.2 q.2).1
        (List.replicate (scanAffineAt q.1.1 q.1.2 q.2).2 true)
  have hOut2 : ComputableInPolyTime enc unaryUnit (fun q ↦ (scanAffineAt q.1.1 q.1.2 q.2).2) :=
    ((hFinalBits.comp (computableInPolyTime_length BitsEnc)).prodMk
      (hOut1.comp computableInPolyTime_succ_unary)).comp computableInPolyTime_sub_unary |>.of_eq
      fun q ↦ by
        dsimp only [Function.comp_apply]
        simp [length_encodeUnaryNat]
  exact hOut1.prodMk hOut2

/-- Bit-level polynomial-time implementation of `reduceGramToETRLinear`. -/
def reduceGramToETRLinearBits (L : List Bool) : List Bool :=
  let r := readUnaryToken L 0
  let n := readNthUnaryToken L 0 1
  let sCount := readNthUnaryToken L 0 2
  let sStart := skipUnaryTokens L 0 3
  let aCountPos := skipGramPairRats L sStart sCount
  let aCount := readUnaryToken L aCountPos
  let aStart := skipUnaryTokens L aCountPos 1
  let totalAux := (scanAffineAt L aStart aCount).2
  let totalVars := n * r + totalAux
  let totalEqs := sCount + (aCount + totalAux)
  let specEqBits :=
    (List.range sCount).flatMap fun sIdx ↦
      let sPos := skipGramPairRats L sStart sIdx
      let row := readNthUnaryToken L sPos 0
      let col := readNthUnaryToken L sPos 1
      let rPos := skipUnaryTokens L sPos 2
      let denBits := ratDenSignedBits L rPos
      let negNumBits := ratNegNumSignedBits L rPos
      encodeUnaryNat (r + 1) ++
        ((List.range r).flatMap fun t ↦
          denBits ++ encodeUnaryNat 2 ++
            encodeUnaryNat (row * r + t) ++ encodeUnaryNat (col * r + t)) ++
        (negNumBits ++ encodeUnaryNat 0)
  let affEqBits :=
    (List.range aCount).flatMap fun cIdx ↦
      let st := scanAffineAt L aStart cIdx
      let pos := st.1
      let off := n * r + st.2
      let k := readUnaryToken L pos
      let termsStart := skipUnaryTokens L pos 1
      let rhsPos := skipGramPairRats L termsStart k
      let rhsEqBits :=
        encodeUnaryNat 2 ++
          (ratDenSignedBits L rhsPos ++ encodeUnaryNat 1 ++ encodeUnaryNat off) ++
          (ratNegNumSignedBits L rhsPos ++ encodeUnaryNat 0)
      let termEqsBits :=
        (List.range k).flatMap fun ℓ ↦
          let tPos := skipGramPairRats L termsStart ℓ
          let tRow := readNthUnaryToken L tPos 0
          let tCol := readNthUnaryToken L tPos 1
          let tRatPos := skipUnaryTokens L tPos 2
          let tDenBits := ratDenSignedBits L tRatPos
          let tNegNumBits := ratNegNumSignedBits L tRatPos
          encodeUnaryNat (1 + r) ++
            (tDenBits ++ encodeUnaryNat 1 ++ encodeUnaryNat (off + (ℓ + 1))) ++
            ((List.range r).flatMap fun s ↦
              tNegNumBits ++ encodeUnaryNat 2 ++
                encodeUnaryNat (tRow * r + s) ++ encodeUnaryNat (tCol * r + s))
      let sumEqBits :=
        encodeUnaryNat (k + 1) ++
          ((List.range k).flatMap fun ℓ ↦
            encodeSignedInt 1 ++ encodeUnaryNat 1 ++ encodeUnaryNat (off + (ℓ + 1))) ++
          (encodeSignedInt (-1) ++ encodeUnaryNat 1 ++ encodeUnaryNat off)
      rhsEqBits ++ termEqsBits ++ sumEqBits
  let geBits :=
    (List.range n).flatMap fun i ↦
      (List.range r).flatMap fun t ↦
        encodeUnaryNat 1 ++ encodeSignedInt 1 ++ encodeUnaryNat 1 ++
          encodeUnaryNat (i * r + t)
  encodeUnaryNat totalVars ++
    encodeUnaryNat totalEqs ++ specEqBits ++ affEqBits ++
    encodeUnaryNat (n * r) ++ geBits

/-- `reduceGramToETRLinearBits` is computable in polynomial time. -/
theorem computableInPolyTime_reduceGramToETRLinearBits :
    ComputableInPolyTime BitsEnc BitsEnc reduceGramToETRLinearBits := by
  let enc1 := encodeProdList BitsEnc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  let sStartFn (L : List Bool) := skipUnaryTokens L 0 3
  let aCountPosFn (L : List Bool) := skipGramPairRats L (sStartFn L) (readNthUnaryToken L 0 2)
  let aStartFn (L : List Bool) := skipUnaryTokens L (aCountPosFn L) 1
  have hNth : ComputableInPolyTime (encodeProdList PairBitsNat unaryUnit) unaryUnit
      (fun q ↦ readNthUnaryToken q.1.1 q.1.2 q.2) :=
    readNthUnaryToken_computableInPolyTime
  have hR : ComputableInPolyTime BitsEnc unaryUnit (fun L ↦ readUnaryToken L 0) :=
    ((computableInPolyTime_id BitsEnc).prodMk (pconst 0)).comp readUnaryToken_computableInPolyTime
  have hN : ComputableInPolyTime BitsEnc unaryUnit (fun L ↦ readNthUnaryToken L 0 1) :=
    (((computableInPolyTime_id BitsEnc).prodMk (pconst 0)).prodMk (pconst 1)).comp hNth
  have hSCount : ComputableInPolyTime BitsEnc unaryUnit (fun L ↦ readNthUnaryToken L 0 2) :=
    (((computableInPolyTime_id BitsEnc).prodMk (pconst 0)).prodMk (pconst 2)).comp hNth
  have hSStart : ComputableInPolyTime BitsEnc unaryUnit sStartFn :=
    (((computableInPolyTime_id BitsEnc).prodMk (pconst 0)).prodMk (pconst 3)).comp
      skipUnaryTokens_computableInPolyTime
  have hACountPos : ComputableInPolyTime BitsEnc unaryUnit aCountPosFn :=
    (((computableInPolyTime_id BitsEnc).prodMk hSStart).prodMk hSCount).comp
      skipGramPairRats_computableInPolyTime
  have hACount :
      ComputableInPolyTime BitsEnc unaryUnit (fun L ↦ readUnaryToken L (aCountPosFn L)) :=
    ((computableInPolyTime_id BitsEnc).prodMk hACountPos).comp readUnaryToken_computableInPolyTime
  have hAStart : ComputableInPolyTime BitsEnc unaryUnit aStartFn :=
    (((computableInPolyTime_id BitsEnc).prodMk hACountPos).prodMk (pconst 1)).comp
      skipUnaryTokens_computableInPolyTime
  have hScanEnd : ComputableInPolyTime BitsEnc (encodeProdList unaryUnit unaryUnit)
      (fun L ↦ scanAffineAt L (aStartFn L) (readUnaryToken L (aCountPosFn L))) :=
    (((computableInPolyTime_id BitsEnc).prodMk hAStart).prodMk hACount).comp
      scanAffineAt_computableInPolyTime
  have hTotalAux : ComputableInPolyTime BitsEnc unaryUnit
      (fun L ↦ (scanAffineAt L (aStartFn L) (readUnaryToken L (aCountPosFn L))).2) :=
    hScanEnd.comp (computableInPolyTime_snd unaryUnit unaryUnit)
  have hNR : ComputableInPolyTime BitsEnc unaryUnit
      (fun L ↦ readNthUnaryToken L 0 1 * readUnaryToken L 0) :=
    (hN.prodMk hR).comp computableInPolyTime_mul_unary
  have hHeadVars : ComputableInPolyTime BitsEnc BitsEnc
      (fun L ↦ encodeUnaryNat (readNthUnaryToken L 0 1 * readUnaryToken L 0 +
        (scanAffineAt L (aStartFn L) (readUnaryToken L (aCountPosFn L))).2)) :=
    ((hNR.prodMk hTotalAux).comp computableInPolyTime_add_unary).comp
      encodeUnaryNat_computableInPolyTime
  have hHeadEqs : ComputableInPolyTime BitsEnc BitsEnc
      (fun L ↦ encodeUnaryNat (readNthUnaryToken L 0 2 +
        (readUnaryToken L (aCountPosFn L) +
          (scanAffineAt L (aStartFn L) (readUnaryToken L (aCountPosFn L))).2))) :=
    ((hSCount.prodMk ((hACount.prodMk hTotalAux).comp computableInPolyTime_add_unary)).comp
      computableInPolyTime_add_unary).comp encodeUnaryNat_computableInPolyTime
  -- Specified entries compilation
  have hSpecStep : ComputableInPolyTime enc1 BitsEnc
      (fun q : List Bool × ℕ ↦
        let r := readUnaryToken q.1 0
        let sPos := skipGramPairRats q.1 (sStartFn q.1) q.2
        let row := readNthUnaryToken q.1 sPos 0
        let col := readNthUnaryToken q.1 sPos 1
        let rPos := skipUnaryTokens q.1 sPos 2
        encodeUnaryNat (r + 1) ++
          ((List.range r).flatMap fun t ↦
            ratDenSignedBits q.1 rPos ++ encodeUnaryNat 2 ++
              encodeUnaryNat (row * r + t) ++ encodeUnaryNat (col * r + t)) ++
          (ratNegNumSignedBits q.1 rPos ++ encodeUnaryNat 0)) := by
    let sPosFn (q : List Bool × ℕ) := skipGramPairRats q.1 (sStartFn q.1) q.2
    let rPosFn (q : List Bool × ℕ) := skipUnaryTokens q.1 (sPosFn q) 2
    have hL1 : ComputableInPolyTime enc1 BitsEnc (fun q : List Bool × ℕ ↦ q.1) := pfst
    have hR1 : ComputableInPolyTime enc1 unaryUnit (fun q : List Bool × ℕ ↦ readUnaryToken q.1 0) :=
      pfst.comp hR
    have hSPos : ComputableInPolyTime enc1 unaryUnit sPosFn :=
      ((hL1.prodMk (pfst.comp hSStart)).prodMk psnd).comp skipGramPairRats_computableInPolyTime
    have hRow : ComputableInPolyTime enc1 unaryUnit (fun q ↦ readNthUnaryToken q.1 (sPosFn q) 0) :=
      ((hL1.prodMk hSPos).prodMk (pconst 0)).comp hNth
    have hCol : ComputableInPolyTime enc1 unaryUnit (fun q ↦ readNthUnaryToken q.1 (sPosFn q) 1) :=
      ((hL1.prodMk hSPos).prodMk (pconst 1)).comp hNth
    have hRPos : ComputableInPolyTime enc1 unaryUnit rPosFn :=
      ((hL1.prodMk hSPos).prodMk (pconst 2)).comp skipUnaryTokens_computableInPolyTime
    have hDenBits : ComputableInPolyTime enc1 BitsEnc (fun q ↦ ratDenSignedBits q.1 (rPosFn q)) :=
      (hL1.prodMk hRPos).comp ratDenSignedBits_computableInPolyTime
    have hNegNumBits : ComputableInPolyTime enc1 BitsEnc
        (fun q ↦ ratNegNumSignedBits q.1 (rPosFn q)) :=
      (hL1.prodMk hRPos).comp ratNegNumSignedBits_computableInPolyTime
    have hPart1 : ComputableInPolyTime enc1 BitsEnc
        (fun q : List Bool × ℕ ↦ encodeUnaryNat (readUnaryToken q.1 0 + 1)) :=
      (hR1.comp computableInPolyTime_succ_unary).comp encodeUnaryNat_computableInPolyTime
    have hInnerStep : ComputableInPolyTime enc2 BitsEnc
        (fun w : (List Bool × ℕ) × ℕ ↦
          let r := readUnaryToken w.1.1 0
          ratDenSignedBits w.1.1 (rPosFn w.1) ++ encodeUnaryNat 2 ++
            encodeUnaryNat (readNthUnaryToken w.1.1 (sPosFn w.1) 0 * r + w.2) ++
            encodeUnaryNat (readNthUnaryToken w.1.1 (sPosFn w.1) 1 * r + w.2)) := by
      have hR2 := (pfst (ea := enc1) (eb := unaryUnit)).comp hR1
      have hRow2 := (pfst (ea := enc1) (eb := unaryUnit)).comp hRow
      have hCol2 := (pfst (ea := enc1) (eb := unaryUnit)).comp hCol
      have hDen2 := (pfst (ea := enc1) (eb := unaryUnit)).comp hDenBits
      have hT2 : ComputableInPolyTime enc2 unaryUnit (fun w : (List Bool × ℕ) × ℕ ↦ w.2) := psnd
      have hIdx1 := (((hRow2.prodMk hR2).comp computableInPolyTime_mul_unary).prodMk hT2).comp
        computableInPolyTime_add_unary
      have hIdx2 := (((hCol2.prodMk hR2).comp computableInPolyTime_mul_unary).prodMk hT2).comp
        computableInPolyTime_add_unary
      exact appendBits_computableInPolyTime
        (appendBits_computableInPolyTime
          (appendBits_computableInPolyTime hDen2 (pconst (encodeUnaryNat 2)))
          (hIdx1.comp encodeUnaryNat_computableInPolyTime))
        (hIdx2.comp encodeUnaryNat_computableInPolyTime)
    have hPart2 := hR1.build_flatMap_bool hInnerStep
    have hPart3 := appendBits_computableInPolyTime hNegNumBits (pconst (encodeUnaryNat 0))
    exact appendBits_computableInPolyTime (appendBits_computableInPolyTime hPart1 hPart2) hPart3
  have hSpecEqBits := hSCount.build_flatMap_bool hSpecStep
  -- Affine constraints compilation
  have hAffStep : ComputableInPolyTime enc1 BitsEnc
      (fun q : List Bool × ℕ ↦
        let r := readUnaryToken q.1 0
        let n := readNthUnaryToken q.1 0 1
        let st := scanAffineAt q.1 (aStartFn q.1) q.2
        let pos := st.1
        let off := n * r + st.2
        let k := readUnaryToken q.1 pos
        let termsStart := skipUnaryTokens q.1 pos 1
        let rhsPos := skipGramPairRats q.1 termsStart k
        let rhsEqBits :=
          encodeUnaryNat 2 ++
            (ratDenSignedBits q.1 rhsPos ++ encodeUnaryNat 1 ++ encodeUnaryNat off) ++
            (ratNegNumSignedBits q.1 rhsPos ++ encodeUnaryNat 0)
        let termEqsBits :=
          (List.range k).flatMap fun ℓ ↦
            let tPos := skipGramPairRats q.1 termsStart ℓ
            let tRow := readNthUnaryToken q.1 tPos 0
            let tCol := readNthUnaryToken q.1 tPos 1
            let tRatPos := skipUnaryTokens q.1 tPos 2
            encodeUnaryNat (1 + r) ++
              (ratDenSignedBits q.1 tRatPos ++ encodeUnaryNat 1 ++
                encodeUnaryNat (off + (ℓ + 1))) ++
              ((List.range r).flatMap fun s ↦
                ratNegNumSignedBits q.1 tRatPos ++ encodeUnaryNat 2 ++
                  encodeUnaryNat (tRow * r + s) ++ encodeUnaryNat (tCol * r + s))
        let sumEqBits :=
          encodeUnaryNat (k + 1) ++
            ((List.range k).flatMap fun ℓ ↦
              encodeSignedInt 1 ++ encodeUnaryNat 1 ++ encodeUnaryNat (off + (ℓ + 1))) ++
            (encodeSignedInt (-1) ++ encodeUnaryNat 1 ++ encodeUnaryNat off)
        rhsEqBits ++ termEqsBits ++ sumEqBits) := by
    let stFn (q : List Bool × ℕ) := scanAffineAt q.1 (aStartFn q.1) q.2
    let posFn (q : List Bool × ℕ) := (stFn q).1
    let offFn (q : List Bool × ℕ) := readNthUnaryToken q.1 0 1 * readUnaryToken q.1 0 + (stFn q).2
    let termsStartFn (q : List Bool × ℕ) := skipUnaryTokens q.1 (posFn q) 1
    let rhsPosFn (q : List Bool × ℕ) :=
      skipGramPairRats q.1 (termsStartFn q) (readUnaryToken q.1 (posFn q))
    have hL1 : ComputableInPolyTime enc1 BitsEnc (fun q : List Bool × ℕ ↦ q.1) := pfst
    have hR1 : ComputableInPolyTime enc1 unaryUnit (fun q : List Bool × ℕ ↦ readUnaryToken q.1 0) :=
      pfst.comp hR
    have hNR1 : ComputableInPolyTime enc1 unaryUnit
        (fun q : List Bool × ℕ ↦ readNthUnaryToken q.1 0 1 * readUnaryToken q.1 0) :=
      pfst.comp hNR
    have hSt : ComputableInPolyTime enc1 (encodeProdList unaryUnit unaryUnit) stFn :=
      ((hL1.prodMk (pfst.comp hAStart)).prodMk psnd).comp scanAffineAt_computableInPolyTime
    have hPos : ComputableInPolyTime enc1 unaryUnit posFn :=
      hSt.comp (computableInPolyTime_fst unaryUnit unaryUnit)
    have hOff : ComputableInPolyTime enc1 unaryUnit offFn :=
      (hNR1.prodMk (hSt.comp (computableInPolyTime_snd unaryUnit unaryUnit))).comp
        computableInPolyTime_add_unary
    have hK : ComputableInPolyTime enc1 unaryUnit (fun q ↦ readUnaryToken q.1 (posFn q)) :=
      (hL1.prodMk hPos).comp readUnaryToken_computableInPolyTime
    have hTermsStart : ComputableInPolyTime enc1 unaryUnit termsStartFn :=
      ((hL1.prodMk hPos).prodMk (pconst 1)).comp skipUnaryTokens_computableInPolyTime
    have hRhsPos : ComputableInPolyTime enc1 unaryUnit rhsPosFn :=
      ((hL1.prodMk hTermsStart).prodMk hK).comp skipGramPairRats_computableInPolyTime
    have hRhsDen : ComputableInPolyTime enc1 BitsEnc (fun q ↦ ratDenSignedBits q.1 (rhsPosFn q)) :=
      (hL1.prodMk hRhsPos).comp ratDenSignedBits_computableInPolyTime
    have hRhsNegNum : ComputableInPolyTime enc1 BitsEnc
        (fun q ↦ ratNegNumSignedBits q.1 (rhsPosFn q)) :=
      (hL1.prodMk hRhsPos).comp ratNegNumSignedBits_computableInPolyTime
    have hRhsBits : ComputableInPolyTime enc1 BitsEnc
        (fun q : List Bool × ℕ ↦
          encodeUnaryNat 2 ++
            (ratDenSignedBits q.1 (rhsPosFn q) ++ encodeUnaryNat 1 ++ encodeUnaryNat (offFn q)) ++
            (ratNegNumSignedBits q.1 (rhsPosFn q) ++ encodeUnaryNat 0)) :=
      appendBits_computableInPolyTime
        (appendBits_computableInPolyTime (pconst (encodeUnaryNat 2))
          (appendBits_computableInPolyTime
            (appendBits_computableInPolyTime hRhsDen (pconst (encodeUnaryNat 1)))
            (hOff.comp encodeUnaryNat_computableInPolyTime)))
        (appendBits_computableInPolyTime hRhsNegNum (pconst (encodeUnaryNat 0)))
    -- Individual affine term equation
    have hTermStep : ComputableInPolyTime enc2 BitsEnc
        (fun w : (List Bool × ℕ) × ℕ ↦
          let r := readUnaryToken w.1.1 0
          let tPos := skipGramPairRats w.1.1 (termsStartFn w.1) w.2
          let tRow := readNthUnaryToken w.1.1 tPos 0
          let tCol := readNthUnaryToken w.1.1 tPos 1
          let tRatPos := skipUnaryTokens w.1.1 tPos 2
          encodeUnaryNat (1 + r) ++
            (ratDenSignedBits w.1.1 tRatPos ++ encodeUnaryNat 1 ++
              encodeUnaryNat (offFn w.1 + (w.2 + 1))) ++
            ((List.range r).flatMap fun s ↦
              ratNegNumSignedBits w.1.1 tRatPos ++ encodeUnaryNat 2 ++
                encodeUnaryNat (tRow * r + s) ++ encodeUnaryNat (tCol * r + s))) := by
      let tPosFn (w : (List Bool × ℕ) × ℕ) := skipGramPairRats w.1.1 (termsStartFn w.1) w.2
      let tRatPosFn (w : (List Bool × ℕ) × ℕ) := skipUnaryTokens w.1.1 (tPosFn w) 2
      have hL2 : ComputableInPolyTime enc2 BitsEnc (fun w : (List Bool × ℕ) × ℕ ↦ w.1.1) :=
        pfst.comp pfst
      have hR2 := (pfst (ea := enc1) (eb := unaryUnit)).comp hR1
      have hTermsStart2 := (pfst (ea := enc1) (eb := unaryUnit)).comp hTermsStart
      have hOff2 := (pfst (ea := enc1) (eb := unaryUnit)).comp hOff
      have hEll2 : ComputableInPolyTime enc2 unaryUnit (fun w : (List Bool × ℕ) × ℕ ↦ w.2) := psnd
      have hTPos : ComputableInPolyTime enc2 unaryUnit tPosFn :=
        ((hL2.prodMk hTermsStart2).prodMk hEll2).comp skipGramPairRats_computableInPolyTime
      have hTRow : ComputableInPolyTime enc2 unaryUnit
          (fun w ↦ readNthUnaryToken w.1.1 (tPosFn w) 0) :=
        ((hL2.prodMk hTPos).prodMk (pconst 0)).comp hNth
      have hTCol : ComputableInPolyTime enc2 unaryUnit
          (fun w ↦ readNthUnaryToken w.1.1 (tPosFn w) 1) :=
        ((hL2.prodMk hTPos).prodMk (pconst 1)).comp hNth
      have hTRatPos : ComputableInPolyTime enc2 unaryUnit tRatPosFn :=
        ((hL2.prodMk hTPos).prodMk (pconst 2)).comp skipUnaryTokens_computableInPolyTime
      have hTDen : ComputableInPolyTime enc2 BitsEnc
          (fun w ↦ ratDenSignedBits w.1.1 (tRatPosFn w)) :=
        (hL2.prodMk hTRatPos).comp ratDenSignedBits_computableInPolyTime
      have hTNegNum : ComputableInPolyTime enc2 BitsEnc
          (fun w ↦ ratNegNumSignedBits w.1.1 (tRatPosFn w)) :=
        (hL2.prodMk hTRatPos).comp ratNegNumSignedBits_computableInPolyTime
      have hHead := (((pconst 1).prodMk hR2).comp computableInPolyTime_add_unary).comp
        encodeUnaryNat_computableInPolyTime
      have hZVar := (hOff2.prodMk (hEll2.comp computableInPolyTime_succ_unary)).comp
        computableInPolyTime_add_unary
      have hMon0 := appendBits_computableInPolyTime
        (appendBits_computableInPolyTime hTDen (pconst (encodeUnaryNat 1)))
        (hZVar.comp encodeUnaryNat_computableInPolyTime)
      have hMonStep : ComputableInPolyTime enc3 BitsEnc
          (fun z : ((List Bool × ℕ) × ℕ) × ℕ ↦
            let r := readUnaryToken z.1.1.1 0
            ratNegNumSignedBits z.1.1.1 (tRatPosFn z.1) ++ encodeUnaryNat 2 ++
              encodeUnaryNat (readNthUnaryToken z.1.1.1 (tPosFn z.1) 0 * r + z.2) ++
              encodeUnaryNat (readNthUnaryToken z.1.1.1 (tPosFn z.1) 1 * r + z.2)) := by
        have hR3 := (pfst (ea := enc2) (eb := unaryUnit)).comp hR2
        have hRow3 := (pfst (ea := enc2) (eb := unaryUnit)).comp hTRow
        have hCol3 := (pfst (ea := enc2) (eb := unaryUnit)).comp hTCol
        have hNeg3 := (pfst (ea := enc2) (eb := unaryUnit)).comp hTNegNum
        have hS3 : ComputableInPolyTime enc3 unaryUnit (fun z : ((List Bool × ℕ) × ℕ) × ℕ ↦ z.2) :=
          psnd
        have hIdx1 := (((hRow3.prodMk hR3).comp computableInPolyTime_mul_unary).prodMk hS3).comp
          computableInPolyTime_add_unary
        have hIdx2 := (((hCol3.prodMk hR3).comp computableInPolyTime_mul_unary).prodMk hS3).comp
          computableInPolyTime_add_unary
        exact appendBits_computableInPolyTime
          (appendBits_computableInPolyTime
            (appendBits_computableInPolyTime hNeg3 (pconst (encodeUnaryNat 2)))
            (hIdx1.comp encodeUnaryNat_computableInPolyTime))
          (hIdx2.comp encodeUnaryNat_computableInPolyTime)
      have hMons := hR2.build_flatMap_bool hMonStep
      exact appendBits_computableInPolyTime (appendBits_computableInPolyTime hHead hMon0) hMons
    have hTermEqsBits := hK.build_flatMap_bool hTermStep
    -- Sum equation
    have hSumStep : ComputableInPolyTime enc2 BitsEnc
        (fun w : (List Bool × ℕ) × ℕ ↦
          encodeSignedInt 1 ++ encodeUnaryNat 1 ++
            encodeUnaryNat (offFn w.1 + (w.2 + 1))) := by
      have hOff2 := (pfst (ea := enc1) (eb := unaryUnit)).comp hOff
      have hZVar := (hOff2.prodMk (psnd.comp computableInPolyTime_succ_unary)).comp
        computableInPolyTime_add_unary
      exact appendBits_computableInPolyTime
        (pconst (encodeSignedInt 1 ++ encodeUnaryNat 1))
        (hZVar.comp encodeUnaryNat_computableInPolyTime)
    have hSumEqBits :=
      appendBits_computableInPolyTime
        (appendBits_computableInPolyTime
          ((hK.comp computableInPolyTime_succ_unary).comp encodeUnaryNat_computableInPolyTime)
          (hK.build_flatMap_bool hSumStep))
        (appendBits_computableInPolyTime
          (pconst (encodeSignedInt (-1) ++ encodeUnaryNat 1))
          (hOff.comp encodeUnaryNat_computableInPolyTime))
    exact appendBits_computableInPolyTime (appendBits_computableInPolyTime hRhsBits hTermEqsBits)
      hSumEqBits
  have hAffEqBits := hACount.build_flatMap_bool hAffStep
  -- Nonnegativity inequalities compilation
  have hGeInnerStep : ComputableInPolyTime enc2 BitsEnc
      (fun w : (List Bool × ℕ) × ℕ ↦
        encodeUnaryNat 1 ++ encodeSignedInt 1 ++ encodeUnaryNat 1 ++
          encodeUnaryNat (w.1.2 * readUnaryToken w.1.1 0 + w.2)) := by
    have hR2 := ((pfst (ea := enc1) (eb := unaryUnit)).comp pfst).comp hR
    have hI2 : ComputableInPolyTime enc2 unaryUnit (fun w : (List Bool × ℕ) × ℕ ↦ w.1.2) :=
      pfst.comp psnd
    have hT2 : ComputableInPolyTime enc2 unaryUnit (fun w : (List Bool × ℕ) × ℕ ↦ w.2) := psnd
    have hIdx := (((hI2.prodMk hR2).comp computableInPolyTime_mul_unary).prodMk hT2).comp
      computableInPolyTime_add_unary
    exact appendBits_computableInPolyTime
      (pconst (encodeUnaryNat 1 ++ encodeSignedInt 1 ++ encodeUnaryNat 1))
      (hIdx.comp encodeUnaryNat_computableInPolyTime)
  have hGeOuterStep : ComputableInPolyTime enc1 BitsEnc
      (fun q : List Bool × ℕ ↦
        (List.range (readUnaryToken q.1 0)).flatMap fun t ↦
          encodeUnaryNat 1 ++ encodeSignedInt 1 ++ encodeUnaryNat 1 ++
            encodeUnaryNat (q.2 * readUnaryToken q.1 0 + t)) :=
    ((pfst (ea := BitsEnc) (eb := unaryUnit)).comp hR).build_flatMap_bool hGeInnerStep
  have hGeBits := hN.build_flatMap_bool hGeOuterStep
  exact appendBits_computableInPolyTime
    (appendBits_computableInPolyTime
      (appendBits_computableInPolyTime
        (appendBits_computableInPolyTime
          (appendBits_computableInPolyTime hHeadVars hHeadEqs)
          hSpecEqBits)
        hAffEqBits)
      (hNR.comp encodeUnaryNat_computableInPolyTime))
    hGeBits

/-- Definitional unfolding of `gramEntryIndex`. -/
theorem gramEntryIndex_def (n r : ℕ) (i : Fin n) (t : Fin r) :
    gramEntryIndex n r i t = i.val * r + t.val := rfl

/-- Definitional unfolding of `affAuxOffset`. -/
theorem affAuxOffset_def {n : ℕ} (r : ℕ) (prev : List (AffineGramConstraint n)) :
    affAuxOffset r prev = n * r + (prev.map fun ac ↦ ac.terms.length + 1).sum := rfl

/-- Definitional unfolding of `reduceGramToETRLinearTotalVars`. -/
theorem reduceGramToETRLinearTotalVars_def (P : RankedConstrainedGramInstance) :
    reduceGramToETRLinearTotalVars P = affAuxOffset P.rank P.inst.affineConstraints := rfl

/-- Definitional unfolding of `reduceGramToETRLinear`. -/
theorem reduceGramToETRLinear_def (P : RankedConstrainedGramInstance) :
    reduceGramToETRLinear P =
      let r := P.rank
      let n := P.inst.numRows
      let N := reduceGramToETRLinearTotalVars P
      let hVar (i : Fin n) (t : Fin r) : Fin N :=
        ⟨gramEntryIndex n r i t, lt_of_lt_of_le (gramEntryIndex_lt i t)
          (Nat.le_add_right (n * r) _)⟩
      let specEqs : List (PolyExpr N) :=
        P.inst.specifiedEntries.map fun e ↦
          ((List.finRange r).map fun t ↦
            ⟨(e.val.den : ℤ), [hVar e.row t, hVar e.col t]⟩) ++
            [⟨-e.val.num, []⟩]
      let affEqs : List (PolyExpr N) :=
        (List.finRange P.inst.affineConstraints.length).flatMap
          fun (cIdx : Fin P.inst.affineConstraints.length) ↦
            let ac := P.inst.affineConstraints[cIdx]
            let zVar (u : ℕ) (hu : u < ac.terms.length + 1) : Fin N :=
              ⟨affAuxOffset r (P.inst.affineConstraints.take cIdx) + u,
                affAuxOffset_add_lt_totalVars P cIdx.isLt hu⟩
            let rhsEq : PolyExpr N :=
              [⟨(ac.rhs.den : ℤ), [zVar 0 (by omega)]⟩, ⟨-ac.rhs.num, []⟩]
            let termEqs : List (PolyExpr N) :=
              (List.finRange ac.terms.length).map fun (ℓ : Fin ac.terms.length) ↦
                let t := ac.terms[ℓ]
                ⟨(t.coeff.den : ℤ), [zVar (ℓ.val + 1) (by omega)]⟩ ::
                  ((List.finRange r).map fun s ↦ ⟨-t.coeff.num, [hVar t.row s, hVar t.col s]⟩)
            let sumEq : PolyExpr N :=
              ((List.finRange ac.terms.length).map fun (ℓ : Fin ac.terms.length) ↦
                ⟨1, [zVar (ℓ.val + 1) (by omega)]⟩) ++
              [⟨-1, [zVar 0 (by omega)]⟩]
            rhsEq :: (termEqs ++ [sumEq])
      let gePolys : List (PolyExpr N) :=
        (List.finRange n).flatMap fun i ↦
          (List.finRange r).map fun t ↦
            [⟨1, [hVar i t]⟩]
      { numVars := N
        eqPolys := specEqs ++ affEqs
        gePolys := gePolys } := rfl

/-- Definitional unfolding of `reduceGramToETRLinearBits`. -/
theorem reduceGramToETRLinearBits_def (L : List Bool) :
    reduceGramToETRLinearBits L =
      let r := readUnaryToken L 0
      let n := readNthUnaryToken L 0 1
      let sCount := readNthUnaryToken L 0 2
      let sStart := skipUnaryTokens L 0 3
      let aCountPos := skipGramPairRats L sStart sCount
      let aCount := readUnaryToken L aCountPos
      let aStart := skipUnaryTokens L aCountPos 1
      let totalAux := (scanAffineAt L aStart aCount).2
      let totalVars := n * r + totalAux
      let totalEqs := sCount + (aCount + totalAux)
      let specEqBits :=
        (List.range sCount).flatMap fun sIdx ↦
          let sPos := skipGramPairRats L sStart sIdx
          let row := readNthUnaryToken L sPos 0
          let col := readNthUnaryToken L sPos 1
          let rPos := skipUnaryTokens L sPos 2
          let denBits := ratDenSignedBits L rPos
          let negNumBits := ratNegNumSignedBits L rPos
          encodeUnaryNat (r + 1) ++
            ((List.range r).flatMap fun t ↦
              denBits ++ encodeUnaryNat 2 ++
                encodeUnaryNat (row * r + t) ++ encodeUnaryNat (col * r + t)) ++
            (negNumBits ++ encodeUnaryNat 0)
      let affEqBits :=
        (List.range aCount).flatMap fun cIdx ↦
          let st := scanAffineAt L aStart cIdx
          let pos := st.1
          let off := n * r + st.2
          let k := readUnaryToken L pos
          let termsStart := skipUnaryTokens L pos 1
          let rhsPos := skipGramPairRats L termsStart k
          let rhsEqBits :=
            encodeUnaryNat 2 ++
              (ratDenSignedBits L rhsPos ++ encodeUnaryNat 1 ++ encodeUnaryNat off) ++
              (ratNegNumSignedBits L rhsPos ++ encodeUnaryNat 0)
          let termEqsBits :=
            (List.range k).flatMap fun ℓ ↦
              let tPos := skipGramPairRats L termsStart ℓ
              let tRow := readNthUnaryToken L tPos 0
              let tCol := readNthUnaryToken L tPos 1
              let tRatPos := skipUnaryTokens L tPos 2
              let tDenBits := ratDenSignedBits L tRatPos
              let tNegNumBits := ratNegNumSignedBits L tRatPos
              encodeUnaryNat (1 + r) ++
                (tDenBits ++ encodeUnaryNat 1 ++ encodeUnaryNat (off + (ℓ + 1))) ++
                ((List.range r).flatMap fun s ↦
                  tNegNumBits ++ encodeUnaryNat 2 ++
                    encodeUnaryNat (tRow * r + s) ++ encodeUnaryNat (tCol * r + s))
          let sumEqBits :=
            encodeUnaryNat (k + 1) ++
              ((List.range k).flatMap fun ℓ ↦
                encodeSignedInt 1 ++ encodeUnaryNat 1 ++ encodeUnaryNat (off + (ℓ + 1))) ++
              (encodeSignedInt (-1) ++ encodeUnaryNat 1 ++ encodeUnaryNat off)
          rhsEqBits ++ termEqsBits ++ sumEqBits
      let geBits :=
        (List.range n).flatMap fun i ↦
          (List.range r).flatMap fun t ↦
            encodeUnaryNat 1 ++ encodeSignedInt 1 ++ encodeUnaryNat 1 ++
              encodeUnaryNat (i * r + t)
      encodeUnaryNat totalVars ++
        encodeUnaryNat totalEqs ++ specEqBits ++ affEqBits ++
        encodeUnaryNat (n * r) ++ geBits := rfl

end Papers.arxiv_2603_19976
