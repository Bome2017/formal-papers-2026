module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Dektor, Eugene Dumitrescu, Chao Yang,
   "Sampling two-dimensional isometric tensor network states", arXiv:2602.02245,
   https://arxiv.org/abs/2602.02245, DOI: https://doi.org/10.1016/j.jocs.2026.102939. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02245.IsoTNSDefs
public import Papers.arxiv_2602_02245.LinearAlgebra

import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Real.Sqrt

/-!
# Algorithm 5: Greedy Top-K Search on a Single 2D isoTNS Row

This module formalizes Algorithm 5 (`alg:iso_row_topK`, `main.tex`,
lines 513–613, `eq:evaluate_A11_K`–`eq:R2_K`):

- `DownMPSTopK`: the sampled top-$K$ row tensor network (`eq:2d_tns_Lsample_K`) with shared
  left-down isometric sites `0, …, N - 1` and a `k`-indexed rightmost site tensor.
- `DownMPSTopK.contractAndCanonicalizeChain`: exact right-to-left MPO-MPS contraction and thin-LQ
  canonicalization (`eq:R2_K`) moving the `k`-index leftward while producing an
  all-right-down-isometric shared row.
- `RowTopKState`, `RowTopKState.mkTopKQRStep`, and `RowTopKState.sweep`: Algorithm 5, with proofs
  of pairwise distinctness, exact marginal probabilities, exact tensor contraction, left-canonical
  output form (`sweep_exact`), and complete support recovery (`sweep_recovers_support`).
- `alg5_double_mul_prob_counterexample`: counterexample to the unnormalized probability
  multiplication in `main.tex`, lines 549 and 605.
-/

open scoped BigOperators Matrix ComplexConjugate

public section

namespace Papers.arxiv_2602_02245

open DimVec

/-! ### Helper Lemmas -/

private theorem sum_leftDownIsometry_mulVec_norm_sq_rowTopK {b0 bL bR : ℕ}
    (U : Fin b0 → Matrix (Fin bL) (Fin bR) ℂ) (hU : IsLeftDownIsometry U)
    (v : Fin bR → ℂ) :
    ∑ b₀ : Fin b0, ∑ l : Fin bL, ‖(U b₀ *ᵥ v) l‖ ^ 2 = ∑ r : Fin bR, ‖v r‖ ^ 2 := by
  have hre (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum]
  simp_rw [hre]
  calc
    ∑ b₀ : Fin b0, ∑ l : Fin bL, (U b₀ *ᵥ v) l * star ((U b₀ *ᵥ v) l)
        = ∑ b₀ : Fin b0, ∑ l : Fin bL, ∑ r : Fin bR, ∑ r' : Fin bR,
            (v r * star (v r')) * (star (U b₀ l r') * U b₀ l r) := by
          refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r' _ ↦ ?_
          rw [star_mul']
          ring
    _ = ∑ r : Fin bR, ∑ r' : Fin bR,
          (v r * star (v r')) * (∑ b₀ : Fin b0, ∑ l : Fin bL, star (U b₀ l r') * U b₀ l r) := by
          trans ∑ b₀ : Fin b0, ∑ r : Fin bR, ∑ r' : Fin bR,
              ∑ l : Fin bL, (v r * star (v r')) * (star (U b₀ l r') * U b₀ l r)
          · refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r' _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
            rw [Finset.mul_sum]
    _ = ∑ r : Fin bR, ∑ r' : Fin bR,
          (v r * star (v r')) * (if r' = r then 1 else 0) := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun r' _ ↦ ?_
          congr 1
          have h := congr_fun (congr_fun ((isLeftDownIsometry_iff U).mp hU) r') r
          simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.one_apply] using h
    _ = ∑ r : Fin bR, v r * star (v r) := by
          simp

private theorem sum_swap_3_rowTopK {ι₁ ι₂ ι₃ α : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [AddCommMonoid α] (f : ι₁ → ι₂ → ι₃ → α) :
    ∑ a : ι₁, ∑ b : ι₂, ∑ c : ι₃, f a b c = ∑ c : ι₃, ∑ a : ι₁, ∑ b : ι₂, f a b c := by
  calc
    ∑ a : ι₁, ∑ b : ι₂, ∑ c : ι₃, f a b c
        = ∑ a : ι₁, ∑ c : ι₃, ∑ b : ι₂, f a b c :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : ι₃, ∑ a : ι₁, ∑ b : ι₂, f a b c := Finset.sum_comm

/-- Cardinality bound for positive marginal sums: the number of indices `a` with positive sum
`∑ b, f a b` is at most the number of pairs `(a, b)` with `0 < f a b`. -/
theorem card_pos_le_of_sum_pos {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    (Finset.univ.filter fun a : α ↦ 0 < ∑ b : β, f a b).card ≤
      (Finset.univ.filter fun p : α × β ↦ 0 < f p.1 p.2).card := by
  classical
  have hex : ∀ a : α, (0 < ∑ b : β, f a b) → ∃ b : β, 0 < f a b := by
    intro a hpos
    by_contra hnone
    push Not at hnone
    have hle : ∑ b : β, f a b ≤ 0 := Finset.sum_nonpos fun b _ ↦ hnone b
    linarith
  let g : {a : α // a ∈ Finset.univ.filter fun a : α ↦ 0 < ∑ b : β, f a b} →
      {p : α × β // p ∈ Finset.univ.filter fun p : α × β ↦ 0 < f p.1 p.2} :=
    fun x ↦
      let hpos : 0 < ∑ b : β, f x.1 b := (Finset.mem_filter.mp x.2).2
      ⟨(x.1, Classical.choose (hex x.1 hpos)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec (hex x.1 hpos)⟩⟩
  have hginj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z ↦ z.1.1) hxy
  have hcard := Fintype.card_le_of_injective g hginj
  simpa only [Fintype.card_coe] using hcard

/-! ### Top-K Sampled Row Tensor Network (`DownMPSTopK`, `eq:2d_tns_Lsample_K`) -/

/-- A sampled isoTNS row carrying `kOut` retained high-probability configurations at its rightmost
site tensor, while sites `0, …, N - 1` are shared (`k`-independent) left-down isometric tensors
(`eq:2d_tns_Lsample_K`, `main.tex`, lines 560, 600). -/
inductive DownMPSTopK (kOut : ℕ) : ∀ {N : ℕ}, DimVec (N + 1) → ℕ → Type where
  /-- Rightmost sampled site tensor carrying the `kOut` branch index. -/
  | last {b0 bL : ℕ} (site : Fin kOut → Fin b0 → Matrix (Fin bL) (Fin 1) ℂ) :
      DownMPSTopK kOut (.cons b0 .nil) bL
  /-- Prepend a shared (`k`-independent) 3-leg site tensor `(b, l, r)` to a `DownMPSTopK`. -/
  | cons {N b0 bL bR : ℕ} {bRest : DimVec (N + 1)}
      (site : Fin b0 → Matrix (Fin bL) (Fin bR) ℂ)
      (tail : DownMPSTopK kOut bRest bR) :
      DownMPSTopK kOut (.cons b0 bRest) bL

namespace DownMPSTopK

/-- Extract the `m`-th branch as an ordinary `DownMPS`. -/
def slice {kOut : ℕ} : ∀ {N : ℕ} {vDown : DimVec (N + 1)} {bL : ℕ},
    DownMPSTopK kOut vDown bL → Fin kOut → DownMPS vDown bL
  | 0, .cons _ .nil, _, .last site, m => .cons (site m) .nil
  | _ + 1, .cons _ _, _, .cons site tail, m => .cons site (tail.slice m)

/-- Contract the `m`-th branch horizontally at down-bond assignment `b`. -/
def evalVec {kOut N bL : ℕ} {vDown : DimVec (N + 1)} (dm : DownMPSTopK kOut vDown bL)
    (m : Fin kOut) (b : BondIdx vDown) (l : Fin bL) : ℂ :=
  (dm.slice m).evalVec b l

/-- Scalar contraction of the `m`-th branch of a closed `DownMPSTopK` (`bL = 1`). -/
def eval {kOut N : ℕ} {vDown : DimVec (N + 1)} (dm : DownMPSTopK kOut vDown 1)
    (m : Fin kOut) (b : BondIdx vDown) : ℂ :=
  dm.evalVec m b 0

/-- `DownMPSTopK.eval` evaluates `evalVec` at left bond `0`. -/
theorem eval_eq {kOut N : ℕ} {vDown : DimVec (N + 1)} (dm : DownMPSTopK kOut vDown 1)
    (m : Fin kOut) (b : BondIdx vDown) :
    dm.eval m b = dm.evalVec m b 0 := by rfl

/-- `evalVec` on `DownMPSTopK.last`. -/
theorem evalVec_last {kOut b0 bL : ℕ}
    (site : Fin kOut → Fin b0 → Matrix (Fin bL) (Fin 1) ℂ)
    (m : Fin kOut) (b₀ : Fin b0) (l : Fin bL) :
    (DownMPSTopK.last site).evalVec m (.cons b₀ .nil) l = site m b₀ l 0 := by
  simp only [evalVec, slice, DownMPS.evalVec_cons, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    DownMPS.evalVec_nil, mul_one]

/-- `evalVec` on `DownMPSTopK.cons`. -/
theorem evalVec_cons {kOut N b0 bL bR : ℕ} {bRest : DimVec (N + 1)}
    (site : Fin b0 → Matrix (Fin bL) (Fin bR) ℂ) (tail : DownMPSTopK kOut bRest bR)
    (m : Fin kOut) (b₀ : Fin b0) (bR' : BondIdx bRest) (l : Fin bL) :
    (DownMPSTopK.cons site tail).evalVec m (.cons b₀ bR') l =
      (site b₀ *ᵥ fun r ↦ tail.evalVec m bR' r) l := by
  simp only [evalVec, slice, DownMPS.evalVec_cons]

/-- Every shared site `0, …, N - 1` strictly to the left of the rightmost center is left-down
isometric (`eq:2d_tns_Lsample_K`). -/
def IsLeftCanonical {kOut : ℕ} : ∀ {N : ℕ} {vDown : DimVec (N + 1)} {bL : ℕ},
    DownMPSTopK kOut vDown bL → Prop
  | 0, .cons _ .nil, _, .last _ => True
  | _ + 1, .cons _ _, _, .cons site tail => IsLeftDownIsometry site ∧ tail.IsLeftCanonical

/-! ### Exact Top-K MPO-MPS Contraction & Right-to-Left Canonicalization (`eq:R2_K`) -/

/-- Result of exact right-to-left MPO-MPS contraction and thin-LQ canonicalization of a
`DownMPSTopK` with the next `RowMPO` (`eq:R2_K`, lines 569–576): the `k`-independent tail
`row` is all-right-down-isometric, and the `k`-index is carried leftward in `Lmat`. -/
structure TopKCanonicalFactor {d kOut N bL1 bL2 : ℕ} {vMid vDown : DimVec (N + 1)}
    (dm : DownMPSTopK kOut vMid bL1) (w : RowMPO d vMid vDown bL2) where
  /-- Resulting left horizontal bond dimension of the canonicalized row. -/
  rank : ℕ
  /-- Shared (`k`-independent) all-right-down-isometric `RowMPS`. -/
  row : RowMPS d vDown rank
  /-- `k`-indexed absorbed left matrix factor moving the `k`-index leftward. -/
  Lmat : Fin kOut → Matrix (Fin (bL1 * bL2)) (Fin rank) ℂ
  /-- Every site of `row` is right-down isometric. -/
  isRightIso : row.IsAllRightDownIsometric
  /-- Exact preservation of the vertical MPO-MPS contraction for every branch `m : Fin kOut`. -/
  eval_eq : ∀ (m : Fin kOut) (σ : Fin (N + 1) → Fin d) (b : BondIdx vDown)
      (l1 : Fin bL1) (l2 : Fin bL2),
      (Lmat m *ᵥ row.evalVec σ b) (finProdFinEquiv (l1, l2)) =
        ∑ u : BondIdx vMid, dm.evalVec m u l1 * w.evalVec σ u b l2

/-- Recursive right-to-left MPO-MPS contraction + thin-LQ canonicalization (`eq:R2_K`). -/
noncomputable def contractAndCanonicalizeChain {d kOut : ℕ} :
    ∀ {N bL1 bL2 : ℕ} {vMid vDown : DimVec (N + 1)}
      (dm : DownMPSTopK kOut vMid bL1) (w : RowMPO d vMid vDown bL2),
      TopKCanonicalFactor dm w
  | 0, bL1, bL2, .cons m0 .nil, .cons b0 .nil, .last S, .cons W .nil =>
    let A0 : Fin kOut → Fin d → Fin b0 → Matrix (Fin (bL1 * bL2)) (Fin 1) ℂ :=
      fun k σ b ↦ Matrix.of fun l _ ↦
        let lp := finProdFinEquiv.symm l
        ∑ u : Fin m0, S k u lp.1 0 * W σ u b lp.2 0
    let M : Matrix (Fin (kOut * (bL1 * bL2))) ((Fin d × Fin b0) × Fin 1) ℂ :=
      Matrix.of fun i q ↦
        let p := finProdFinEquiv.symm i
        A0 p.1 q.1.1 q.1.2 p.2 q.2
    let lq := thinLQ M
    let Q0 : Fin d → Fin b0 → Matrix (Fin lq.rank) (Fin 1) ℂ :=
      fun σ b ↦ Matrix.of fun i j ↦ lq.Q i ((σ, b), j)
    let Lmat : Fin kOut → Matrix (Fin (bL1 * bL2)) (Fin lq.rank) ℂ :=
      fun k ↦ Matrix.of fun l i ↦ lq.L (finProdFinEquiv (k, l)) i
    { rank := lq.rank
      row := .cons Q0 .nil
      Lmat := Lmat
      isRightIso := by
        rw [RowMPS.isAllRightDownIsometric_cons]
        refine ⟨(isRightDownIsometry_iff Q0).mpr ?_, RowMPS.isAllRightDownIsometric_nil⟩
        ext a c
        have h := congr_fun (congr_fun lq.isometry a) c
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] at h
        simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Q0,
          Matrix.of_apply] using h
      eval_eq := fun m σ b l1 l2 ↦ by
        match b with
        | .cons b₀ .nil =>
          have hmul : Lmat m * Q0 (σ 0) b₀ = A0 m (σ 0) b₀ := by
            ext i j
            have h := congr_fun (congr_fun lq.eq_mul (finProdFinEquiv (m, i))) ((σ 0, b₀), j)
            simpa only [Matrix.mul_apply, Lmat, Q0, M, Matrix.of_apply,
              Equiv.symm_apply_apply] using h
          have hrow : (RowMPS.cons Q0 .nil).evalVec σ (.cons b₀ .nil) =
              Q0 (σ 0) b₀ *ᵥ (RowMPS.nil : RowMPS d .nil 1).evalVec (σ ∘ Fin.succ) .nil := by
            funext r
            exact RowMPS.evalVec_cons Q0 .nil σ b₀ .nil r
          rw [hrow, Matrix.mulVec_mulVec, hmul, sum_bondIdx_cons]
          simp only [sum_bondIdx_nil, evalVec_last, RowMPO.evalVec_cons, RowMPO.evalVec_nil,
            RowMPS.evalVec_nil, Matrix.mulVec, dotProduct, Fin.sum_univ_one, mul_one, A0,
            Matrix.of_apply, Equiv.symm_apply_apply] }
  | _ + 1, bL1, bL2, .cons m0 (.cons _ _), .cons b0 (.cons _ _),
      .cons (bR := bR1) S tailS, .cons (bR := bR2) W tailW =>
    let fac := contractAndCanonicalizeChain tailS tailW
    let site : Fin d → Fin b0 → Matrix (Fin (bL1 * bL2)) (Fin (bR1 * bR2)) ℂ :=
      fun σ b ↦ Matrix.of fun l r ↦
        let lp := finProdFinEquiv.symm l
        let rp := finProdFinEquiv.symm r
        ∑ u : Fin m0, S u lp.1 rp.1 * W σ u b lp.2 rp.2
    let A0 : Fin kOut → Fin d → Fin b0 → Matrix (Fin (bL1 * bL2)) (Fin fac.rank) ℂ :=
      fun k σ b ↦ site σ b * fac.Lmat k
    let M : Matrix (Fin (kOut * (bL1 * bL2))) ((Fin d × Fin b0) × Fin fac.rank) ℂ :=
      Matrix.of fun i q ↦
        let p := finProdFinEquiv.symm i
        A0 p.1 q.1.1 q.1.2 p.2 q.2
    let lq := thinLQ M
    let Q0 : Fin d → Fin b0 → Matrix (Fin lq.rank) (Fin fac.rank) ℂ :=
      fun σ b ↦ Matrix.of fun i j ↦ lq.Q i ((σ, b), j)
    let Lmat : Fin kOut → Matrix (Fin (bL1 * bL2)) (Fin lq.rank) ℂ :=
      fun k ↦ Matrix.of fun l i ↦ lq.L (finProdFinEquiv (k, l)) i
    { rank := lq.rank
      row := .cons Q0 fac.row
      Lmat := Lmat
      isRightIso := by
        rw [RowMPS.isAllRightDownIsometric_cons]
        refine ⟨(isRightDownIsometry_iff Q0).mpr ?_, fac.isRightIso⟩
        ext a c
        have h := congr_fun (congr_fun lq.isometry a) c
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] at h
        simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Q0,
          Matrix.of_apply] using h
      eval_eq := fun m σ b l1 l2 ↦ by
        match b with
        | .cons b₀ bR' =>
          have hmul : Lmat m * Q0 (σ 0) b₀ = A0 m (σ 0) b₀ := by
            ext i j
            have h := congr_fun (congr_fun lq.eq_mul (finProdFinEquiv (m, i))) ((σ 0, b₀), j)
            simpa only [Matrix.mul_apply, Lmat, Q0, M, Matrix.of_apply,
              Equiv.symm_apply_apply] using h
          have hrow : (RowMPS.cons Q0 fac.row).evalVec σ (.cons b₀ bR') =
              Q0 (σ 0) b₀ *ᵥ fac.row.evalVec (σ ∘ Fin.succ) bR' := by
            funext r
            exact RowMPS.evalVec_cons Q0 fac.row σ b₀ bR' r
          rw [hrow, Matrix.mulVec_mulVec, hmul]
          have hA : (A0 m (σ 0) b₀ *ᵥ fac.row.evalVec (σ ∘ Fin.succ) bR')
                (finProdFinEquiv (l1, l2)) =
              (site (σ 0) b₀ *ᵥ (fac.Lmat m *ᵥ fac.row.evalVec (σ ∘ Fin.succ) bR'))
                (finProdFinEquiv (l1, l2)) := by
            simp only [A0, ← Matrix.mulVec_mulVec]
          rw [hA]
          change ∑ r : Fin (bR1 * bR2),
              (∑ u₀ : Fin m0,
                S u₀ (finProdFinEquiv.symm (finProdFinEquiv (l1, l2))).1
                  (finProdFinEquiv.symm r).1 *
                W (σ 0) u₀ b₀ (finProdFinEquiv.symm (finProdFinEquiv (l1, l2))).2
                  (finProdFinEquiv.symm r).2) *
                (fac.Lmat m *ᵥ fac.row.evalVec (σ ∘ Fin.succ) bR') r = _
          have hsplit := Fintype.sum_equiv finProdFinEquiv.symm
            (fun r : Fin (bR1 * bR2) ↦
              (∑ u₀ : Fin m0,
                S u₀ (finProdFinEquiv.symm (finProdFinEquiv (l1, l2))).1
                  (finProdFinEquiv.symm r).1 *
                W (σ 0) u₀ b₀ (finProdFinEquiv.symm (finProdFinEquiv (l1, l2))).2
                  (finProdFinEquiv.symm r).2) *
                (fac.Lmat m *ᵥ fac.row.evalVec (σ ∘ Fin.succ) bR') r)
            (fun p : Fin bR1 × Fin bR2 ↦
              (∑ u₀ : Fin m0, S u₀ l1 p.1 * W (σ 0) u₀ b₀ l2 p.2) *
                (fac.Lmat m *ᵥ fac.row.evalVec (σ ∘ Fin.succ) bR') (finProdFinEquiv p))
            (fun r ↦ by simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply])
          rw [hsplit, Fintype.sum_prod_type]
          simp_rw [fac.eval_eq m (σ ∘ Fin.succ) bR']
          rw [sum_bondIdx_cons]
          calc
            ∑ r1 : Fin bR1, ∑ r2 : Fin bR2,
                (∑ u₀ : Fin m0, S u₀ l1 r1 * W (σ 0) u₀ b₀ l2 r2) *
                  ∑ uR, tailS.evalVec m uR r1 * tailW.evalVec (σ ∘ Fin.succ) uR bR' r2
                = ∑ r1 : Fin bR1, ∑ r2 : Fin bR2, ∑ u₀ : Fin m0, ∑ uR,
                    (S u₀ l1 r1 * tailS.evalVec m uR r1) *
                      (W (σ 0) u₀ b₀ l2 r2 * tailW.evalVec (σ ∘ Fin.succ) uR bR' r2) := by
                  refine Finset.sum_congr rfl fun r1 _ ↦ Finset.sum_congr rfl fun r2 _ ↦ ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun uR _ ↦ by ring
            _ = ∑ u₀ : Fin m0, ∑ uR,
                  (∑ r1 : Fin bR1, S u₀ l1 r1 * tailS.evalVec m uR r1) *
                    (∑ r2 : Fin bR2,
                      W (σ 0) u₀ b₀ l2 r2 * tailW.evalVec (σ ∘ Fin.succ) uR bR' r2) := by
                  rw [sum_swap_3_rowTopK fun r1 r2 u₀ ↦ ∑ uR,
                    (S u₀ l1 r1 * tailS.evalVec m uR r1) *
                      (W (σ 0) u₀ b₀ l2 r2 * tailW.evalVec (σ ∘ Fin.succ) uR bR' r2)]
                  refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
                  rw [sum_swap_3_rowTopK fun r1 r2 uR ↦
                    (S u₀ l1 r1 * tailS.evalVec m uR r1) *
                      (W (σ 0) u₀ b₀ l2 r2 * tailW.evalVec (σ ∘ Fin.succ) uR bR' r2)]
                  refine Finset.sum_congr rfl fun uR _ ↦ ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun r1 _ ↦ ?_
                  rw [Finset.mul_sum]
            _ = ∑ u₀ : Fin m0, ∑ uR,
                  (DownMPSTopK.cons S tailS).evalVec m (.cons u₀ uR) l1 *
                    (RowMPO.cons W tailW).evalVec σ (.cons u₀ uR) (.cons b₀ bR') l2 := by
                  refine Finset.sum_congr rfl fun u₀ _ ↦ Finset.sum_congr rfl fun uR _ ↦ ?_
                  rw [evalVec_cons, RowMPO.evalVec_cons]
                  rfl }

end DownMPSTopK

/-! ### Algorithm 5: Greedy Top-K Search on a Single 2D isoTNS Row -/

/-- State at the current column during Algorithm 5 (`alg:iso_row_topK`, lines 589–613):
`kCount` retained prefix strings of type `α`, a `kCount`-indexed orthogonality center `head`,
and a shared (`k`-independent) tail `RowMPS`. -/
structure RowTopKState (α : Type*) (d N b0 bL : ℕ) (bRest : DimVec N) where
  /-- Number of active retained branches (`≤ K`). -/
  kCount : ℕ
  /-- Right horizontal bond dimension of the current orthogonality center. -/
  bR : ℕ
  /-- The `kCount` retained prefix configurations. -/
  prefixes : Fin kCount → α
  /-- `kCount`-indexed orthogonality center tensor `B_{ij}^{k, σ, b}`. -/
  head : Fin kCount → Fin d → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ
  /-- Shared (`k`-independent) remaining row MPS `Q_{i(j+1)} … Q_{iL}`. -/
  tail : RowMPS d bRest bR

namespace RowTopKState

/-- The full `RowMPS` represented by branch `k : Fin st.kCount`. -/
def branchRow {α : Type*} {d N b0 bL : ℕ} {bRest : DimVec N}
    (st : RowTopKState α d N b0 bL bRest) (k : Fin st.kCount) :
    RowMPS d (.cons b0 bRest) bL :=
  .cons (st.head k) st.tail

/-- Formula for `RowTopKState.branchRow`. -/
theorem branchRow_eq {α : Type*} {d N b0 bL : ℕ} {bRest : DimVec N}
    (st : RowTopKState α d N b0 bL bRest) (k : Fin st.kCount) :
    st.branchRow k = RowMPS.cons (st.head k) st.tail := by rfl

/-- Right-canonical condition for a `RowTopKState`: the shared tail is all-right-down-isometric. -/
def IsRightCanonical {α : Type*} {d N b0 bL : ℕ} {bRest : DimVec N}
    (st : RowTopKState α d N b0 bL bRest) : Prop :=
  st.tail.IsAllRightDownIsometric

/-- Characterization of `RowTopKState.IsRightCanonical`. -/
theorem isRightCanonical_iff {α : Type*} {d N b0 bL : ℕ} {bRest : DimVec N}
    (st : RowTopKState α d N b0 bL bRest) :
    st.IsRightCanonical ↔ st.tail.IsAllRightDownIsometric := by rfl

/-- Local marginal score `p(k, σ₀) = ∑ b₀, Re Tr(B^{k, σ₀}_{b₀} (B^{k, σ₀}_{b₀})ᴴ)`
(`eq:p21_K`, lines 538–542, Algorithm 5 line 604). -/
noncomputable def score {α : Type*} {d N b0 bL : ℕ} {bRest : DimVec N}
    (st : RowTopKState α d N b0 bL bRest) (p : Fin st.kCount × Fin d) : ℝ :=
  (st.branchRow p.1).centerMarginal p.2

/-- Exact marginal identity: when `st.IsRightCanonical`, `st.score (k, σ₀)` equals the sum of
`(st.branchRow k).rowProb (Fin.cons σ₀ σ')` over all suffixes `σ'`. -/
theorem score_eq_sum_rowProb {α : Type*} {d N b0 bL : ℕ} {bRest : DimVec N}
    (st : RowTopKState α d N b0 bL bRest) (hCanon : st.IsRightCanonical)
    (k : Fin st.kCount) (σ₀ : Fin d) :
    st.score (k, σ₀) = ∑ σ' : Fin N → Fin d, (st.branchRow k).rowProb (Fin.cons σ₀ σ') := by
  have hrc : (st.branchRow k).IsRightCanonical :=
    (RowMPS.isRightCanonical_cons (st.head k) st.tail).mpr hCanon
  exact ((st.branchRow k).firstMarginal_eq hrc σ₀).symm

/-- Output of Algorithm 5 (`alg:iso_row_topK`, lines 597–600) on a row of width `N + 1`. -/
structure SweepResult (α : Type*) (d N b0 bL : ℕ) (bRest : DimVec N) where
  /-- Number of retained configurations (`≤ K`). -/
  kOut : ℕ
  /-- Retained `(prefix, row)` pairs. -/
  strings : Fin kOut → α × (Fin (N + 1) → Fin d)
  /-- Marginal probability of each retained configuration. -/
  probs : Fin kOut → ℝ
  /-- Sampled row tensor network `R_i(k | s_{iL})` (`eq:2d_tns_Lsample_K`). -/
  downMPS : DownMPSTopK kOut (.cons b0 bRest) bL

/-- One top-$K$ QR shift step (`eq:evaluate_A11_K`, `eq:A11_qr_K`, `eq:A21_bar_K`, lines 518–557):
project `head` onto the top-$K$ pairs `sel : Fin kNext → Fin kCount × Fin d`, factor
`(l, b₀) × (m, r)` via `thinQR`, keep left-down isometry `U`, and absorb `R` into `q1`. -/
structure TopKQRStep {α : Type*} {d N b0 b1 bL bR bR2 kCount kNext : ℕ} {bRest : DimVec N}
    (prefixes : Fin kCount → α)
    (head : Fin kCount → Fin d → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ)
    (q1 : Fin d → Fin b1 → Matrix (Fin bR) (Fin bR2) ℂ)
    (tail : RowMPS d bRest bR2)
    (sel : Fin kNext → Fin kCount × Fin d) where
  /-- Thin-QR rank (`≤ min (bL * b0) (kNext * bR)`). -/
  rank : ℕ
  /-- Shared (`m`-independent) left-down isometric sampled site tensor `U`. -/
  U : Fin b0 → Matrix (Fin bL) (Fin rank) ℂ
  /-- Next column `RowTopKState` with prefix extended by the selected spin `(sel m).2`. -/
  nextState : RowTopKState (α × Fin d) d N b1 rank bRest
  /-- `U` is left-down isometric. -/
  isLeftIso : IsLeftDownIsometry U
  /-- Exact `kCount` of `nextState`. -/
  kCount_eq : nextState.kCount = kNext
  /-- Exact prefix extension on `nextState`. -/
  prefixes_eq : ∀ m : Fin nextState.kCount,
    nextState.prefixes m =
      (prefixes (sel (Fin.cast kCount_eq m)).1, (sel (Fin.cast kCount_eq m)).2)
  /-- Exact preservation of tensor contraction across the QR shift. -/
  evalVec_eq : ∀ (m : Fin nextState.kCount) (σ' : Fin (N + 1) → Fin d)
      (b₀ : Fin b0) (bR' : BondIdx (.cons b1 bRest)) (l : Fin bL),
      (U b₀ *ᵥ (nextState.branchRow m).evalVec σ' bR') l =
        (RowMPS.cons (head (sel (Fin.cast kCount_eq m)).1) (.cons q1 tail)).evalVec
          (Fin.cons (sel (Fin.cast kCount_eq m)).2 σ') (.cons b₀ bR') l
  /-- `nextState` preserves right-canonical form. -/
  nextState_isRightCanonical : tail.IsAllRightDownIsometric → nextState.IsRightCanonical

/-- Construct the top-$K$ QR shift step (`eq:A11_qr_K`, `eq:A21_bar_K`). -/
noncomputable def mkTopKQRStep {α : Type*} {d N b0 b1 bL bR bR2 kCount kNext : ℕ}
    {bRest : DimVec N} (prefixes : Fin kCount → α)
    (head : Fin kCount → Fin d → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ)
    (q1 : Fin d → Fin b1 → Matrix (Fin bR) (Fin bR2) ℂ)
    (tail : RowMPS d bRest bR2)
    (sel : Fin kNext → Fin kCount × Fin d) :
    TopKQRStep prefixes head q1 tail sel :=
  let M : Matrix (Fin bL × Fin b0) (Fin (kNext * bR)) ℂ :=
    Matrix.of fun p j ↦
      let q := finProdFinEquiv.symm j
      head (sel q.1).1 (sel q.1).2 p.2 p.1 q.2
  let qr := thinQR M
  let U : Fin b0 → Matrix (Fin bL) (Fin qr.rank) ℂ :=
    fun b₀ ↦ Matrix.of fun l i ↦ qr.Q (l, b₀) i
  let Rmat : Fin kNext → Matrix (Fin qr.rank) (Fin bR) ℂ :=
    fun m ↦ Matrix.of fun i r ↦ qr.R i (finProdFinEquiv (m, r))
  let nextHead : Fin kNext → Fin d → Fin b1 → Matrix (Fin qr.rank) (Fin bR2) ℂ :=
    fun m σ b₁ ↦ Rmat m * q1 σ b₁
  { rank := qr.rank
    U := U
    nextState :=
      { kCount := kNext
        bR := bR2
        prefixes := fun m ↦ (prefixes (sel m).1, (sel m).2)
        head := nextHead
        tail := tail }
    isLeftIso := (isLeftDownIsometry_iff U).mpr <| by
      ext a c
      have h := congr_fun (congr_fun qr.isometry a) c
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] at h
      rw [Finset.sum_comm] at h
      simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, U,
        Matrix.of_apply] using h
    kCount_eq := rfl
    prefixes_eq := fun _ ↦ rfl
    evalVec_eq := fun m σ' b₀ bR' l ↦ by
      match bR' with
      | .cons b₁ bRest' =>
        have hUR : U b₀ * Rmat m = head (sel m).1 (sel m).2 b₀ := by
          ext i j
          have h := congr_fun (congr_fun qr.eq_mul (i, b₀)) (finProdFinEquiv (m, j))
          simpa only [Matrix.mul_apply, U, Rmat, M, Matrix.of_apply,
            Equiv.symm_apply_apply] using h
        have h0 : (Fin.cons (sel m).2 σ' : Fin (N + 2) → Fin d) 0 = (sel m).2 := rfl
        have hcomp : ((Fin.cons (sel m).2 σ' : Fin (N + 2) → Fin d) ∘ Fin.succ) = σ' := by
          funext i; simp
        have hnext : (RowMPS.cons (nextHead m) tail).evalVec σ' (.cons b₁ bRest') =
            nextHead m (σ' 0) b₁ *ᵥ tail.evalVec (σ' ∘ Fin.succ) bRest' := by
          funext k
          exact RowMPS.evalVec_cons (nextHead m) tail σ' b₁ bRest' k
        have hq1 : (RowMPS.cons q1 tail).evalVec σ' (.cons b₁ bRest') =
            q1 (σ' 0) b₁ *ᵥ tail.evalVec (σ' ∘ Fin.succ) bRest' := by
          funext k
          exact RowMPS.evalVec_cons q1 tail σ' b₁ bRest' k
        calc
          (U b₀ *ᵥ (RowMPS.cons (nextHead m) tail).evalVec σ' (.cons b₁ bRest')) l
              = ((U b₀ * Rmat m) *ᵥ
                  (q1 (σ' 0) b₁ *ᵥ tail.evalVec (σ' ∘ Fin.succ) bRest')) l := by
                rw [hnext]
                simp only [nextHead, ← Matrix.mulVec_mulVec]
          _ = (head (sel m).1 (sel m).2 b₀ *ᵥ
                  (q1 (σ' 0) b₁ *ᵥ tail.evalVec (σ' ∘ Fin.succ) bRest')) l := by
                rw [hUR]
          _ = (RowMPS.cons (head (sel m).1) (.cons q1 tail)).evalVec
                (Fin.cons (sel m).2 σ') (.cons b₀ (.cons b₁ bRest')) l := by
                rw [RowMPS.evalVec_cons, h0, hcomp, hq1]
    nextState_isRightCanonical := fun hTail ↦ hTail }

/-- Exact preservation of `rowProb` across `mkTopKQRStep` (no division by `√p`). -/
theorem mkTopKQRStep_rowProb {α : Type*} {d N b0 b1 bL bR bR2 kCount kNext : ℕ}
    {bRest : DimVec N} (prefixes : Fin kCount → α)
    (head : Fin kCount → Fin d → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ)
    (q1 : Fin d → Fin b1 → Matrix (Fin bR) (Fin bR2) ℂ)
    (tail : RowMPS d bRest bR2) (sel : Fin kNext → Fin kCount × Fin d)
    (m : Fin kNext) (σ' : Fin (N + 1) → Fin d) :
    let step := mkTopKQRStep prefixes head q1 tail sel
    (step.nextState.branchRow (Fin.cast step.kCount_eq.symm m)).rowProb σ' =
      (RowMPS.cons (head (sel m).1) (.cons q1 tail)).rowProb (Fin.cons (sel m).2 σ') := by
  dsimp only
  set step := mkTopKQRStep prefixes head q1 tail sel
  set m' : Fin step.nextState.kCount := Fin.cast step.kCount_eq.symm m
  calc
    (step.nextState.branchRow m').rowProb σ'
        = ∑ bR' : BondIdx (.cons b1 bRest), ∑ b₀ : Fin b0, ∑ l : Fin bL,
            ‖(step.U b₀ *ᵥ (step.nextState.branchRow m').evalVec σ' bR') l‖ ^ 2 := by
          rw [RowMPS.rowProb_eq]
          refine Finset.sum_congr rfl fun bR' _ ↦ ?_
          exact (sum_leftDownIsometry_mulVec_norm_sq_rowTopK step.U step.isLeftIso
            ((step.nextState.branchRow m').evalVec σ' bR')).symm
    _ = ∑ b₀ : Fin b0, ∑ bR' : BondIdx (.cons b1 bRest), ∑ l : Fin bL,
          ‖(RowMPS.cons (head (sel m).1) (.cons q1 tail)).evalVec
            (Fin.cons (sel m).2 σ') (.cons b₀ bR') l‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun bR' _ ↦
            Finset.sum_congr rfl fun l _ ↦ ?_
          have hev := step.evalVec_eq m' σ' b₀ bR' l
          have hcast : Fin.cast step.kCount_eq m' = m := by simp [m']
          rw [hcast] at hev
          rw [hev]
    _ = (RowMPS.cons (head (sel m).1) (.cons q1 tail)).rowProb (Fin.cons (sel m).2 σ') := by
          rw [RowMPS.rowProb_eq, sum_bondIdx_cons]

/-- **Algorithm 5 (`alg:iso_row_topK`, lines 589–613)**: sweep left-to-right across a row of width
`N + 1`, greedily retaining the top `K` configurations at each site and building the sampled row
tensor network `DownMPSTopK` (`eq:2d_tns_Lsample_K`). Uses the exact joint marginal score
`probs m = score (sel m)` (avoiding the double-multiplication bug in `main.tex`, lines 549, 605). -/
noncomputable def sweep (K : ℕ) :
    ∀ {α : Type*} {d N b0 bL : ℕ} {bRest : DimVec N},
      RowTopKState α d N b0 bL bRest → SweepResult α d N b0 bL bRest
  | α, d, 0, b0, bL, .nil, ⟨kCount, 1, prefixes, head, .nil⟩ =>
    let st : RowTopKState α d 0 b0 bL .nil := ⟨kCount, 1, prefixes, head, .nil⟩
    let sel := topKFun K st.score
    { kOut := min K (Fintype.card (Fin kCount × Fin d))
      strings := fun m ↦ (prefixes (sel m).1, fun _ ↦ (sel m).2)
      probs := fun m ↦ st.score (sel m)
      downMPS := .last (fun m b₀ ↦ head (sel m).1 (sel m).2 b₀) }
  | α, d, _ + 1, b0, bL, .cons _ _, ⟨kCount, bR, prefixes, head, .cons q1 tail⟩ =>
    let st : RowTopKState α d (_ + 1) b0 bL (.cons _ _) :=
      ⟨kCount, bR, prefixes, head, .cons q1 tail⟩
    let sel := topKFun K st.score
    let step := mkTopKQRStep prefixes head q1 tail sel
    let sub := sweep K step.nextState
    { kOut := sub.kOut
      strings := fun m ↦
        let p := sub.strings m
        (p.1.1, Fin.cons p.1.2 p.2)
      probs := sub.probs
      downMPS := .cons step.U sub.downMPS }

/-- **Exactness of Algorithm 5 (`alg:iso_row_topK`)**: assuming `st.IsRightCanonical` and pairwise
distinct input prefixes `st.prefixes`, the output strings of `st.sweep K` are pairwise distinct,
every output `m` extends a unique input branch `k₀` with exact marginal `probs m = rowProb` and
exact tensor contraction `downMPS.evalVec m b l = evalVec`, and `downMPS` is left-canonical. -/
theorem sweep_exact (K : ℕ) :
    ∀ {α : Type*} {d N b0 bL : ℕ} {bRest : DimVec N}
      (st : RowTopKState α d N b0 bL bRest),
      st.IsRightCanonical → Function.Injective st.prefixes →
      let res := st.sweep K
      Function.Injective res.strings ∧
      res.downMPS.IsLeftCanonical ∧
      (∀ m : Fin res.kOut, ∃ k₀ : Fin st.kCount,
        (res.strings m).1 = st.prefixes k₀ ∧
        res.probs m = (st.branchRow k₀).rowProb (res.strings m).2 ∧
        ∀ (b : BondIdx (.cons b0 bRest)) (l : Fin bL),
          res.downMPS.evalVec m b l = (st.branchRow k₀).evalVec (res.strings m).2 b l)
  | α, d, 0, b0, bL, .nil, ⟨kCount, 1, prefixes, head, .nil⟩, hCanon, hInj => by
    let st : RowTopKState α d 0 b0 bL .nil := ⟨kCount, 1, prefixes, head, .nil⟩
    have hsel_inj : Function.Injective (topKFun K st.score) := topKFun_injective K st.score
    dsimp only [sweep]
    refine ⟨?_, trivial, ?_⟩
    · intro m₁ m₂ heq
      have h1 : prefixes (topKFun K st.score m₁).1 = prefixes (topKFun K st.score m₂).1 :=
        congrArg Prod.fst heq
      have h2 : (topKFun K st.score m₁).2 = (topKFun K st.score m₂).2 :=
        congrFun (congrArg Prod.snd heq) 0
      exact hsel_inj (Prod.ext (hInj h1) h2)
    · intro m
      refine ⟨(topKFun K st.score m).1, rfl, ?_, ?_⟩
      · have hsc := st.score_eq_sum_rowProb hCanon (topKFun K st.score m).1
          (topKFun K st.score m).2
        rw [Fintype.sum_unique] at hsc
        have hfun : ∀ g : Fin 0 → Fin d,
            Fin.cons (topKFun K st.score m).2 g = fun _ : Fin 1 ↦ (topKFun K st.score m).2 :=
          fun g ↦ funext fun i ↦ by rw [Fin.eq_zero i]; rfl
        rw [hfun] at hsc
        exact hsc
      · intro b l
        match b with
        | .cons b₀ .nil =>
          rw [DownMPSTopK.evalVec_last, branchRow_eq, RowMPS.evalVec_cons]
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, RowMPS.evalVec_nil, mul_one]
          rfl
  | α, d, N + 1, b0, bL, .cons b1 bRest, ⟨kCount, bR, prefixes, head, .cons q1 tail⟩,
      hCanon, hInj => by
    let st : RowTopKState α d (N + 1) b0 bL (.cons b1 bRest) :=
      ⟨kCount, bR, prefixes, head, .cons q1 tail⟩
    let sel := topKFun K st.score
    let step := mkTopKQRStep prefixes head q1 tail sel
    have hTail : tail.IsAllRightDownIsometric :=
      ((RowMPS.isAllRightDownIsometric_cons q1 tail).mp hCanon).2
    have hsel_inj : Function.Injective sel := topKFun_injective K st.score
    have hpref_inj : Function.Injective step.nextState.prefixes := by
      intro m₁ m₂ heq
      have h1 := step.prefixes_eq m₁
      have h2 := step.prefixes_eq m₂
      rw [h1, h2] at heq
      have hf := hInj (congrArg Prod.fst heq)
      have hs := congrArg Prod.snd heq
      have hpair : sel (Fin.cast step.kCount_eq m₁) = sel (Fin.cast step.kCount_eq m₂) :=
        Prod.ext hf hs
      have hc := hsel_inj hpair
      exact Fin.ext (by simpa using congrArg Fin.val hc)
    obtain ⟨hsub_inj, hsub_left, hsub_ex⟩ :=
      sweep_exact K step.nextState (step.nextState_isRightCanonical hTail) hpref_inj
    have hsw : sweep K st =
        { kOut := (sweep K step.nextState).kOut
          strings := fun m ↦
            let p := (sweep K step.nextState).strings m
            (p.1.1, Fin.cons p.1.2 p.2)
          probs := (sweep K step.nextState).probs
          downMPS := .cons step.U (sweep K step.nextState).downMPS } := by
      rfl
    change Function.Injective (sweep K st).strings ∧
      (sweep K st).downMPS.IsLeftCanonical ∧
      (∀ m : Fin (sweep K st).kOut, ∃ k₀ : Fin st.kCount,
        ((sweep K st).strings m).1 = st.prefixes k₀ ∧
        (sweep K st).probs m = (st.branchRow k₀).rowProb ((sweep K st).strings m).2 ∧
        ∀ (b : BondIdx (.cons b0 (.cons b1 bRest))) (l : Fin bL),
          (sweep K st).downMPS.evalVec m b l =
            (st.branchRow k₀).evalVec ((sweep K st).strings m).2 b l)
    rw [hsw]
    refine ⟨?_, ⟨step.isLeftIso, hsub_left⟩, ?_⟩
    · intro m₁ m₂ heq
      dsimp only at heq
      apply hsub_inj
      have h1 := (Prod.mk.inj heq).1
      have h2 : ((sweep K step.nextState).strings m₁).1.2 =
          ((sweep K step.nextState).strings m₂).1.2 := by
        simpa using congrFun (Prod.mk.inj heq).2 0
      have h3 : ((sweep K step.nextState).strings m₁).2 =
          ((sweep K step.nextState).strings m₂).2 := by
        funext i
        simpa using congrFun (Prod.mk.inj heq).2 i.succ
      exact Prod.ext (Prod.ext h1 h2) h3
    · intro m
      obtain ⟨mMid, hm_pref, hm_prob, hm_eval⟩ := hsub_ex m
      let midCast : Fin (min K (Fintype.card (Fin kCount × Fin d))) :=
        Fin.cast step.kCount_eq mMid
      refine ⟨(sel midCast).1, ?_, ?_, ?_⟩
      · have hp := step.prefixes_eq mMid
        change ((sweep K step.nextState).strings m).1.1 = prefixes (sel midCast).1
        rw [hm_pref]
        exact congrArg Prod.fst hp
      · have hp2 : ((sweep K step.nextState).strings m).1.2 = (sel midCast).2 := by
          rw [hm_pref]
          exact congrArg Prod.snd (step.prefixes_eq mMid)
        change (sweep K step.nextState).probs m =
          (RowMPS.cons (head (sel midCast).1) (.cons q1 tail)).rowProb
            (Fin.cons ((sweep K step.nextState).strings m).1.2
              ((sweep K step.nextState).strings m).2)
        rw [hm_prob, hp2]
        have hrp := mkTopKQRStep_rowProb prefixes head q1 tail sel midCast
          ((sweep K step.nextState).strings m).2
        have hmCast : Fin.cast step.kCount_eq.symm midCast = mMid := by simp [midCast]
        simpa [step, hmCast] using hrp
      · intro b l
        match b with
        | .cons b₀ bR' =>
          have hp2 : ((sweep K step.nextState).strings m).1.2 = (sel midCast).2 := by
            rw [hm_pref]
            exact congrArg Prod.snd (step.prefixes_eq mMid)
          dsimp only
          rw [DownMPSTopK.evalVec_cons, hp2]
          have hvec : (fun r ↦ (sweep K step.nextState).downMPS.evalVec m bR' r) =
              (step.nextState.branchRow mMid).evalVec ((sweep K step.nextState).strings m).2 bR' :=
            funext fun r ↦ hm_eval bR' r
          rw [hvec]
          exact step.evalVec_eq mMid ((sweep K step.nextState).strings m).2 b₀ bR' l

/-- **Complete support recovery of Algorithm 5**: if the total number of positive-weight pairs
`(k₀, σ)` across the row is at most `K`, then `st.sweep K` recovers EVERY such `(k₀, σ)`. -/
theorem sweep_recovers_support (K : ℕ) :
    ∀ {α : Type*} {d N b0 bL : ℕ} {bRest : DimVec N}
      (st : RowTopKState α d N b0 bL bRest),
      st.IsRightCanonical →
      (Finset.univ.filter fun p : Fin st.kCount × (Fin (N + 1) → Fin d) ↦
        0 < (st.branchRow p.1).rowProb p.2).card ≤ K →
      ∀ (k₀ : Fin st.kCount) (σ : Fin (N + 1) → Fin d),
        0 < (st.branchRow k₀).rowProb σ →
        ∃ m : Fin (st.sweep K).kOut, (st.sweep K).strings m = (st.prefixes k₀, σ)
  | α, d, 0, b0, bL, .nil, ⟨kCount, 1, prefixes, head, .nil⟩, hCanon, hCard, k₀, σ, hpos => by
    let st : RowTopKState α d 0 b0 bL .nil := ⟨kCount, 1, prefixes, head, .nil⟩
    have hscore_eq : ∀ p : Fin kCount × Fin d,
        st.score p = (st.branchRow p.1).rowProb (fun _ : Fin 1 ↦ p.2) := by
      intro p
      have hsc := st.score_eq_sum_rowProb hCanon p.1 p.2
      rw [Fintype.sum_unique] at hsc
      have hfun : Fin.cons p.2 (default : Fin 0 → Fin d) = fun _ : Fin 1 ↦ p.2 := by
        funext i; rw [Fin.eq_zero i]; rfl
      rw [hfun] at hsc
      exact hsc
    have hscore_card :
        (Finset.univ.filter fun p : Fin kCount × Fin d ↦ 0 < st.score p).card ≤ K := by
      let e : (Fin kCount × Fin d) ≃ (Fin kCount × (Fin 1 → Fin d)) :=
        Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) (Fin d)).symm
      have hcard_eq :
          (Finset.univ.filter fun p : Fin kCount × Fin d ↦ 0 < st.score p).card =
            (Finset.univ.filter fun p : Fin kCount × (Fin 1 → Fin d) ↦
              0 < (st.branchRow p.1).rowProb p.2).card := by
        refine Finset.card_bij (fun p _ ↦ e p) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact (hscore_eq p) ▸ hp
        · intro p₁ _ p₂ _ h; exact e.injective h
        · intro q hq
          refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          have heq : (fun _ : Fin 1 ↦ q.2 0) = q.2 := funext fun i ↦ by rw [Fin.eq_zero i]
          simpa [e, hscore_eq, heq] using hq
      rw [hcard_eq]
      exact hCard
    have hσ_eq : (fun _ : Fin 1 ↦ σ 0) = σ := funext fun i ↦ by rw [Fin.eq_zero i]
    have hpos_score : 0 < st.score (k₀, σ 0) := by
      rw [hscore_eq, hσ_eq]
      exact hpos
    have hmem : (k₀, σ 0) ∈ topKList K st.score :=
      mem_topKList_of_pos hscore_card hpos_score
    obtain ⟨m, hm⟩ := (mem_topKList_iff_exists_topKFun K st.score (k₀, σ 0)).mp hmem
    refine ⟨m, ?_⟩
    change (prefixes (topKFun K st.score m).1, fun _ ↦ (topKFun K st.score m).2) =
      (prefixes k₀, σ)
    rw [hm, hσ_eq]
  | α, d, N + 1, b0, bL, .cons b1 bRest, ⟨kCount, bR, prefixes, head, .cons q1 tail⟩,
      hCanon, hCard, k₀, σ, hpos => by
    let st : RowTopKState α d (N + 1) b0 bL (.cons b1 bRest) :=
      ⟨kCount, bR, prefixes, head, .cons q1 tail⟩
    let sel := topKFun K st.score
    let step := mkTopKQRStep prefixes head q1 tail sel
    have hTail : tail.IsAllRightDownIsometric :=
      ((RowMPS.isAllRightDownIsometric_cons q1 tail).mp hCanon).2
    have hscore_card :
        (Finset.univ.filter fun p : Fin kCount × Fin d ↦ 0 < st.score p).card ≤ K := by
      have hstep_le := card_pos_le_of_sum_pos
        (f := fun (p : Fin kCount × Fin d) (σ' : Fin (N + 1) → Fin d) ↦
          (st.branchRow p.1).rowProb (Fin.cons p.2 σ'))
      have hcard1 :
          (Finset.univ.filter fun p : Fin kCount × Fin d ↦ 0 < st.score p).card =
            (Finset.univ.filter fun p : Fin kCount × Fin d ↦
              0 < ∑ σ' : Fin (N + 1) → Fin d,
                (st.branchRow p.1).rowProb (Fin.cons p.2 σ')).card := by
        congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [st.score_eq_sum_rowProb hCanon p.1 p.2]
      have hcard2 :
          (Finset.univ.filter fun q : (Fin kCount × Fin d) × (Fin (N + 1) → Fin d) ↦
              0 < (st.branchRow q.1.1).rowProb (Fin.cons q.1.2 q.2)).card =
            (Finset.univ.filter fun p : Fin kCount × (Fin (N + 2) → Fin d) ↦
              0 < (st.branchRow p.1).rowProb p.2).card := by
        let e : ((Fin kCount × Fin d) × (Fin (N + 1) → Fin d)) ≃
            (Fin kCount × (Fin (N + 2) → Fin d)) :=
          (Equiv.prodAssoc _ _ _).trans
            (Equiv.prodCongr (Equiv.refl _) (Fin.consEquiv fun _ : Fin (N + 2) ↦ Fin d))
        refine Finset.card_bij (fun q _ ↦ e q) ?_ ?_ ?_
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact hq
        · intro q₁ _ q₂ _ h; exact e.injective h
        · intro p hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          have hcons : Fin.cons (p.2 0) (p.2 ∘ Fin.succ) = p.2 := by
            funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
          simpa [e, hcons] using hp
      have hCard' :
          (Finset.univ.filter fun p : Fin kCount × (Fin (N + 2) → Fin d) ↦
            0 < (st.branchRow p.1).rowProb p.2).card ≤ K := hCard
      omega
    have hcons_σ : Fin.cons (σ 0) (σ ∘ Fin.succ) = σ := by
      funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    have hscore_pos : 0 < st.score (k₀, σ 0) := by
      rw [st.score_eq_sum_rowProb hCanon k₀ (σ 0)]
      have hle := Finset.single_le_sum
        (f := fun σ' : Fin (N + 1) → Fin d ↦ (st.branchRow k₀).rowProb (Fin.cons (σ 0) σ'))
        (fun σ' _ ↦ (st.branchRow k₀).rowProb_nonneg _) (Finset.mem_univ (σ ∘ Fin.succ))
      rw [hcons_σ] at hle
      exact lt_of_lt_of_le hpos hle
    have hmem : (k₀, σ 0) ∈ topKList K st.score :=
      mem_topKList_of_pos hscore_card hscore_pos
    obtain ⟨m₀, hm₀⟩ := (mem_topKList_iff_exists_topKFun K st.score (k₀, σ 0)).mp hmem
    have hnext_card :
        (Finset.univ.filter fun p : Fin step.nextState.kCount × (Fin (N + 1) → Fin d) ↦
          0 < (step.nextState.branchRow p.1).rowProb p.2).card ≤ K := by
      have hsel_inj : Function.Injective sel := topKFun_injective K st.score
      let inj : Fin step.nextState.kCount × (Fin (N + 1) → Fin d) →
          Fin kCount × (Fin (N + 2) → Fin d) :=
        fun p ↦ ((sel (Fin.cast step.kCount_eq p.1)).1,
          Fin.cons (sel (Fin.cast step.kCount_eq p.1)).2 p.2)
      have hinj : Function.Injective inj := by
        intro p₁ p₂ heq
        simp only [inj] at heq
        have h1 := (Prod.mk.inj heq).1
        have h2 : (sel (Fin.cast step.kCount_eq p₁.1)).2 =
            (sel (Fin.cast step.kCount_eq p₂.1)).2 := by
          simpa using congrFun (Prod.mk.inj heq).2 0
        have h3 : p₁.2 = p₂.2 := by
          funext i
          simpa using congrFun (Prod.mk.inj heq).2 i.succ
        have hc := hsel_inj (Prod.ext h1 h2)
        exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val hc)) h3
      have hle :
          (Finset.univ.filter fun p : Fin step.nextState.kCount × (Fin (N + 1) → Fin d) ↦
              0 < (step.nextState.branchRow p.1).rowProb p.2).card ≤
            (Finset.univ.filter fun p : Fin kCount × (Fin (N + 2) → Fin d) ↦
              0 < (st.branchRow p.1).rowProb p.2).card := by
        refine Finset.card_le_card_of_injOn inj ?_ (fun _ _ _ _ h ↦ hinj h)
        intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hrp := mkTopKQRStep_rowProb prefixes head q1 tail sel
          (Fin.cast step.kCount_eq p.1) p.2
        have hcast : Fin.cast step.kCount_eq.symm (Fin.cast step.kCount_eq p.1) = p.1 := by simp
        simpa [step, hcast, inj, branchRow] using hrp ▸ hp
      exact hle.trans hCard
    have hsel0 : sel m₀ = (k₀, σ 0) := hm₀
    let m₀' : Fin step.nextState.kCount := Fin.cast step.kCount_eq.symm m₀
    have hm₀_pos : 0 < (step.nextState.branchRow m₀').rowProb (σ ∘ Fin.succ) := by
      have hrp := mkTopKQRStep_rowProb prefixes head q1 tail sel m₀ (σ ∘ Fin.succ)
      change (step.nextState.branchRow m₀').rowProb (σ ∘ Fin.succ) =
        (RowMPS.cons (head (sel m₀).1) (.cons q1 tail)).rowProb (Fin.cons (sel m₀).2 (σ ∘ Fin.succ))
        at hrp
      rw [hrp, hsel0, hcons_σ]
      exact hpos
    obtain ⟨m, hm⟩ := sweep_recovers_support K step.nextState
      (step.nextState_isRightCanonical hTail) hnext_card m₀' (σ ∘ Fin.succ) hm₀_pos
    refine ⟨m, ?_⟩
    change (((sweep K step.nextState).strings m).1.1,
      Fin.cons ((sweep K step.nextState).strings m).1.2 ((sweep K step.nextState).strings m).2) =
      (prefixes k₀, σ)
    rw [hm]
    have hp := step.prefixes_eq m₀'
    have hcast : Fin.cast step.kCount_eq m₀' = m₀ := by simp [m₀']
    rw [hp, hcast, hsel0, hcons_σ]

end RowTopKState

/-! ### Formalization Note Counterexample: Algorithm 5 Probability Double-Multiplication -/

/-- **Counterexample to Algorithm 5 probability multiplication (`main.tex`, lines 549, 605)**:
on a `1 × 2` GHZ row `(|00⟩ + |11⟩) / √2` with `K = 2`, after projecting `B_{11}` onto the top-2
spins without dividing by `√p` and shifting via `mkTopKQRStep`, the site-2 local score
`p(k, σ_{12}) = Tr[B_{12}^{k, σ_{12}} (B_{12}^{k, σ_{12}})ᴴ]` is already the exact joint
probability `1/2`, whereas multiplying `p_{11}(k) · p(k, σ_{12})` as written in lines 549 and 605
yields `1/4 ≠ 1/2`. -/
theorem alg5_double_mul_prob_counterexample :
    ∃ (head : Fin 2 → Fin 1 → Matrix (Fin 1) (Fin 2) ℂ)
      (q1 : Fin 2 → Fin 1 → Matrix (Fin 2) (Fin 1) ℂ),
      let r : RowMPS 2 (.cons 1 (.cons 1 .nil)) 1 := .cons head (.cons q1 .nil)
      r.IsRightCanonical ∧ r.normSq = 1 ∧
      let st0 : RowTopKState Unit 2 1 1 1 (.cons 1 .nil) :=
        { kCount := 1, bR := 2, prefixes := fun _ ↦ (), head := fun _ ↦ head,
          tail := .cons q1 .nil }
      let sel0 := topKFun 2 st0.score
      let step := RowTopKState.mkTopKQRStep st0.prefixes st0.head q1 .nil sel0
      ∃ (m : Fin step.nextState.kCount) (σ₁ : Fin 2),
        let k0 := sel0 (Fin.cast step.kCount_eq m)
        let p11 := st0.score k0
        let p12 := step.nextState.score (m, σ₁)
        let σ : Fin 2 → Fin 2 := Fin.cons k0.2 (fun _ ↦ σ₁)
        p12 = r.rowProb σ ∧ p11 * p12 ≠ r.rowProb σ := by
  let invSqrt2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let head : Fin 2 → Fin 1 → Matrix (Fin 1) (Fin 2) ℂ :=
    fun σ _ ↦ Matrix.of fun _ j ↦ if σ = j then invSqrt2 else 0
  let q1 : Fin 2 → Fin 1 → Matrix (Fin 2) (Fin 1) ℂ :=
    fun σ _ ↦ Matrix.of fun i _ ↦ if σ = i then 1 else 0
  have hq1_iso : IsRightDownIsometry q1 := (isRightDownIsometry_iff q1).mpr <| by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [q1, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hCanon : (RowMPS.cons head (.cons q1 .nil)).IsRightCanonical := by
    rw [RowMPS.isRightCanonical_cons, RowMPS.isAllRightDownIsometric_cons]
    exact ⟨hq1_iso, RowMPS.isAllRightDownIsometric_nil⟩
  have hsq : ‖invSqrt2‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨head, q1, hCanon, ?_, ?_⟩
  · rw [RowMPS.normSq_eq_sum_centerMarginal _ hCanon, Fin.sum_univ_two,
      RowMPS.centerMarginal_eq_sum_sq, RowMPS.centerMarginal_eq_sum_sq]
    have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := Fin.zero_ne_one.symm
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, head, Matrix.of_apply, ↓reduceIte,
      Fin.zero_ne_one, h10, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add, hsq]
    norm_num
  · let st0 : RowTopKState Unit 2 1 1 1 (.cons 1 .nil) :=
      { kCount := 1, bR := 2, prefixes := fun _ ↦ (), head := fun _ ↦ head,
        tail := .cons q1 .nil }
    let sel0 := topKFun 2 st0.score
    let step := RowTopKState.mkTopKQRStep st0.prefixes st0.head q1 .nil sel0
    have hstep_pos : 0 < step.nextState.kCount := by
      rw [step.kCount_eq]
      simp
    let m0 : Fin step.nextState.kCount := ⟨0, hstep_pos⟩
    let k0 := sel0 (Fin.cast step.kCount_eq m0)
    have hsc : step.nextState.score (m0, k0.2) =
        (RowMPS.cons head (.cons q1 .nil)).rowProb (Fin.cons k0.2 (fun _ ↦ k0.2)) := by
      have h := step.nextState.score_eq_sum_rowProb
        (step.nextState_isRightCanonical RowMPS.isAllRightDownIsometric_nil) m0 k0.2
      rw [Fintype.sum_unique] at h
      have hf : ∀ g : Fin 0 → Fin 2, Fin.cons k0.2 g = fun _ : Fin 1 ↦ k0.2 :=
        fun g ↦ funext fun i ↦ by rw [Fin.eq_zero i]; rfl
      rw [hf] at h
      have hrp := RowTopKState.mkTopKQRStep_rowProb st0.prefixes st0.head q1 .nil sel0
        (Fin.cast step.kCount_eq m0) (fun _ : Fin 1 ↦ k0.2)
      have hcast : Fin.cast step.kCount_eq.symm (Fin.cast step.kCount_eq m0) = m0 := by simp
      rw [h]
      simpa [step, hcast, k0, st0] using hrp
    refine ⟨m0, k0.2, hsc, ?_⟩
    have hp11 : st0.score k0 = (1 / 2 : ℝ) := by
      change (RowMPS.cons head (.cons q1 .nil)).centerMarginal k0.2 = (1 / 2 : ℝ)
      rw [RowMPS.centerMarginal_eq_sum_sq]
      generalize hx : k0.2 = x
      fin_cases x <;> simp [Fin.sum_univ_two, head, hsq]
    have hrow : (RowMPS.cons head (.cons q1 .nil)).rowProb (Fin.cons k0.2 (fun _ ↦ k0.2)) =
        (1 / 2 : ℝ) := by
      rw [RowMPS.rowProb_eq, sum_bondIdx_cons]
      simp_rw [sum_bondIdx_cons, sum_bondIdx_nil, Fin.sum_univ_one]
      generalize hx : k0.2 = x
      fin_cases x <;>
        simp [head, q1, Matrix.mulVec, dotProduct, RowMPS.evalVec_cons, RowMPS.evalVec_nil, hsq]
    change st0.score k0 * step.nextState.score (m0, k0.2) ≠
      (RowMPS.cons head (.cons q1 .nil)).rowProb (Fin.cons k0.2 (fun _ ↦ k0.2))
    rw [hsc, hp11, hrow]
    norm_num

end Papers.arxiv_2602_02245

end
