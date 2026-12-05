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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2602_02245.LinearAlgebra
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Two-Dimensional PEPS, Isometric Tensor Network States, and Row Contractions

Core definitions and exact contraction theorems for §3
(`main.tex`, lines 322–459):

- **Vertical bond dimensions & index tuples**: `DimVec N`, `DimVec.BondIdx v`, `DimVec.ones N`.
- **5-leg row MPOs and 2D PEPS / isoTNS** (`eq:state_2d`, `eq:peps`, `eq:2d_iso_tns`):
  `IsUpLeftIsometry`, `RowMPO`, `PEPSGrid`, `PEPS`, `PEPSGrid.IsIsoTNS`.
- **Isometry contraction theorems**: `RowMPO.sum_evalVec_mul_star`, `RowMPO.sum_eval_mul_star`,
  and the multi-row tail isometry theorem `PEPSGrid.sum_evalVec_mul_star`.
- **Row MPS and sampled boundary MPS** (`eq:R1`, `eq:2d_tns_Lsample`, `eq:R2`):
  `IsRightDownIsometry`, `IsLeftDownIsometry`, `RowMPS`, `DownMPS`, right-down isometry
  contraction `RowMPS.sum_evalVec_mul_star`, exact MPO-MPS contraction `RowMPS.contractDownMPO`,
  and right-to-left thin-LQ canonicalization `RowMPS.canonicalize` / `contractAndCanonicalize`.
-/

public section

namespace Papers.arxiv_2602_02245

open Matrix Finset

/-! ### Sum-Reordering Helpers -/

private lemma sum_swap_3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    ∑ a : α, ∑ b : β, ∑ c : γ, f a b c = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := by
  calc
    ∑ a : α, ∑ b : β, ∑ c : γ, f a b c
        = ∑ a : α, ∑ c : γ, ∑ b : β, f a b c :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := Finset.sum_comm

private lemma sum_mul_factor_4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (g : γ → δ → ℂ) (h : α → β → γ → δ → ℂ) :
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, g c d * h a b c d =
      ∑ c : γ, ∑ d : δ, g c d * ∑ a : α, ∑ b : β, h a b c d := by
  calc
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, g c d * h a b c d
        = ∑ c : γ, ∑ a : α, ∑ b : β, ∑ d : δ, g c d * h a b c d :=
          sum_swap_3 (fun a b c ↦ ∑ d : δ, g c d * h a b c d)
    _ = ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, g c d * h a b c d :=
          Finset.sum_congr rfl fun c _ ↦ sum_swap_3 (fun a b d ↦ g c d * h a b c d)
    _ = ∑ c : γ, ∑ d : δ, g c d * ∑ a : α, ∑ b : β, h a b c d := by
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]

/-! ### Vertical Bond Dimension Vectors and Index Tuples -/

/-- A length-`N` vector of vertical virtual bond dimensions across a 2D lattice row. -/
inductive DimVec : ℕ → Type where
  /-- Empty dimension vector (`N = 0`). -/
  | nil : DimVec 0
  /-- Prepend bond dimension `head` to a length-`N` dimension vector. -/
  | cons {N : ℕ} (head : ℕ) (tail : DimVec N) : DimVec (N + 1)

namespace DimVec

/-- The boundary dimension vector of `N` trivial (`1`-dimensional) vertical bonds. -/
@[expose] def ones : (N : ℕ) → DimVec N
  | 0 => .nil
  | N + 1 => .cons 1 (ones N)

/-- Maximum entry of a dimension vector. -/
def maxDim : ∀ {N : ℕ}, DimVec N → ℕ
  | _, .nil => 1
  | _, .cons h t => max h t.maxDim

/-- `maxDim` of `DimVec.nil` is `1`. -/
theorem maxDim_nil : DimVec.nil.maxDim = 1 := by rfl

/-- `maxDim` of `DimVec.cons h t` is `max h t.maxDim`. -/
theorem maxDim_cons {N : ℕ} (h : ℕ) (t : DimVec N) : (DimVec.cons h t).maxDim = max h t.maxDim := by
  rfl

/-- Tuple of vertical bond indices corresponding to `v : DimVec N`. -/
inductive BondIdx : ∀ {N : ℕ}, DimVec N → Type where
  /-- Empty bond index tuple (`N = 0`). -/
  | nil : BondIdx .nil
  /-- Prepend a vertical bond index `head : Fin h` to `tail : BondIdx t`. -/
  | cons {N h : ℕ} {t : DimVec N} (head : Fin h) (tail : BondIdx t) : BondIdx (.cons h t)

/-- Equivalence between `Unit` and `BondIdx .nil`. -/
@[expose] def nilEquiv : Unit ≃ BondIdx .nil where
  toFun _ := .nil
  invFun _ := ()
  left_inv _ := rfl
  right_inv
    | .nil => rfl

/-- Equivalence between `Fin h × BondIdx t` and `BondIdx (.cons h t)`. -/
@[expose] def consEquiv {N : ℕ} (h : ℕ) (t : DimVec N) :
    (Fin h × BondIdx t) ≃ BondIdx (.cons h t) where
  toFun p := .cons p.1 p.2
  invFun
    | .cons a b => (a, b)
  left_inv _ := rfl
  right_inv
    | .cons _ _ => rfl

/-- `Fintype` instance on `BondIdx v`. -/
@[expose, instance_reducible] def instFintypeBondIdx : ∀ {N : ℕ} (v : DimVec N), Fintype (BondIdx v)
  | _, .nil => Fintype.ofEquiv Unit nilEquiv
  | _, .cons h t =>
    let _ := instFintypeBondIdx t
    Fintype.ofEquiv (Fin h × BondIdx t) (consEquiv h t)

/-- `DecidableEq` instance on `BondIdx v`. -/
@[expose, instance_reducible] def instDecidableEqBondIdx :
    ∀ {N : ℕ} (v : DimVec N), DecidableEq (BondIdx v)
  | _, .nil => fun a b ↦
    match a, b with
    | .nil, .nil => isTrue rfl
  | _, .cons _ t => fun a b ↦
    match a, b with
    | .cons a1 a2, .cons b1 b2 =>
      if h1 : a1 = b1 then
        match instDecidableEqBondIdx t a2 b2 with
        | isTrue h2 => isTrue (by rw [h1, h2])
        | isFalse h2 => isFalse (fun h ↦ by cases h; exact h2 rfl)
      else isFalse (fun h ↦ by cases h; exact h1 rfl)

attribute [instance] instFintypeBondIdx instDecidableEqBondIdx

/-- Summing over `BondIdx .nil` evaluates at `.nil`. -/
theorem sum_bondIdx_nil {α : Type*} [AddCommMonoid α] (f : BondIdx .nil → α) :
    ∑ b : BondIdx .nil, f b = f .nil := by
  rw [← Fintype.sum_equiv nilEquiv (fun _ ↦ f .nil) f (fun _ ↦ rfl)]
  simp

/-- Summing over `BondIdx (.cons h t)` splits into a double sum over `Fin h` and `BondIdx t`. -/
theorem sum_bondIdx_cons {N h : ℕ} {t : DimVec N} {α : Type*} [AddCommMonoid α]
    (f : BondIdx (.cons h t) → α) :
    ∑ b : BondIdx (.cons h t), f b = ∑ b0 : Fin h, ∑ bRest : BondIdx t, f (.cons b0 bRest) := by
  rw [← Fintype.sum_equiv (consEquiv h t) (fun p ↦ f (.cons p.1 p.2)) f (fun _ ↦ rfl),
    Fintype.sum_prod_type]

/-- Canonical unit index for the trivial boundary `DimVec.ones N`. -/
def onesIdx : (N : ℕ) → BondIdx (ones N)
  | 0 => .nil
  | N + 1 => .cons 0 (onesIdx N)

/-- `onesIdx 0 = .nil`. -/
theorem onesIdx_zero : onesIdx 0 = .nil := by rfl

/-- `onesIdx (N + 1) = .cons 0 (onesIdx N)`. -/
theorem onesIdx_succ (N : ℕ) : onesIdx (N + 1) = .cons 0 (onesIdx N) := by rfl

/-- Every index of `BondIdx (DimVec.ones N)` equals `onesIdx N`. -/
theorem eq_onesIdx : ∀ {N : ℕ} (u : BondIdx (ones N)), u = onesIdx N
  | 0, .nil => rfl
  | _ + 1, .cons a u' => by
    have ha : a = 0 := Subsingleton.elim a 0
    rw [ha, eq_onesIdx u']
    rfl

end DimVec

open DimVec

/-! ### 5-Leg Row MPOs, Up-Left Isometries, and 2D PEPS Grids -/

/-- The **up-left isometry** condition for a 5-leg 2D isoTNS site tensor
`W : Fin d → Fin u0 → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ`
(`eq:2d_iso_tns`, `main.tex`, lines 119, 349):
contracting `W` with its conjugate over incoming legs `(σ, b, r)` gives the identity on
outgoing legs `(u, l)`. -/
def IsUpLeftIsometry {d u0 b0 bL bR : ℕ}
    (W : Fin d → Fin u0 → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ) : Prop :=
  ∀ (u u' : Fin u0) (l l' : Fin bL),
    ∑ σ : Fin d, ∑ b : Fin b0, ∑ r : Fin bR,
      W σ u b l r * star (W σ u' b l' r) = if u = u' ∧ l = l' then 1 else 0

/-- Characterization of `IsUpLeftIsometry`. -/
theorem isUpLeftIsometry_iff {d u0 b0 bL bR : ℕ}
    (W : Fin d → Fin u0 → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ) :
    IsUpLeftIsometry W ↔
      ∀ (u u' : Fin u0) (l l' : Fin bL),
        ∑ σ : Fin d, ∑ b : Fin b0, ∑ r : Fin bR,
          W σ u b l r * star (W σ u' b l' r) = if u = u' ∧ l = l' then 1 else 0 := by
  rfl

/-- A row Matrix Product Operator (MPO) of width `N`, physical dimension `d`, upward vertical bond
dimensions `vUp`, downward vertical bond dimensions `vDown`, and left open horizontal bond `bL`
(right horizontal boundary `1`). -/
inductive RowMPO (d : ℕ) : ∀ {N : ℕ}, DimVec N → DimVec N → ℕ → Type where
  /-- Empty row MPO with right horizontal boundary `1`. -/
  | nil : RowMPO d .nil .nil 1
  /-- Prepend a 5-leg site tensor to a row MPO of width `N`. -/
  | cons {N u0 b0 bL bR : ℕ} {uRest bRest : DimVec N}
      (site : Fin d → Fin u0 → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ)
      (tail : RowMPO d uRest bRest bR) :
      RowMPO d (.cons u0 uRest) (.cons b0 bRest) bL

namespace RowMPO

/-- Maximum horizontal or vertical bond dimension occurring in a `RowMPO`. -/
def maxBond {d : ℕ} : ∀ {N : ℕ} {vUp vDown : DimVec N} {bL : ℕ},
    RowMPO d vUp vDown bL → ℕ
  | _, _, _, _, .nil => 1
  | _, _, _, bL, .cons (u0 := u0) (b0 := b0) _ tail => max (max bL (max u0 b0)) tail.maxBond

/-- `maxBond` of `RowMPO.nil`. -/
theorem maxBond_nil {d : ℕ} : (RowMPO.nil : RowMPO d .nil .nil 1).maxBond = 1 := by rfl

/-- `maxBond` of `RowMPO.cons`. -/
theorem maxBond_cons {d N u0 b0 bL bR : ℕ} {uRest bRest : DimVec N}
    (site : Fin d → Fin u0 → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ)
    (tail : RowMPO d uRest bRest bR) :
    (RowMPO.cons site tail).maxBond = max (max bL (max u0 b0)) tail.maxBond := by rfl

/-- Contract a row MPO horizontally at physical row `σ : Fin N → Fin d`, up-bonds `u`, and
down-bonds `b`, returning a vector on the left open horizontal bond `Fin bL`. -/
def evalVec {d : ℕ} : ∀ {N : ℕ} {vUp vDown : DimVec N} {bL : ℕ},
    RowMPO d vUp vDown bL → (Fin N → Fin d) → BondIdx vUp → BondIdx vDown → Fin bL → ℂ
  | _, _, _, _, .nil, _, .nil, .nil, _ => 1
  | _, _, _, _, .cons site tail, σ, .cons u0 uRest, .cons b0 bRest, l =>
    (site (σ 0) u0 b0 *ᵥ tail.evalVec (σ ∘ Fin.succ) uRest bRest) l

/-- `evalVec` on `RowMPO.nil`. -/
theorem evalVec_nil {d : ℕ} (σ : Fin 0 → Fin d) (l : Fin 1) :
    (RowMPO.nil : RowMPO d .nil .nil 1).evalVec σ .nil .nil l = 1 := by rfl

/-- `evalVec` on `RowMPO.cons`. -/
theorem evalVec_cons {d N u0 b0 bL bR : ℕ} {uRest bRest : DimVec N}
    (site : Fin d → Fin u0 → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ)
    (tail : RowMPO d uRest bRest bR) (σ : Fin (N + 1) → Fin d)
    (u₀ : Fin u0) (uR : BondIdx uRest) (b₀ : Fin b0) (bR' : BondIdx bRest) (l : Fin bL) :
    (RowMPO.cons site tail).evalVec σ (.cons u₀ uR) (.cons b₀ bR') l =
      (site (σ 0) u₀ b₀ *ᵥ tail.evalVec (σ ∘ Fin.succ) uR bR') l := by rfl

/-- Scalar contraction of a closed row MPO (`bL = 1`). -/
def eval {d N : ℕ} {vUp vDown : DimVec N} (row : RowMPO d vUp vDown 1)
    (σ : Fin N → Fin d) (u : BondIdx vUp) (b : BondIdx vDown) : ℂ :=
  row.evalVec σ u b 0

/-- `RowMPO.eval` evaluates `RowMPO.evalVec` at left bond `0`. -/
theorem eval_eq {d N : ℕ} {vUp vDown : DimVec N} (row : RowMPO d vUp vDown 1)
    (σ : Fin N → Fin d) (u : BondIdx vUp) (b : BondIdx vDown) :
    row.eval σ u b = row.evalVec σ u b 0 := by rfl

/-- Every site in the row MPO satisfies the up-left isometry condition. -/
def IsAllUpLeftIsometric {d : ℕ} : ∀ {N : ℕ} {vUp vDown : DimVec N} {bL : ℕ},
    RowMPO d vUp vDown bL → Prop
  | _, _, _, _, .nil => True
  | _, _, _, _, .cons site tail => IsUpLeftIsometry site ∧ tail.IsAllUpLeftIsometric

/-- `RowMPO.nil` is all-up-left-isometric. -/
theorem isAllUpLeftIsometric_nil {d : ℕ} :
    (RowMPO.nil : RowMPO d .nil .nil 1).IsAllUpLeftIsometric := by trivial

/-- Structural characterization of `RowMPO.IsAllUpLeftIsometric` on `cons`. -/
theorem isAllUpLeftIsometric_cons {d N u0 b0 bL bR : ℕ} {uRest bRest : DimVec N}
    (site : Fin d → Fin u0 → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ)
    (tail : RowMPO d uRest bRest bR) :
    (RowMPO.cons site tail).IsAllUpLeftIsometric ↔
      IsUpLeftIsometry site ∧ tail.IsAllUpLeftIsometric := by rfl

/-- **Row-MPO isometry contraction theorem**: if every site of `row` is an up-left isometry,
then contracting `row` with its conjugate over physical indices `σ` and down-bonds `b` yields
the identity on `(u, l)`. -/
theorem sum_evalVec_mul_star {d : ℕ} :
    ∀ {N : ℕ} {vUp vDown : DimVec N} {bL : ℕ} (row : RowMPO d vUp vDown bL),
      row.IsAllUpLeftIsometric →
      ∀ (u u' : BondIdx vUp) (l l' : Fin bL),
        ∑ σ : Fin N → Fin d, ∑ b : BondIdx vDown,
            row.evalVec σ u b l * star (row.evalVec σ u' b l') =
          if u = u' ∧ l = l' then 1 else 0
  | _, _, _, _, .nil, _, .nil, .nil, l, l' => by
    have hll : l = l' := Subsingleton.elim l l'
    subst hll
    simp [sum_bondIdx_nil, evalVec]
  | N + 1, _, _, bL, .cons (u0 := u0) (b0 := b0) (bR := bR) (uRest := uRest) (bRest := bRest)
      site tail, hIso, .cons u₀ uR, .cons u₀' uR', l, l' => by
    have hSite : IsUpLeftIsometry site := hIso.1
    have hTail : tail.IsAllUpLeftIsometric := hIso.2
    have hsplit := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (N + 1) ↦ Fin d)).symm
      (fun σ : Fin (N + 1) → Fin d ↦
        ∑ b : BondIdx (.cons b0 bRest),
          (RowMPO.cons site tail).evalVec σ (.cons u₀ uR) b l *
            star ((RowMPO.cons site tail).evalVec σ (.cons u₀' uR') b l'))
      (fun p : Fin d × (Fin N → Fin d) ↦
        ∑ b₀ : Fin b0, ∑ bR' : BondIdx bRest,
          (site p.1 u₀ b₀ *ᵥ tail.evalVec p.2 uR bR') l *
            star ((site p.1 u₀' b₀ *ᵥ tail.evalVec p.2 uR' bR') l'))
      (fun σ ↦ by
        rw [sum_bondIdx_cons]
        rfl)
    rw [hsplit, Fintype.sum_prod_type]
    have hstep :
        ∀ (σ₀ : Fin d) (b₀ : Fin b0),
          ∑ σ' : Fin N → Fin d, ∑ bR' : BondIdx bRest,
              (site σ₀ u₀ b₀ *ᵥ tail.evalVec σ' uR bR') l *
                star ((site σ₀ u₀' b₀ *ᵥ tail.evalVec σ' uR' bR') l') =
            (if uR = uR' then 1 else 0) *
              ∑ r : Fin bR, site σ₀ u₀ b₀ l r * star (site σ₀ u₀' b₀ l' r) := by
      intro σ₀ b₀
      calc
        ∑ σ' : Fin N → Fin d, ∑ bR' : BondIdx bRest,
            (site σ₀ u₀ b₀ *ᵥ tail.evalVec σ' uR bR') l *
              star ((site σ₀ u₀' b₀ *ᵥ tail.evalVec σ' uR' bR') l')
            = ∑ σ' : Fin N → Fin d, ∑ bR' : BondIdx bRest,
                ∑ r : Fin bR, ∑ r' : Fin bR,
                  (site σ₀ u₀ b₀ l r * star (site σ₀ u₀' b₀ l' r')) *
                    (tail.evalVec σ' uR bR' r * star (tail.evalVec σ' uR' bR' r')) := by
              refine Finset.sum_congr rfl fun σ' _ ↦ Finset.sum_congr rfl fun bR' _ ↦ ?_
              simp only [Matrix.mulVec, dotProduct, star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r' _ ↦ ?_
              rw [star_mul']
              ring
        _ = ∑ r : Fin bR, ∑ r' : Fin bR,
              (site σ₀ u₀ b₀ l r * star (site σ₀ u₀' b₀ l' r')) *
                (∑ σ' : Fin N → Fin d, ∑ bR' : BondIdx bRest,
                  tail.evalVec σ' uR bR' r * star (tail.evalVec σ' uR' bR' r')) :=
              sum_mul_factor_4 (fun r r' ↦ site σ₀ u₀ b₀ l r * star (site σ₀ u₀' b₀ l' r'))
                (fun σ' bR' r r' ↦ tail.evalVec σ' uR bR' r * star (tail.evalVec σ' uR' bR' r'))
        _ = ∑ r : Fin bR, ∑ r' : Fin bR,
              (site σ₀ u₀ b₀ l r * star (site σ₀ u₀' b₀ l' r')) *
                (if uR = uR' ∧ r = r' then 1 else 0) := by
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun r' _ ↦ ?_
              rw [sum_evalVec_mul_star tail hTail uR uR' r r']
        _ = (if uR = uR' then 1 else 0) *
              ∑ r : Fin bR, site σ₀ u₀ b₀ l r * star (site σ₀ u₀' b₀ l' r) := by
              by_cases huR : uR = uR'
              · simp [huR]
              · simp [huR]
    calc
      ∑ σ₀ : Fin d, ∑ σ' : Fin N → Fin d, ∑ b₀ : Fin b0, ∑ bR' : BondIdx bRest,
          (site σ₀ u₀ b₀ *ᵥ tail.evalVec σ' uR bR') l *
            star ((site σ₀ u₀' b₀ *ᵥ tail.evalVec σ' uR' bR') l')
          = ∑ σ₀ : Fin d, ∑ b₀ : Fin b0, ∑ σ' : Fin N → Fin d, ∑ bR' : BondIdx bRest,
              (site σ₀ u₀ b₀ *ᵥ tail.evalVec σ' uR bR') l *
                star ((site σ₀ u₀' b₀ *ᵥ tail.evalVec σ' uR' bR') l') := by
            refine Finset.sum_congr rfl fun σ₀ _ ↦ ?_
            exact Finset.sum_comm
      _ = (if uR = uR' then 1 else 0) *
            ∑ σ₀ : Fin d, ∑ b₀ : Fin b0, ∑ r : Fin bR,
              site σ₀ u₀ b₀ l r * star (site σ₀ u₀' b₀ l' r) := by
            simp_rw [hstep, ← Finset.mul_sum]
      _ = (if uR = uR' then 1 else 0) * (if u₀ = u₀' ∧ l = l' then 1 else 0) := by
            rw [hSite u₀ u₀' l l']
      _ = if BondIdx.cons u₀ uR = BondIdx.cons u₀' uR' ∧ l = l' then 1 else 0 := by
            by_cases h1 : u₀ = u₀' <;> by_cases h2 : uR = uR' <;> by_cases h3 : l = l' <;>
              simp [h1, h2, h3]

/-- Closed row-MPO isometry: for `bL = 1`, contracting an all-up-left-isometric row MPO with its
conjugate over `(σ, b)` yields `δ_{u, u'}`. -/
theorem sum_eval_mul_star {d N : ℕ} {vUp vDown : DimVec N} (row : RowMPO d vUp vDown 1)
    (hIso : row.IsAllUpLeftIsometric) (u u' : BondIdx vUp) :
    ∑ σ : Fin N → Fin d, ∑ b : BondIdx vDown, row.eval σ u b * star (row.eval σ u' b) =
      if u = u' then 1 else 0 := by
  simpa [eval] using row.sum_evalVec_mul_star hIso u u' 0 0

end RowMPO

/-- A 2D PEPS subgrid of `M` rows and `N` columns with open top vertical bonds `vTop` and trivial
(`1`-dimensional) bottom vertical bonds (`eq:peps`, `main.tex`,
lines 332–339). -/
inductive PEPSGrid (d N : ℕ) : ℕ → DimVec N → Type where
  /-- Empty (`0`-row) grid with trivial top bonds `DimVec.ones N`. -/
  | nil : PEPSGrid d N 0 (DimVec.ones N)
  /-- Stack a closed row MPO `row` on top of an `M`-row grid `rest`. -/
  | cons {M : ℕ} {vTop vMid : DimVec N}
      (row : RowMPO d vTop vMid 1)
      (rest : PEPSGrid d N M vMid) : PEPSGrid d N (M + 1) vTop

/-- A closed `M × N` 2D PEPS (`eq:peps`, line 333) with trivial top and bottom boundary bonds. -/
abbrev PEPS (M N d : ℕ) : Type := PEPSGrid d N M (DimVec.ones N)

namespace PEPSGrid

/-- Maximum horizontal or vertical bond dimension in a 2D PEPS grid. -/
def maxBond {d N : ℕ} : ∀ {M : ℕ} {vTop : DimVec N}, PEPSGrid d N M vTop → ℕ
  | _, _, .nil => 1
  | _, _, .cons row rest => max row.maxBond rest.maxBond

/-- `maxBond` of `PEPSGrid.nil`. -/
theorem maxBond_nil {d N : ℕ} : (PEPSGrid.nil : PEPSGrid d N 0 (DimVec.ones N)).maxBond = 1 := by
  rfl

/-- `maxBond` of `PEPSGrid.cons`. -/
theorem maxBond_cons {d N M : ℕ} {vTop vMid : DimVec N}
    (row : RowMPO d vTop vMid 1) (rest : PEPSGrid d N M vMid) :
    (PEPSGrid.cons row rest).maxBond = max row.maxBond rest.maxBond := by rfl

/-- Contract a 2D PEPS subgrid vertically over all internal vertical bonds, returning the amplitude
as a function of the physical lattice configuration `σ : Fin M → Fin N → Fin d` and top vertical
bonds `u : BondIdx vTop`. -/
def evalVec {d N : ℕ} : ∀ {M : ℕ} {vTop : DimVec N},
    PEPSGrid d N M vTop → (Fin M → Fin N → Fin d) → BondIdx vTop → ℂ
  | _, _, .nil, _, _ => 1
  | _, _, .cons (vMid := vMid) row rest, σ, u =>
    ∑ b : BondIdx vMid, row.eval (σ 0) u b * rest.evalVec (σ ∘ Fin.succ) b

/-- `evalVec` on `PEPSGrid.nil`. -/
theorem evalVec_nil {d N : ℕ} (σ : Fin 0 → Fin N → Fin d) (u : BondIdx (DimVec.ones N)) :
    (PEPSGrid.nil : PEPSGrid d N 0 (DimVec.ones N)).evalVec σ u = 1 := by rfl

/-- `evalVec` on `PEPSGrid.cons`. -/
theorem evalVec_cons {d N M : ℕ} {vTop vMid : DimVec N}
    (row : RowMPO d vTop vMid 1) (rest : PEPSGrid d N M vMid)
    (σ : Fin (M + 1) → Fin N → Fin d) (u : BondIdx vTop) :
    (PEPSGrid.cons row rest).evalVec σ u =
      ∑ b : BondIdx vMid, row.eval (σ 0) u b * rest.evalVec (σ ∘ Fin.succ) b := by rfl

/-- Scalar amplitude `T(σ_{11}, …, σ_{MN}) ∈ ℂ` of a closed `M × N` 2D PEPS (`eq:peps`). -/
def eval {M N d : ℕ} (g : PEPS M N d) (σ : Fin M → Fin N → Fin d) : ℂ :=
  g.evalVec σ (DimVec.onesIdx N)

/-- `PEPSGrid.eval` evaluates `evalVec` at the trivial top boundary `DimVec.onesIdx N`. -/
theorem eval_eq {M N d : ℕ} (g : PEPS M N d) (σ : Fin M → Fin N → Fin d) :
    g.eval σ = g.evalVec σ (DimVec.onesIdx N) := by rfl

/-- The quantum state vector `|Ψ⟩ ∈ ℂ^{d^{MN}}` represented by `g : PEPS M N d` (`eq:state_2d`). -/
noncomputable def state {M N d : ℕ} (g : PEPS M N d) :
    EuclideanSpace ℂ (Fin M → Fin N → Fin d) :=
  WithLp.toLp 2 g.eval

/-- Coordinate of `PEPSGrid.state` at configuration `σ`. -/
theorem state_apply {M N d : ℕ} (g : PEPS M N d) (σ : Fin M → Fin N → Fin d) :
    g.state.ofLp σ = g.eval σ := by rfl

/-- The 2D Born probability `|T(σ)|²` (`eq:born_2d`, line 358). -/
noncomputable def bornProb {M N d : ℕ} (g : PEPS M N d) (σ : Fin M → Fin N → Fin d) : ℝ :=
  ‖g.eval σ‖ ^ 2

/-- Formula for `PEPSGrid.bornProb`. -/
theorem bornProb_eq {M N d : ℕ} (g : PEPS M N d) (σ : Fin M → Fin N → Fin d) :
    g.bornProb σ = ‖g.eval σ‖ ^ 2 := by rfl

/-- Every site in every row of the subgrid satisfies the up-left isometry condition. -/
def IsAllUpLeftIsometric {d N : ℕ} : ∀ {M : ℕ} {vTop : DimVec N}, PEPSGrid d N M vTop → Prop
  | _, _, .nil => True
  | _, _, .cons row rest => row.IsAllUpLeftIsometric ∧ rest.IsAllUpLeftIsometric

/-- `PEPSGrid.nil` is all-up-left-isometric. -/
theorem isAllUpLeftIsometric_nil {d N : ℕ} :
    (PEPSGrid.nil : PEPSGrid d N 0 (DimVec.ones N)).IsAllUpLeftIsometric := by trivial

/-- Structural characterization of `PEPSGrid.IsAllUpLeftIsometric` on `cons`. -/
theorem isAllUpLeftIsometric_cons {d N M : ℕ} {vTop vMid : DimVec N}
    (row : RowMPO d vTop vMid 1) (rest : PEPSGrid d N M vMid) :
    (PEPSGrid.cons row rest).IsAllUpLeftIsometric ↔
      row.IsAllUpLeftIsometric ∧ rest.IsAllUpLeftIsometric := by rfl

/-- **Multi-row tail isometry theorem**: if every site of a subgrid `g : PEPSGrid d N M vTop`
satisfies the up-left isometry condition, then contracting `g` with its conjugate over all `M × N`
physical spins yields the identity `δ_{u, u'}` on the top vertical bonds. -/
theorem sum_evalVec_mul_star {d N : ℕ} :
    ∀ {M : ℕ} {vTop : DimVec N} (g : PEPSGrid d N M vTop),
      g.IsAllUpLeftIsometric →
      ∀ u u' : BondIdx vTop,
        ∑ σ : Fin M → Fin N → Fin d, g.evalVec σ u * star (g.evalVec σ u') =
          if u = u' then 1 else 0
  | _, _, .nil, _, u, u' => by
    have hu : u = u' := by rw [DimVec.eq_onesIdx u, DimVec.eq_onesIdx u']
    subst hu
    simp [evalVec]
  | M + 1, _, .cons (vMid := vMid) row rest, hIso, u, u' => by
    have hRow : row.IsAllUpLeftIsometric := hIso.1
    have hRest : rest.IsAllUpLeftIsometric := hIso.2
    have hsplit := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (M + 1) ↦ Fin N → Fin d)).symm
      (fun σ : Fin (M + 1) → Fin N → Fin d ↦
        (PEPSGrid.cons row rest).evalVec σ u * star ((PEPSGrid.cons row rest).evalVec σ u'))
      (fun p : (Fin N → Fin d) × (Fin M → Fin N → Fin d) ↦
        (∑ b : BondIdx vMid, row.eval p.1 u b * rest.evalVec p.2 b) *
          star (∑ b' : BondIdx vMid, row.eval p.1 u' b' * rest.evalVec p.2 b'))
      (fun σ ↦ by
        simp only [Fin.consEquiv_symm_apply, evalVec]
        rfl)
    rw [hsplit, Fintype.sum_prod_type]
    have hstep :
        ∀ σ₀ : Fin N → Fin d,
          ∑ σ' : Fin M → Fin N → Fin d,
              (∑ b : BondIdx vMid, row.eval σ₀ u b * rest.evalVec σ' b) *
                star (∑ b' : BondIdx vMid, row.eval σ₀ u' b' * rest.evalVec σ' b') =
            ∑ b : BondIdx vMid, row.eval σ₀ u b * star (row.eval σ₀ u' b) := by
      intro σ₀
      calc
        ∑ σ' : Fin M → Fin N → Fin d,
            (∑ b : BondIdx vMid, row.eval σ₀ u b * rest.evalVec σ' b) *
              star (∑ b' : BondIdx vMid, row.eval σ₀ u' b' * rest.evalVec σ' b')
            = ∑ σ' : Fin M → Fin N → Fin d, ∑ b : BondIdx vMid, ∑ b' : BondIdx vMid,
                (row.eval σ₀ u b * star (row.eval σ₀ u' b')) *
                  (rest.evalVec σ' b * star (rest.evalVec σ' b')) := by
              refine Finset.sum_congr rfl fun σ' _ ↦ ?_
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b' _ ↦ ?_
              rw [star_mul']
              ring
        _ = ∑ b : BondIdx vMid, ∑ b' : BondIdx vMid,
              (row.eval σ₀ u b * star (row.eval σ₀ u' b')) *
                (∑ σ' : Fin M → Fin N → Fin d,
                  rest.evalVec σ' b * star (rest.evalVec σ' b')) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b' _ ↦ ?_
              rw [Finset.mul_sum]
        _ = ∑ b : BondIdx vMid, row.eval σ₀ u b * star (row.eval σ₀ u' b) := by
              simp_rw [sum_evalVec_mul_star rest hRest]
              simp
    simp_rw [hstep]
    exact row.sum_eval_mul_star hRow u u'

/-- A closed `(M + 1) × (N + 1)` PEPS is a **2D isometric tensor network state (isoTNS)** with
orthogonality center at the top-left site `(0, 0)` (`eq:2d_iso_tns`, lines 342–351) if every site
in row `0` strictly to the right of `(0, 0)` and every site in rows `1, …, M` is an up-left
isometry. -/
def IsIsoTNS {M N d : ℕ} : PEPS (M + 1) (N + 1) d → Prop
  | .cons (.cons _ tail0) rest => tail0.IsAllUpLeftIsometric ∧ rest.IsAllUpLeftIsometric

/-- Structural characterization of `PEPSGrid.IsIsoTNS`. -/
theorem isIsoTNS_cons {M N d b0 bR : ℕ} {bRest : DimVec N}
    (head : Fin d → Fin 1 → Fin b0 → Matrix (Fin 1) (Fin bR) ℂ)
    (tail0 : RowMPO d (DimVec.ones N) bRest bR)
    (rest : PEPSGrid d (N + 1) M (.cons b0 bRest)) :
    (PEPSGrid.cons (.cons head tail0) rest).IsIsoTNS ↔
      tail0.IsAllUpLeftIsometric ∧ rest.IsAllUpLeftIsometric := by rfl

end PEPSGrid

/-! ### Row Tensor Networks (`RowMPS`, `DownMPS`) and Exact MPO-MPS Contraction -/

/-- A row-site tensor `Q : Fin d → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ` is **right-down isometric**
if contracting over `(σ, b, r)` yields the identity on the left horizontal leg `l`. -/
def IsRightDownIsometry {d b0 bL bR : ℕ}
    (Q : Fin d → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ) : Prop :=
  ∑ σ : Fin d, ∑ b : Fin b0, Q σ b * (Q σ b)ᴴ = 1

/-- Characterization of `IsRightDownIsometry`. -/
theorem isRightDownIsometry_iff {d b0 bL bR : ℕ}
    (Q : Fin d → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ) :
    IsRightDownIsometry Q ↔ ∑ σ : Fin d, ∑ b : Fin b0, Q σ b * (Q σ b)ᴴ = 1 := by rfl

/-- A sampled row-site tensor `U : Fin b0 → Matrix (Fin bL) (Fin bR) ℂ` (with no physical leg) is
**left-down isometric** if `∑ b, (U b)ᴴ * U b = 1` (`eq:A11_qr`, lines 403–415). -/
def IsLeftDownIsometry {b0 bL bR : ℕ} (U : Fin b0 → Matrix (Fin bL) (Fin bR) ℂ) : Prop :=
  ∑ b : Fin b0, (U b)ᴴ * U b = 1

/-- Characterization of `IsLeftDownIsometry`. -/
theorem isLeftDownIsometry_iff {b0 bL bR : ℕ} (U : Fin b0 → Matrix (Fin bL) (Fin bR) ℂ) :
    IsLeftDownIsometry U ↔ ∑ b : Fin b0, (U b)ᴴ * U b = 1 := by rfl

/-- An isoTNS row with physical legs `Fin d`, downward vertical bonds `vDown`, and left open
horizontal bond `bL` (`eq:R1`, `alg:iso_row_sample`). -/
inductive RowMPS (d : ℕ) : ∀ {N : ℕ}, DimVec N → ℕ → Type where
  /-- Empty row with right horizontal boundary `1`. -/
  | nil : RowMPS d .nil 1
  /-- Prepend a 4-leg row site tensor `(σ, b, l, r)` to a row of width `N`. -/
  | cons {N b0 bL bR : ℕ} {bRest : DimVec N}
      (site : Fin d → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ)
      (tail : RowMPS d bRest bR) :
      RowMPS d (.cons b0 bRest) bL

/-- A sampled isoTNS row with no remaining physical legs, carrying only downward vertical bonds
`vDown` and left open horizontal bond `bL` (`eq:2d_tns_Lsample`, line 440). -/
inductive DownMPS : ∀ {N : ℕ}, DimVec N → ℕ → Type where
  /-- Empty sampled row with right horizontal boundary `1`. -/
  | nil : DownMPS .nil 1
  /-- Prepend a 3-leg sampled site tensor `(b, l, r)` to a sampled row of width `N`. -/
  | cons {N b0 bL bR : ℕ} {bRest : DimVec N}
      (site : Fin b0 → Matrix (Fin bL) (Fin bR) ℂ)
      (tail : DownMPS bRest bR) :
      DownMPS (.cons b0 bRest) bL

namespace DownMPS

/-- Contract a sampled row MPS horizontally at down-bond assignment `b : BondIdx vDown`. -/
def evalVec : ∀ {N : ℕ} {vDown : DimVec N} {bL : ℕ},
    DownMPS vDown bL → BondIdx vDown → Fin bL → ℂ
  | _, _, _, .nil, .nil, _ => 1
  | _, _, _, .cons site tail, .cons b0 bRest, l => (site b0 *ᵥ tail.evalVec bRest) l

/-- `DownMPS.evalVec` on `nil`. -/
theorem evalVec_nil (l : Fin 1) : (DownMPS.nil).evalVec .nil l = 1 := by rfl

/-- `DownMPS.evalVec` on `cons`. -/
theorem evalVec_cons {N b0 bL bR : ℕ} {bRest : DimVec N}
    (site : Fin b0 → Matrix (Fin bL) (Fin bR) ℂ) (tail : DownMPS bRest bR)
    (b₀ : Fin b0) (bR' : BondIdx bRest) (l : Fin bL) :
    (DownMPS.cons site tail).evalVec (.cons b₀ bR') l = (site b₀ *ᵥ tail.evalVec bR') l := by rfl

/-- Scalar contraction of a closed sampled row MPS (`bL = 1`). -/
def eval {N : ℕ} {vDown : DimVec N} (r : DownMPS vDown 1) (b : BondIdx vDown) : ℂ :=
  r.evalVec b 0

/-- `DownMPS.eval` evaluates `DownMPS.evalVec` at left bond `0`. -/
theorem eval_eq {N : ℕ} {vDown : DimVec N} (r : DownMPS vDown 1) (b : BondIdx vDown) :
    r.eval b = r.evalVec b 0 := by rfl

/-- Construct a zero closed `DownMPS` matching a dimension vector `v`. -/
def zeroOf : ∀ {N : ℕ} (v : DimVec N), DownMPS v 1
  | 0, .nil => .nil
  | _ + 1, .cons _ t => .cons (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℂ)) (zeroOf t)

end DownMPS

namespace RowMPS

/-- Convert a top-boundary row MPO (`vUp = DimVec.ones N`) to a `RowMPS`. -/
def ofTopRowMPO {d : ℕ} : ∀ {N : ℕ} {vDown : DimVec N} {bL : ℕ},
    RowMPO d (DimVec.ones N) vDown bL → RowMPS d vDown bL
  | 0, .nil, _, .nil => .nil
  | _ + 1, .cons _ _, _, .cons site tail =>
    .cons (fun σ b ↦ site σ 0 b) (ofTopRowMPO tail)

/-- `ofTopRowMPO` on `RowMPO.cons`. -/
theorem ofTopRowMPO_cons {d N b0 bL bR : ℕ} {bRest : DimVec N}
    (site : Fin d → Fin 1 → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ)
    (tail : RowMPO d (DimVec.ones N) bRest bR) :
    ofTopRowMPO (RowMPO.cons site tail) =
      RowMPS.cons (fun σ b ↦ site σ 0 b) (ofTopRowMPO tail) := by rfl

/-- Contract a `RowMPS` horizontally at physical row `σ : Fin N → Fin d` and down-bonds `b`. -/
def evalVec {d : ℕ} : ∀ {N : ℕ} {vDown : DimVec N} {bL : ℕ},
    RowMPS d vDown bL → (Fin N → Fin d) → BondIdx vDown → Fin bL → ℂ
  | _, _, _, .nil, _, .nil, _ => 1
  | _, _, _, .cons site tail, σ, .cons b0 bRest, l =>
    (site (σ 0) b0 *ᵥ tail.evalVec (σ ∘ Fin.succ) bRest) l

/-- `RowMPS.evalVec` on `nil`. -/
theorem evalVec_nil {d : ℕ} (σ : Fin 0 → Fin d) (l : Fin 1) :
    (RowMPS.nil : RowMPS d .nil 1).evalVec σ .nil l = 1 := by rfl

/-- `RowMPS.evalVec` on `cons`. -/
theorem evalVec_cons {d N b0 bL bR : ℕ} {bRest : DimVec N}
    (site : Fin d → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ) (tail : RowMPS d bRest bR)
    (σ : Fin (N + 1) → Fin d) (b₀ : Fin b0) (bR' : BondIdx bRest) (l : Fin bL) :
    (RowMPS.cons site tail).evalVec σ (.cons b₀ bR') l =
      (site (σ 0) b₀ *ᵥ tail.evalVec (σ ∘ Fin.succ) bR') l := by rfl

/-- Scalar contraction of a closed `RowMPS` (`bL = 1`). -/
def eval {d N : ℕ} {vDown : DimVec N} (r : RowMPS d vDown 1)
    (σ : Fin N → Fin d) (b : BondIdx vDown) : ℂ :=
  r.evalVec σ b 0

/-- `RowMPS.eval` evaluates `RowMPS.evalVec` at left bond `0`. -/
theorem eval_eq {d N : ℕ} {vDown : DimVec N} (r : RowMPS d vDown 1)
    (σ : Fin N → Fin d) (b : BondIdx vDown) :
    r.eval σ b = r.evalVec σ b 0 := by rfl

/-- `ofTopRowMPO` preserves evaluation exactly. -/
theorem ofTopRowMPO_evalVec {d : ℕ} :
    ∀ {N : ℕ} {vDown : DimVec N} {bL : ℕ} (row : RowMPO d (DimVec.ones N) vDown bL)
      (σ : Fin N → Fin d) (b : BondIdx vDown) (l : Fin bL),
      (ofTopRowMPO row).evalVec σ b l = row.evalVec σ (DimVec.onesIdx N) b l
  | 0, .nil, _, .nil, _, .nil, _ => rfl
  | _ + 1, .cons _ _, _, .cons site tail, σ, .cons b0 bRest, l => by
    simp only [ofTopRowMPO, evalVec, DimVec.onesIdx]
    congr 1
    funext k
    exact ofTopRowMPO_evalVec tail (σ ∘ Fin.succ) bRest k

/-- Every site of `r : RowMPS d vDown bL` is right-down isometric. -/
def IsAllRightDownIsometric {d : ℕ} : ∀ {N : ℕ} {vDown : DimVec N} {bL : ℕ},
    RowMPS d vDown bL → Prop
  | _, _, _, .nil => True
  | _, _, _, .cons site tail => IsRightDownIsometry site ∧ tail.IsAllRightDownIsometric

/-- `RowMPS.nil` is all-right-down-isometric. -/
theorem isAllRightDownIsometric_nil {d : ℕ} :
    (RowMPS.nil : RowMPS d .nil 1).IsAllRightDownIsometric := by trivial

/-- Structural characterization of `RowMPS.IsAllRightDownIsometric` on `cons`. -/
theorem isAllRightDownIsometric_cons {d N b0 bL bR : ℕ} {bRest : DimVec N}
    (site : Fin d → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ) (tail : RowMPS d bRest bR) :
    (RowMPS.cons site tail).IsAllRightDownIsometric ↔
      IsRightDownIsometry site ∧ tail.IsAllRightDownIsometric := by rfl

/-- `ofTopRowMPO` turns an all-up-left-isometric top-boundary `RowMPO` into an
all-right-down-isometric `RowMPS`. -/
theorem ofTopRowMPO_isAllRightDownIsometric {d : ℕ} :
    ∀ {N : ℕ} {vDown : DimVec N} {bL : ℕ} (row : RowMPO d (DimVec.ones N) vDown bL),
      row.IsAllUpLeftIsometric → (ofTopRowMPO row).IsAllRightDownIsometric
  | 0, .nil, _, .nil, _ => trivial
  | _ + 1, .cons _ _, _, .cons site tail, hIso => by
    refine ⟨?_, ofTopRowMPO_isAllRightDownIsometric tail hIso.2⟩
    ext l l'
    have h := hIso.1 0 0 l l'
    simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      true_and] using h

/-- A nonempty `RowMPS` is **right-canonical** (orthogonality center at the leftmost site) if its
tail is all-right-down-isometric. -/
def IsRightCanonical {d N b0 bL : ℕ} {bRest : DimVec N} :
    RowMPS d (.cons b0 bRest) bL → Prop
  | .cons _ tail => tail.IsAllRightDownIsometric

/-- Structural characterization of `RowMPS.IsRightCanonical` on `cons`. -/
theorem isRightCanonical_cons {d N b0 bL bR : ℕ} {bRest : DimVec N}
    (head : Fin d → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ) (tail : RowMPS d bRest bR) :
    (RowMPS.cons head tail).IsRightCanonical ↔ tail.IsAllRightDownIsometric := by rfl

/-- `ofTopRowMPO` preserves right-canonical form when the tail of the top row is
all-up-left-isometric. -/
theorem ofTopRowMPO_isRightCanonical {d N b0 bL bR : ℕ} {bRest : DimVec N}
    (site : Fin d → Fin 1 → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ)
    (tail : RowMPO d (DimVec.ones N) bRest bR) (hIso : tail.IsAllUpLeftIsometric) :
    (ofTopRowMPO (RowMPO.cons site tail)).IsRightCanonical :=
  ofTopRowMPO_isAllRightDownIsometric tail hIso

/-- **Right-down isometry contraction lemma**: if every site of `r : RowMPS d vDown bL` is
right-down isometric, then contracting `r` with its conjugate over `(σ, b)` yields `δ_{l, l'}`. -/
theorem sum_evalVec_mul_star {d : ℕ} :
    ∀ {N : ℕ} {vDown : DimVec N} {bL : ℕ} (r : RowMPS d vDown bL),
      r.IsAllRightDownIsometric →
      ∀ l l' : Fin bL,
        ∑ σ : Fin N → Fin d, ∑ b : BondIdx vDown, r.evalVec σ b l * star (r.evalVec σ b l') =
          if l = l' then 1 else 0
  | _, _, _, .nil, _, l, l' => by
    have hll : l = l' := Subsingleton.elim l l'
    subst hll
    simp [sum_bondIdx_nil, evalVec]
  | N + 1, _, bL, .cons (b0 := b0) (bR := bR) (bRest := bRest) site tail, hIso, l, l' => by
    have hSite : IsRightDownIsometry site := hIso.1
    have hTail : tail.IsAllRightDownIsometric := hIso.2
    have hsplit := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (N + 1) ↦ Fin d)).symm
      (fun σ : Fin (N + 1) → Fin d ↦
        ∑ b : BondIdx (.cons b0 bRest),
          (RowMPS.cons site tail).evalVec σ b l * star ((RowMPS.cons site tail).evalVec σ b l'))
      (fun p : Fin d × (Fin N → Fin d) ↦
        ∑ b₀ : Fin b0, ∑ bR' : BondIdx bRest,
          (site p.1 b₀ *ᵥ tail.evalVec p.2 bR') l *
            star ((site p.1 b₀ *ᵥ tail.evalVec p.2 bR') l'))
      (fun σ ↦ by
        rw [sum_bondIdx_cons]
        rfl)
    rw [hsplit, Fintype.sum_prod_type]
    have hstep :
        ∀ (σ₀ : Fin d) (b₀ : Fin b0),
          ∑ σ' : Fin N → Fin d, ∑ bR' : BondIdx bRest,
              (site σ₀ b₀ *ᵥ tail.evalVec σ' bR') l *
                star ((site σ₀ b₀ *ᵥ tail.evalVec σ' bR') l') =
            (site σ₀ b₀ * (site σ₀ b₀)ᴴ) l l' := by
      intro σ₀ b₀
      calc
        ∑ σ' : Fin N → Fin d, ∑ bR' : BondIdx bRest,
            (site σ₀ b₀ *ᵥ tail.evalVec σ' bR') l *
              star ((site σ₀ b₀ *ᵥ tail.evalVec σ' bR') l')
            = ∑ σ' : Fin N → Fin d, ∑ bR' : BondIdx bRest, ∑ r : Fin bR, ∑ r' : Fin bR,
                (site σ₀ b₀ l r * star (site σ₀ b₀ l' r')) *
                  (tail.evalVec σ' bR' r * star (tail.evalVec σ' bR' r')) := by
              refine Finset.sum_congr rfl fun σ' _ ↦ Finset.sum_congr rfl fun bR' _ ↦ ?_
              simp only [Matrix.mulVec, dotProduct, star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r' _ ↦ ?_
              rw [star_mul']
              ring
        _ = ∑ r : Fin bR, ∑ r' : Fin bR,
              (site σ₀ b₀ l r * star (site σ₀ b₀ l' r')) *
                (∑ σ' : Fin N → Fin d, ∑ bR' : BondIdx bRest,
                  tail.evalVec σ' bR' r * star (tail.evalVec σ' bR' r')) :=
              sum_mul_factor_4 (fun r r' ↦ site σ₀ b₀ l r * star (site σ₀ b₀ l' r'))
                (fun σ' bR' r r' ↦ tail.evalVec σ' bR' r * star (tail.evalVec σ' bR' r'))
        _ = (site σ₀ b₀ * (site σ₀ b₀)ᴴ) l l' := by
              simp_rw [sum_evalVec_mul_star tail hTail]
              simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    calc
      ∑ σ₀ : Fin d, ∑ σ' : Fin N → Fin d, ∑ b₀ : Fin b0, ∑ bR' : BondIdx bRest,
          (site σ₀ b₀ *ᵥ tail.evalVec σ' bR') l *
            star ((site σ₀ b₀ *ᵥ tail.evalVec σ' bR') l')
          = ∑ σ₀ : Fin d, ∑ b₀ : Fin b0, ∑ σ' : Fin N → Fin d, ∑ bR' : BondIdx bRest,
              (site σ₀ b₀ *ᵥ tail.evalVec σ' bR') l *
                star ((site σ₀ b₀ *ᵥ tail.evalVec σ' bR') l') := by
            refine Finset.sum_congr rfl fun σ₀ _ ↦ ?_
            exact Finset.sum_comm
      _ = ∑ σ₀ : Fin d, ∑ b₀ : Fin b0, (site σ₀ b₀ * (site σ₀ b₀)ᴴ) l l' := by
            simp_rw [hstep]
      _ = if l = l' then 1 else 0 := by
            have h := congr_fun (congr_fun hSite l) l'
            simpa only [Matrix.sum_apply, Matrix.one_apply] using h

/-- Total squared Frobenius norm of `r : RowMPS d vDown bL` over all `(σ, b, l)`. -/
noncomputable def normSq {d N bL : ℕ} {vDown : DimVec N} (r : RowMPS d vDown bL) : ℝ :=
  ∑ σ : Fin N → Fin d, ∑ b : BondIdx vDown, ∑ l : Fin bL, ‖r.evalVec σ b l‖ ^ 2

/-- Marginal weight of a row configuration `σ` traced over down-bonds `b` and left bond `l`. -/
noncomputable def rowProb {d N bL : ℕ} {vDown : DimVec N} (r : RowMPS d vDown bL)
    (σ : Fin N → Fin d) : ℝ :=
  ∑ b : BondIdx vDown, ∑ l : Fin bL, ‖r.evalVec σ b l‖ ^ 2

/-- Formula for `RowMPS.rowProb`. -/
theorem rowProb_eq {d N bL : ℕ} {vDown : DimVec N} (r : RowMPS d vDown bL)
    (σ : Fin N → Fin d) :
    r.rowProb σ = ∑ b : BondIdx vDown, ∑ l : Fin bL, ‖r.evalVec σ b l‖ ^ 2 := by rfl

/-- `RowMPS.rowProb` is nonnegative. -/
theorem rowProb_nonneg {d N bL : ℕ} {vDown : DimVec N} (r : RowMPS d vDown bL)
    (σ : Fin N → Fin d) : 0 ≤ r.rowProb σ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `RowMPS.normSq` equals the sum of `r.rowProb σ` over all row configurations `σ`. -/
theorem normSq_eq_sum_rowProb {d N bL : ℕ} {vDown : DimVec N} (r : RowMPS d vDown bL) :
    r.normSq = ∑ σ : Fin N → Fin d, r.rowProb σ := by rfl

/-- Local marginal formula at the orthogonality center `B` of a `RowMPS`:
`p(σ₀) = ∑ b₀, Re Tr(B^{σ₀}_{b₀} (B^{σ₀}_{b₀})ᴴ)` (`eq:p11`, `eq:p21`, `alg:iso_row_sample`). -/
noncomputable def centerMarginal {d N b0 bL : ℕ} {bRest : DimVec N} :
    RowMPS d (.cons b0 bRest) bL → Fin d → ℝ
  | .cons head _, σ₀ => ∑ b₀ : Fin b0, (Matrix.trace (head σ₀ b₀ * (head σ₀ b₀)ᴴ)).re

/-- `centerMarginal` equals the sum of squared moduli of the center tensor entries. -/
theorem centerMarginal_eq_sum_sq {d N b0 bL bR : ℕ} {bRest : DimVec N}
    (head : Fin d → Fin b0 → Matrix (Fin bL) (Fin bR) ℂ) (tail : RowMPS d bRest bR) (σ₀ : Fin d) :
    (RowMPS.cons head tail).centerMarginal σ₀ =
      ∑ b₀ : Fin b0, ∑ l : Fin bL, ∑ r : Fin bR, ‖head σ₀ b₀ l r‖ ^ 2 := by
  change ∑ b₀ : Fin b0, (Matrix.trace (head σ₀ b₀ * (head σ₀ b₀)ᴴ)).re = _
  refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
  rw [show (Matrix.trace (head σ₀ b₀ * (head σ₀ b₀)ᴴ)).re =
      RCLike.re (Matrix.trace (head σ₀ b₀ * (head σ₀ b₀)ᴴ)) from rfl,
    Matrix.re_trace_mul_conjTranspose_self]

/-- `centerMarginal` is nonnegative. -/
theorem centerMarginal_nonneg {d N b0 bL : ℕ} {bRest : DimVec N} :
    ∀ (r : RowMPS d (.cons b0 bRest) bL) (σ₀ : Fin d), 0 ≤ r.centerMarginal σ₀
  | .cons head tail, σ₀ => by
    rw [centerMarginal_eq_sum_sq]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Row first-site marginal identity (`eq:p11`, `eq:p21`, lines 382–388, 419–426)**:
for a right-canonical `RowMPS`, summing `rowProb (Fin.cons σ₀ σ')` over the remaining columns `σ'`
equals `centerMarginal σ₀`. -/
theorem firstMarginal_eq {d N b0 bL : ℕ} {bRest : DimVec N} :
    ∀ (r : RowMPS d (.cons b0 bRest) bL), r.IsRightCanonical → ∀ σ₀ : Fin d,
      ∑ σ' : Fin N → Fin d, r.rowProb (Fin.cons σ₀ σ') = r.centerMarginal σ₀
  | .cons (bR := bR) head tail, hCanon, σ₀ => by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    have hre : ∀ (z : ℂ), ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hsum :
        ∑ σ' : Fin N → Fin d,
            (((RowMPS.cons head tail).rowProb (Fin.cons σ₀ σ') : ℝ) : ℂ) =
          ∑ b₀ : Fin b0, ∑ l : Fin bL, ∑ k : Fin bR,
            head σ₀ b₀ l k * star (head σ₀ b₀ l k) := by
      calc
        ∑ σ' : Fin N → Fin d,
            (((RowMPS.cons head tail).rowProb (Fin.cons σ₀ σ') : ℝ) : ℂ)
            = ∑ σ' : Fin N → Fin d, ∑ b₀ : Fin b0, ∑ bR' : BondIdx bRest, ∑ l : Fin bL,
                (head σ₀ b₀ *ᵥ tail.evalVec σ' bR') l *
                  star ((head σ₀ b₀ *ᵥ tail.evalVec σ' bR') l) := by
              refine Finset.sum_congr rfl fun σ' _ ↦ ?_
              simp only [rowProb, Complex.ofReal_sum]
              rw [sum_bondIdx_cons]
              refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun bR' _ ↦
                Finset.sum_congr rfl fun l _ ↦ ?_
              rw [hre]
              have h0 : (Fin.cons σ₀ σ' : Fin (N + 1) → Fin d) 0 = σ₀ := rfl
              have hcomp : ((Fin.cons σ₀ σ' : Fin (N + 1) → Fin d) ∘ Fin.succ) = σ' := by
                funext i; simp
              simp only [evalVec, h0, hcomp]
        _ = ∑ b₀ : Fin b0, ∑ l : Fin bL, ∑ σ' : Fin N → Fin d, ∑ bR' : BondIdx bRest,
              (head σ₀ b₀ *ᵥ tail.evalVec σ' bR') l *
                star ((head σ₀ b₀ *ᵥ tail.evalVec σ' bR') l) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
              exact sum_swap_3 fun σ' bR' l ↦
                (head σ₀ b₀ *ᵥ tail.evalVec σ' bR') l *
                  star ((head σ₀ b₀ *ᵥ tail.evalVec σ' bR') l)
        _ = ∑ b₀ : Fin b0, ∑ l : Fin bL, ∑ k : Fin bR, ∑ k' : Fin bR,
              (head σ₀ b₀ l k * star (head σ₀ b₀ l k')) *
                (∑ σ' : Fin N → Fin d, ∑ bR' : BondIdx bRest,
                  tail.evalVec σ' bR' k * star (tail.evalVec σ' bR' k')) := by
              refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
              calc
                ∑ σ' : Fin N → Fin d, ∑ bR' : BondIdx bRest,
                    (head σ₀ b₀ *ᵥ tail.evalVec σ' bR') l *
                      star ((head σ₀ b₀ *ᵥ tail.evalVec σ' bR') l)
                    = ∑ σ' : Fin N → Fin d, ∑ bR' : BondIdx bRest, ∑ k : Fin bR, ∑ k' : Fin bR,
                        (head σ₀ b₀ l k * star (head σ₀ b₀ l k')) *
                          (tail.evalVec σ' bR' k * star (tail.evalVec σ' bR' k')) := by
                      refine Finset.sum_congr rfl fun σ' _ ↦ Finset.sum_congr rfl fun bR' _ ↦ ?_
                      simp only [Matrix.mulVec, dotProduct, star_sum, Finset.sum_mul]
                      refine Finset.sum_congr rfl fun k _ ↦ ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun k' _ ↦ ?_
                      rw [star_mul']
                      ring
                _ = ∑ k : Fin bR, ∑ k' : Fin bR,
                      (head σ₀ b₀ l k * star (head σ₀ b₀ l k')) *
                        (∑ σ' : Fin N → Fin d, ∑ bR' : BondIdx bRest,
                          tail.evalVec σ' bR' k * star (tail.evalVec σ' bR' k')) :=
                      sum_mul_factor_4 (fun k k' ↦ head σ₀ b₀ l k * star (head σ₀ b₀ l k'))
                        (fun σ' bR' k k' ↦ tail.evalVec σ' bR' k * star (tail.evalVec σ' bR' k'))
        _ = ∑ b₀ : Fin b0, ∑ l : Fin bL, ∑ k : Fin bR,
              head σ₀ b₀ l k * star (head σ₀ b₀ l k) := by
              simp_rw [tail.sum_evalVec_mul_star hCanon]
              simp
    rw [hsum, centerMarginal_eq_sum_sq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ (hre _).symm

/-- Total squared norm of a right-canonical `RowMPS` equals `∑ σ₀, centerMarginal σ₀`. -/
theorem normSq_eq_sum_centerMarginal {d N b0 bL : ℕ} {bRest : DimVec N}
    (r : RowMPS d (.cons b0 bRest) bL) (hCanon : r.IsRightCanonical) :
    r.normSq = ∑ σ₀ : Fin d, r.centerMarginal σ₀ := by
  have hsplit := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (N + 1) ↦ Fin d)).symm
    (fun σ : Fin (N + 1) → Fin d ↦ r.rowProb σ)
    (fun p : Fin d × (Fin N → Fin d) ↦ r.rowProb (Fin.cons p.1 p.2))
    (fun σ ↦ by
      simp only [Fin.consEquiv_symm_apply]
      congr 1
      funext i
      refine Fin.cases rfl (fun _ ↦ rfl) i)
  change ∑ σ : Fin (N + 1) → Fin d, r.rowProb σ = _
  rw [hsplit, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ₀ _ ↦ r.firstMarginal_eq hCanon σ₀

/-- Exact MPO-MPS contraction of a sampled row `DownMPS vMid bL1` with the next row MPO
`RowMPO d vMid vDown bL2`, yielding a `RowMPS d vDown (bL1 * bL2)` (`eq:R2`, lines 445–451). -/
def contractDownMPO {d : ℕ} :
    ∀ {N bL1 bL2 : ℕ} {vMid vDown : DimVec N},
      DownMPS vMid bL1 → RowMPO d vMid vDown bL2 → RowMPS d vDown (bL1 * bL2)
  | _, _, _, .nil, .nil, .nil, .nil => .nil
  | _, bL1, bL2, .cons m0 _, .cons b0 _,
      .cons (bR := bR1) S tailS, .cons (bR := bR2) W tailW =>
    let site : Fin d → Fin b0 → Matrix (Fin (bL1 * bL2)) (Fin (bR1 * bR2)) ℂ :=
      fun σ b ↦ Matrix.of fun l r ↦
        let lp := finProdFinEquiv.symm l
        let rp := finProdFinEquiv.symm r
        ∑ m : Fin m0, S m lp.1 rp.1 * W σ m b lp.2 rp.2
    .cons site (contractDownMPO tailS tailW)

/-- Exactness of `contractDownMPO`: contracting horizontally produces the exact vertical
contraction over `m : BondIdx vMid`. -/
theorem contractDownMPO_evalVec {d : ℕ} :
    ∀ {N bL1 bL2 : ℕ} {vMid vDown : DimVec N}
      (dm : DownMPS vMid bL1) (w : RowMPO d vMid vDown bL2)
      (σ : Fin N → Fin d) (b : BondIdx vDown) (l1 : Fin bL1) (l2 : Fin bL2),
      (contractDownMPO dm w).evalVec σ b (finProdFinEquiv (l1, l2)) =
        ∑ m : BondIdx vMid, dm.evalVec m l1 * w.evalVec σ m b l2
  | _, _, _, .nil, .nil, .nil, .nil, _, .nil, l1, l2 => by
    simp [contractDownMPO, evalVec, DownMPS.evalVec, RowMPO.evalVec, sum_bondIdx_nil]
  | _, bL1, bL2, .cons m0 mRest, .cons b0 bRest,
      .cons (bR := bR1) S tailS, .cons (bR := bR2) W tailW, σ, .cons b₀ bR', l1, l2 => by
    change ∑ r : Fin (bR1 * bR2),
        (∑ m₀ : Fin m0,
          S m₀ (finProdFinEquiv.symm (finProdFinEquiv (l1, l2))).1 (finProdFinEquiv.symm r).1 *
          W (σ 0) m₀ b₀ (finProdFinEquiv.symm (finProdFinEquiv (l1, l2))).2
            (finProdFinEquiv.symm r).2) *
          (contractDownMPO tailS tailW).evalVec (σ ∘ Fin.succ) bR' r = _
    have hsplit := Fintype.sum_equiv finProdFinEquiv.symm
      (fun r : Fin (bR1 * bR2) ↦
        (∑ m₀ : Fin m0,
          S m₀ (finProdFinEquiv.symm (finProdFinEquiv (l1, l2))).1 (finProdFinEquiv.symm r).1 *
          W (σ 0) m₀ b₀ (finProdFinEquiv.symm (finProdFinEquiv (l1, l2))).2
            (finProdFinEquiv.symm r).2) *
          (contractDownMPO tailS tailW).evalVec (σ ∘ Fin.succ) bR' r)
      (fun p : Fin bR1 × Fin bR2 ↦
        (∑ m₀ : Fin m0, S m₀ l1 p.1 * W (σ 0) m₀ b₀ l2 p.2) *
          (contractDownMPO tailS tailW).evalVec (σ ∘ Fin.succ) bR' (finProdFinEquiv p))
      (fun r ↦ by simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply])
    rw [hsplit, Fintype.sum_prod_type]
    simp_rw [contractDownMPO_evalVec tailS tailW (σ ∘ Fin.succ) bR']
    rw [sum_bondIdx_cons]
    simp only [DownMPS.evalVec, RowMPO.evalVec, Matrix.mulVec, dotProduct]
    calc
      ∑ r1 : Fin bR1, ∑ r2 : Fin bR2,
          (∑ m₀ : Fin m0, S m₀ l1 r1 * W (σ 0) m₀ b₀ l2 r2) *
            ∑ mR : BondIdx mRest, tailS.evalVec mR r1 * tailW.evalVec (σ ∘ Fin.succ) mR bR' r2
          = ∑ r1 : Fin bR1, ∑ r2 : Fin bR2, ∑ m₀ : Fin m0, ∑ mR : BondIdx mRest,
              (S m₀ l1 r1 * tailS.evalVec mR r1) *
                (W (σ 0) m₀ b₀ l2 r2 * tailW.evalVec (σ ∘ Fin.succ) mR bR' r2) := by
            refine Finset.sum_congr rfl fun r1 _ ↦ Finset.sum_congr rfl fun r2 _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m₀ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun mR _ ↦ by ring
      _ = ∑ m₀ : Fin m0, ∑ mR : BondIdx mRest,
            (∑ r1 : Fin bR1, S m₀ l1 r1 * tailS.evalVec mR r1) *
              (∑ r2 : Fin bR2, W (σ 0) m₀ b₀ l2 r2 * tailW.evalVec (σ ∘ Fin.succ) mR bR' r2) := by
            rw [sum_swap_3 fun r1 r2 m₀ ↦ ∑ mR : BondIdx mRest,
              (S m₀ l1 r1 * tailS.evalVec mR r1) *
                (W (σ 0) m₀ b₀ l2 r2 * tailW.evalVec (σ ∘ Fin.succ) mR bR' r2)]
            refine Finset.sum_congr rfl fun m₀ _ ↦ ?_
            rw [sum_swap_3 fun r1 r2 mR ↦
              (S m₀ l1 r1 * tailS.evalVec mR r1) *
                (W (σ 0) m₀ b₀ l2 r2 * tailW.evalVec (σ ∘ Fin.succ) mR bR' r2)]
            refine Finset.sum_congr rfl fun mR _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r1 _ ↦ ?_
            rw [Finset.mul_sum]

/-- Result of right-to-left thin-LQ canonicalization of a `RowMPS d vDown bL`. -/
structure RowCanonicalFactor {d N bL : ℕ} {vDown : DimVec N} (r : RowMPS d vDown bL) where
  /-- Resulting left horizontal bond dimension. -/
  rank : ℕ
  /-- The resulting all-right-down-isometric `RowMPS`. -/
  row : RowMPS d vDown rank
  /-- The absorbed left matrix factor. -/
  Lmat : Matrix (Fin bL) (Fin rank) ℂ
  /-- Every site of `row` is right-down isometric. -/
  isRightIso : row.IsAllRightDownIsometric
  /-- Exact preservation of evaluation. -/
  eval_eq : ∀ (σ : Fin N → Fin d) (b : BondIdx vDown), Lmat *ᵥ row.evalVec σ b = r.evalVec σ b

/-- Right-to-left thin-LQ canonicalization of a `RowMPS d vDown bL` (`eq:R2`). -/
noncomputable def canonicalizeChain {d : ℕ} :
    ∀ {N bL : ℕ} {vDown : DimVec N} (r : RowMPS d vDown bL), RowCanonicalFactor r
  | _, _, _, .nil =>
    { rank := 1
      row := .nil
      Lmat := 1
      isRightIso := trivial
      eval_eq := fun _ _ ↦ Matrix.one_mulVec _ }
  | _, bL, _, .cons (b0 := b0) head tail =>
    let fac := canonicalizeChain tail
    let A0 : Fin d → Fin b0 → Matrix (Fin bL) (Fin fac.rank) ℂ :=
      fun σ b ↦ head σ b * fac.Lmat
    let M : Matrix (Fin bL) ((Fin d × Fin b0) × Fin fac.rank) ℂ :=
      Matrix.of fun l p ↦ A0 p.1.1 p.1.2 l p.2
    let lq := thinLQ M
    let Q0 : Fin d → Fin b0 → Matrix (Fin lq.rank) (Fin fac.rank) ℂ :=
      fun σ b ↦ Matrix.of fun i j ↦ lq.Q i ((σ, b), j)
    { rank := lq.rank
      row := .cons Q0 fac.row
      Lmat := lq.L
      isRightIso := by
        refine ⟨?_, fac.isRightIso⟩
        ext a c
        have h := congr_fun (congr_fun lq.isometry a) c
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] at h
        simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Q0,
          Matrix.of_apply] using h
      eval_eq := fun σ b ↦ by
        match b with
        | .cons b₀ bR' =>
          funext l
          have hmul : lq.L * Q0 (σ 0) b₀ = A0 (σ 0) b₀ := by
            ext i j
            have h := congr_fun (congr_fun lq.eq_mul i) ((σ 0, b₀), j)
            simpa only [Matrix.mul_apply, Q0, M, Matrix.of_apply] using h
          calc
            (lq.L *ᵥ (RowMPS.cons Q0 fac.row).evalVec σ (.cons b₀ bR')) l
                = ((lq.L * Q0 (σ 0) b₀) *ᵥ fac.row.evalVec (σ ∘ Fin.succ) bR') l := by
                  change (lq.L *ᵥ (Q0 (σ 0) b₀ *ᵥ fac.row.evalVec (σ ∘ Fin.succ) bR')) l = _
                  rw [Matrix.mulVec_mulVec]
            _ = (head (σ 0) b₀ *ᵥ (fac.Lmat *ᵥ fac.row.evalVec (σ ∘ Fin.succ) bR')) l := by
                  rw [hmul]
                  simp only [A0, Matrix.mulVec_mulVec]
            _ = (RowMPS.cons head tail).evalVec σ (.cons b₀ bR') l := by
                  rw [fac.eval_eq (σ ∘ Fin.succ) bR']
                  rfl }

/-- Bring any nonempty `RowMPS d (.cons b0 bRest) 1` into right-canonical form with orthogonality
center at column `0` (`eq:R2`, lines 444–450). -/
noncomputable def canonicalize {d N b0 : ℕ} {bRest : DimVec N} :
    RowMPS d (.cons b0 bRest) 1 → RowMPS d (.cons b0 bRest) 1
  | .cons head tail =>
    let fac := tail.canonicalizeChain
    .cons (fun σ b ↦ head σ b * fac.Lmat) fac.row

/-- `RowMPS.canonicalize` produces a right-canonical `RowMPS`. -/
theorem canonicalize_isRightCanonical {d N b0 : ℕ} {bRest : DimVec N} :
    ∀ r : RowMPS d (.cons b0 bRest) 1, r.canonicalize.IsRightCanonical
  | .cons _ tail => tail.canonicalizeChain.isRightIso

/-- `RowMPS.canonicalize` preserves evaluation exactly. -/
theorem canonicalize_eval {d N b0 : ℕ} {bRest : DimVec N} :
    ∀ (r : RowMPS d (.cons b0 bRest) 1) (σ : Fin (N + 1) → Fin d)
      (b : BondIdx (.cons b0 bRest)),
      r.canonicalize.eval σ b = r.eval σ b
  | .cons head tail, σ, .cons b₀ bR' => by
    simp only [canonicalize, eval, evalVec, ← Matrix.mulVec_mulVec,
      tail.canonicalizeChain.eval_eq]

/-- Exact contraction of a sampled row `dm : DownMPS vMid 1` with the next row MPO `w`,
followed by right-to-left LQ canonicalization (`eq:R2`). -/
noncomputable def contractAndCanonicalize {d N b0 : ℕ} {vMid : DimVec (N + 1)}
    {bRest : DimVec N} (dm : DownMPS vMid 1) (w : RowMPO d vMid (.cons b0 bRest) 1) :
    RowMPS d (.cons b0 bRest) 1 :=
  (contractDownMPO dm w).canonicalize

/-- `contractAndCanonicalize` produces a right-canonical row. -/
theorem contractAndCanonicalize_isRightCanonical {d N b0 : ℕ} {vMid : DimVec (N + 1)}
    {bRest : DimVec N} (dm : DownMPS vMid 1) (w : RowMPO d vMid (.cons b0 bRest) 1) :
    (contractAndCanonicalize dm w).IsRightCanonical :=
  canonicalize_isRightCanonical _

/-- `contractAndCanonicalize` computes the exact vertical contraction over `m : BondIdx vMid`. -/
theorem contractAndCanonicalize_eval {d N b0 : ℕ} {vMid : DimVec (N + 1)}
    {bRest : DimVec N} (dm : DownMPS vMid 1) (w : RowMPO d vMid (.cons b0 bRest) 1)
    (σ : Fin (N + 1) → Fin d) (b : BondIdx (.cons b0 bRest)) :
    (contractAndCanonicalize dm w).eval σ b =
      ∑ m : BondIdx vMid, dm.eval m * w.eval σ m b := by
  rw [contractAndCanonicalize, canonicalize_eval]
  have h := contractDownMPO_evalVec dm w σ b 0 0
  have h0 : finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) = (0 : Fin (1 * 1)) := Fin.ext (by omega)
  rw [h0] at h
  exact h

/-- Contracting a unit-norm `DownMPS` with an all-up-left-isometric `RowMPO` preserves unit norm. -/
theorem contractAndCanonicalize_normSq {d N b0 : ℕ} {vMid : DimVec (N + 1)}
    {bRest : DimVec N} (dm : DownMPS vMid 1) (w : RowMPO d vMid (.cons b0 bRest) 1)
    (hIso : w.IsAllUpLeftIsometric)
    (hdm : ∑ m : BondIdx vMid, ‖dm.eval m‖ ^ 2 = 1) :
    (contractAndCanonicalize dm w).normSq = 1 := by
  have hre (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  simp only [normSq, Complex.ofReal_sum, Fin.sum_univ_one, Complex.ofReal_one]
  calc
    ∑ σ : Fin (N + 1) → Fin d, ∑ b : BondIdx (.cons b0 bRest),
        ((‖(contractAndCanonicalize dm w).eval σ b‖ ^ 2 : ℝ) : ℂ)
        = ∑ σ : Fin (N + 1) → Fin d, ∑ b : BondIdx (.cons b0 bRest),
            ∑ m : BondIdx vMid, ∑ m' : BondIdx vMid,
              (dm.eval m * star (dm.eval m')) * (w.eval σ m b * star (w.eval σ m' b)) := by
          refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hre, contractAndCanonicalize_eval, star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m' _ ↦ ?_
          rw [star_mul']
          ring
    _ = ∑ m : BondIdx vMid, ∑ m' : BondIdx vMid,
          (dm.eval m * star (dm.eval m')) *
            (∑ σ : Fin (N + 1) → Fin d, ∑ b : BondIdx (.cons b0 bRest),
              w.eval σ m b * star (w.eval σ m' b)) :=
          sum_mul_factor_4 (fun m m' ↦ dm.eval m * star (dm.eval m'))
            (fun σ b m m' ↦ w.eval σ m b * star (w.eval σ m' b))
    _ = ∑ m : BondIdx vMid, dm.eval m * star (dm.eval m) := by
          simp_rw [w.sum_eval_mul_star hIso]
          simp
    _ = 1 := by
          simp_rw [← hre, ← Complex.ofReal_sum, hdm, Complex.ofReal_one]

end RowMPS

end Papers.arxiv_2602_02245

end
