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
public import Papers.arxiv_2602_02245.IsoTNSSampling
public import Papers.arxiv_2602_02245.IsoTNSTopK
public import Papers.arxiv_2602_02245.Complexity
public import CslibFrontier.Foundations.Quantum.Measurement

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card

/-!
# Section 4 GHZ Benchmark State and Exact Bond-Dimension-2 2D isoTNS

This module formalizes the shared vertical-row tree infrastructure and the GHZ-state benchmark
from Section 4 of `arXiv:2602.02245` (`main.tex`, lines 648–777):

1. **Shared vertical-row tree infrastructure**:
   - `dimConst`, `bondProd`, `uniformVertRow`, `uniformVertBottomRow`, and exact contraction
     identities (`uniformVertBottomRow_eval`, `sum_uniformVertRow_mul_bondProd`,
     `sum_topRow_mul_bondProd_nil`, `sum_topRow_mul_bondProd_cons`).
2. **GHZ state (`eq:GHZ`, lines 655–662, 721, 743)**:
   - `ghzAmplitude`, `ghzState`, `ghzState_norm`, and `ghz_support_card` (`= 2`).
   - Explicit bond-dimension-2 2D isoTNS `ghzIsoTNS M N` for every `(M + 1) × (N + 1)` lattice,
     proved isometric (`ghzIsoTNS_isIsoTNS`), bond-bounded (`ghzIsoTNS_maxBond_le_two`), exact
     (`ghzIsoTNS_eval`), and having zero KL divergence under both Algorithm 4
     (`ghzIsoTNS_sample_klDiv_eq_zero`) and Algorithm 6 with `K ≥ 2`
     (`ghzIsoTNS_topK_klDiv_eq_zero`).
3. **Unconditional non-degenerate `2 × 2` GHZ joint non-vacuity witness**
   (`nondegenerate_2x2_ghz_witness`).
-/

open scoped BigOperators Matrix ComplexConjugate

public section

namespace Papers.arxiv_2602_02245

open DimVec

/-! ### Shared Vertical-Row Infrastructure for Exact Bond-Dimension-2 isoTNS -/

/-- A length-`N` vertical bond dimension vector with every entry equal to `c`. -/
@[expose] def dimConst (c : ℕ) : (N : ℕ) → DimVec N
  | 0 => .nil
  | N + 1 => .cons c (dimConst c N)

/-- Product of per-column amplitudes along a `BondIdx (dimConst u N)`. -/
def bondProd {u : ℕ} : ∀ {N : ℕ}, (Fin N → Fin u → ℂ) → BondIdx (dimConst u N) → ℂ
  | 0, _, .nil => 1
  | _ + 1, f, .cons u₀ uR => f 0 u₀ * bondProd (f ∘ Fin.succ) uR

theorem bondProd_nil {u : ℕ} (f : Fin 0 → Fin u → ℂ) : bondProd f .nil = 1 := by rfl

theorem bondProd_cons {u N : ℕ} (f : Fin (N + 1) → Fin u → ℂ) (u₀ : Fin u)
    (uR : BondIdx (dimConst u N)) :
    bondProd f (.cons u₀ uR) = f 0 u₀ * bondProd (f ∘ Fin.succ) uR := by rfl

/-- Build a width-`N` row MPO with trivial (`1`-dimensional) horizontal bonds and uniform site
tensor `site : Fin d → Fin u → Fin b → Matrix (Fin 1) (Fin 1) ℂ`. -/
def uniformVertRow {d u b : ℕ} (site : Fin d → Fin u → Fin b → Matrix (Fin 1) (Fin 1) ℂ) :
    (N : ℕ) → RowMPO d (dimConst u N) (dimConst b N) 1
  | 0 => .nil
  | N + 1 => .cons site (uniformVertRow site N)

/-- Build a bottom width-`N` row MPO (`vDown = DimVec.ones N`) with trivial horizontal bonds. -/
def uniformVertBottomRow {d u : ℕ} (site : Fin d → Fin u → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ) :
    (N : ℕ) → RowMPO d (dimConst u N) (DimVec.ones N) 1
  | 0 => .nil
  | N + 1 => .cons site (uniformVertBottomRow site N)

theorem uniformVertRow_isAllUpLeftIsometric {d u b : ℕ}
    (site : Fin d → Fin u → Fin b → Matrix (Fin 1) (Fin 1) ℂ)
    (hSite : IsUpLeftIsometry site) :
    ∀ N : ℕ, (uniformVertRow site N).IsAllUpLeftIsometric
  | 0 => RowMPO.isAllUpLeftIsometric_nil
  | N + 1 =>
    (RowMPO.isAllUpLeftIsometric_cons site (uniformVertRow site N)).mpr
      ⟨hSite, uniformVertRow_isAllUpLeftIsometric site hSite N⟩

theorem uniformVertBottomRow_isAllUpLeftIsometric {d u : ℕ}
    (site : Fin d → Fin u → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ)
    (hSite : IsUpLeftIsometry site) :
    ∀ N : ℕ, (uniformVertBottomRow site N).IsAllUpLeftIsometric
  | 0 => RowMPO.isAllUpLeftIsometric_nil
  | N + 1 =>
    (RowMPO.isAllUpLeftIsometric_cons site (uniformVertBottomRow site N)).mpr
      ⟨hSite, uniformVertBottomRow_isAllUpLeftIsometric site hSite N⟩

/-- Summing over `BondIdx (dimConst b 0)` evaluates at `.nil`. -/
theorem sum_bondIdx_dimConst_zero {b : ℕ} {α : Type*} [AddCommMonoid α]
    (f : BondIdx (dimConst b 0) → α) :
    ∑ v : BondIdx (dimConst b 0), f v = f .nil :=
  sum_bondIdx_nil f

/-- Summing over `BondIdx (dimConst b (N + 1))` splits into `Fin b` and `BondIdx (dimConst b N)`.
-/
theorem sum_bondIdx_dimConst_succ {b N : ℕ} {α : Type*} [AddCommMonoid α]
    (f : BondIdx (dimConst b (N + 1)) → α) :
    ∑ v : BondIdx (dimConst b (N + 1)), f v =
      ∑ b₀ : Fin b, ∑ vR : BondIdx (dimConst b N), f (.cons b₀ vR) :=
  sum_bondIdx_cons f

theorem uniformVertRow_maxBond_le {d u b : ℕ}
    (site : Fin d → Fin u → Fin b → Matrix (Fin 1) (Fin 1) ℂ)
    (hu : u ≤ 2) (hb : b ≤ 2) :
    ∀ N : ℕ, (uniformVertRow site N).maxBond ≤ 2
  | 0 => by
    have h : (uniformVertRow site 0).maxBond = 1 := RowMPO.maxBond_nil
    omega
  | N + 1 => by
    have h : (uniformVertRow site (N + 1)).maxBond =
        max (max 1 (max u b)) (uniformVertRow site N).maxBond :=
      RowMPO.maxBond_cons site (uniformVertRow site N)
    have ih := uniformVertRow_maxBond_le site hu hb N
    omega

theorem uniformVertBottomRow_maxBond_le {d u : ℕ}
    (site : Fin d → Fin u → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ) (hu : u ≤ 2) :
    ∀ N : ℕ, (uniformVertBottomRow site N).maxBond ≤ 2
  | 0 => by
    have h : (uniformVertBottomRow site 0).maxBond = 1 := RowMPO.maxBond_nil
    omega
  | N + 1 => by
    have h : (uniformVertBottomRow site (N + 1)).maxBond =
        max (max 1 (max u 1)) (uniformVertBottomRow site N).maxBond :=
      RowMPO.maxBond_cons site (uniformVertBottomRow site N)
    have ih := uniformVertBottomRow_maxBond_le site hu N
    omega

theorem uniformVertBottomRow_eval {d u : ℕ}
    (site : Fin d → Fin u → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ) :
    ∀ {N : ℕ} (σ : Fin N → Fin d) (v : BondIdx (dimConst u N)),
      (uniformVertBottomRow site N).eval σ v (DimVec.onesIdx N) =
        bondProd (fun j u_j ↦ site (σ j) u_j 0 0 0) v
  | 0, σ, .nil => by
    have h1 : (uniformVertBottomRow site 0).eval σ .nil (DimVec.onesIdx 0) = 1 := by
      refine (RowMPO.eval_eq _ _ _ _).trans ?_
      rw [DimVec.onesIdx_zero]
      exact RowMPO.evalVec_nil σ 0
    rw [h1, bondProd_nil]
  | N + 1, σ, .cons u₀ uR => by
    have h1 : (uniformVertBottomRow site (N + 1)).eval σ (.cons u₀ uR) (DimVec.onesIdx (N + 1)) =
        (site (σ 0) u₀ 0 *ᵥ
          (uniformVertBottomRow site N).evalVec (σ ∘ Fin.succ) uR (DimVec.onesIdx N)) 0 := by
      refine (RowMPO.eval_eq _ _ _ _).trans ?_
      rw [DimVec.onesIdx_succ]
      exact RowMPO.evalVec_cons site (uniformVertBottomRow site N) σ u₀ uR 0 (DimVec.onesIdx N) 0
    rw [h1]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    rw [← RowMPO.eval_eq, uniformVertBottomRow_eval site (σ ∘ Fin.succ) uR, bondProd_cons]
    rfl

theorem sum_uniformVertRow_mul_bondProd {d u b : ℕ}
    (site : Fin d → Fin u → Fin b → Matrix (Fin 1) (Fin 1) ℂ) :
    ∀ {N : ℕ} (σ : Fin N → Fin d) (v : BondIdx (dimConst u N)) (g : Fin N → Fin b → ℂ),
      ∑ w : BondIdx (dimConst b N),
          (uniformVertRow site N).eval σ v w * bondProd g w =
        bondProd (fun j u_j ↦ ∑ b_j : Fin b, site (σ j) u_j b_j 0 0 * g j b_j) v
  | 0, σ, .nil, g => by
    rw [sum_bondIdx_dimConst_zero]
    have h1 : (uniformVertRow site 0).eval σ .nil .nil = 1 :=
      (RowMPO.eval_eq _ _ _ _).trans (RowMPO.evalVec_nil σ 0)
    rw [h1, bondProd_nil, bondProd_nil, mul_one]
  | N + 1, σ, .cons u₀ uR, g => by
    rw [sum_bondIdx_dimConst_succ]
    have hstep :
        ∀ (b₀ : Fin b) (wR : BondIdx (dimConst b N)),
          (uniformVertRow site (N + 1)).eval σ (.cons u₀ uR) (.cons b₀ wR) *
              bondProd g (.cons b₀ wR) =
            (site (σ 0) u₀ b₀ 0 0 * g 0 b₀) *
              ((uniformVertRow site N).eval (σ ∘ Fin.succ) uR wR *
                bondProd (g ∘ Fin.succ) wR) := fun b₀ wR ↦ by
      have h1 : (uniformVertRow site (N + 1)).eval σ (.cons u₀ uR) (.cons b₀ wR) =
          (site (σ 0) u₀ b₀ *ᵥ
            (uniformVertRow site N).evalVec (σ ∘ Fin.succ) uR wR) 0 :=
        (RowMPO.eval_eq _ _ _ _).trans
          (RowMPO.evalVec_cons site (uniformVertRow site N) σ u₀ uR b₀ wR 0)
      rw [h1, bondProd_cons]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      rw [← RowMPO.eval_eq]
      ring
    simp_rw [hstep, ← Finset.mul_sum, sum_uniformVertRow_mul_bondProd, ← Finset.sum_mul]
    rw [bondProd_cons]
    rfl

/-- Contraction of a length-1 top row `(RowMPO.cons site RowMPO.nil)` against a `bondProd`. -/
theorem sum_topRow_mul_bondProd_single {d b bL : ℕ}
    (site : Fin d → Fin 1 → Fin b → Matrix (Fin bL) (Fin 1) ℂ)
    (σ : Fin 1 → Fin d) (G : Fin 1 → Fin b → ℂ) (l : Fin bL) :
    ∑ v : BondIdx (dimConst b 1),
        (RowMPO.cons site RowMPO.nil).evalVec σ (DimVec.onesIdx 1) v l * bondProd G v =
      ∑ b₀ : Fin b, G 0 b₀ * site (σ 0) 0 b₀ l 0 := by
  rw [sum_bondIdx_dimConst_succ]
  refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
  rw [sum_bondIdx_dimConst_zero]
  have h1 : (RowMPO.cons site RowMPO.nil).evalVec σ (DimVec.onesIdx 1) (.cons b₀ .nil) l =
      (site (σ 0) 0 b₀ *ᵥ
        (RowMPO.nil : RowMPO d .nil .nil 1).evalVec (σ ∘ Fin.succ) .nil .nil) l := by
    rw [DimVec.onesIdx_succ, DimVec.onesIdx_zero]
    exact RowMPO.evalVec_cons site RowMPO.nil σ 0 .nil b₀ .nil l
  have h2 : bondProd G (.cons b₀ .nil) = G 0 b₀ :=
    (bondProd_cons G b₀ (.nil : BondIdx (dimConst b 0))).trans (by rw [bondProd_nil, mul_one])
  refine (congrArg₂ (· * ·) h1 h2).trans ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, RowMPO.evalVec_nil, mul_one]
  ring

theorem sum_topRow_mul_bondProd_nil {d b : ℕ}
    (σ : Fin 0 → Fin d) (G : Fin 0 → Fin b → ℂ) (l : Fin 1) :
    ∑ v : BondIdx (dimConst b 0),
        (RowMPO.nil : RowMPO d (DimVec.ones 0) (dimConst b 0) 1).evalVec σ
            (DimVec.onesIdx 0) v l *
          bondProd G v = 1 := by
  rw [sum_bondIdx_dimConst_zero]
  have h1 : (RowMPO.nil : RowMPO d (DimVec.ones 0) (dimConst b 0) 1).evalVec σ
      (DimVec.onesIdx 0) .nil l = 1 := by
    rw [DimVec.onesIdx_zero]
    exact RowMPO.evalVec_nil σ l
  rw [h1, bondProd_nil, mul_one]

theorem sum_topRow_mul_bondProd_cons {d b N bL bR : ℕ}
    (site : Fin d → Fin 1 → Fin b → Matrix (Fin bL) (Fin bR) ℂ)
    (tail : RowMPO d (DimVec.ones N) (dimConst b N) bR)
    (σ : Fin (N + 1) → Fin d) (G : Fin (N + 1) → Fin b → ℂ) (l : Fin bL) :
    ∑ v : BondIdx (dimConst b (N + 1)),
        (RowMPO.cons site tail).evalVec σ (DimVec.onesIdx (N + 1)) v l * bondProd G v =
      ∑ b₀ : Fin b, G 0 b₀ *
        (site (σ 0) 0 b₀ *ᵥ fun r ↦
          ∑ vR : BondIdx (dimConst b N),
            tail.evalVec (σ ∘ Fin.succ) (DimVec.onesIdx N) vR r *
              bondProd (G ∘ Fin.succ) vR) l := by
  rw [sum_bondIdx_dimConst_succ]
  refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
  calc
    ∑ vR : BondIdx (dimConst b N),
        (RowMPO.cons site tail).evalVec σ (DimVec.onesIdx (N + 1)) (.cons b₀ vR) l *
          bondProd G (.cons b₀ vR)
        = ∑ vR : BondIdx (dimConst b N), ∑ r : Fin bR,
            (G 0 b₀ * site (σ 0) 0 b₀ l r) *
              (tail.evalVec (σ ∘ Fin.succ) (DimVec.onesIdx N) vR r *
                bondProd (G ∘ Fin.succ) vR) := by
          refine Finset.sum_congr rfl fun vR _ ↦ ?_
          have h1 : (RowMPO.cons site tail).evalVec σ (DimVec.onesIdx (N + 1)) (.cons b₀ vR) l =
              (site (σ 0) 0 b₀ *ᵥ tail.evalVec (σ ∘ Fin.succ) (DimVec.onesIdx N) vR) l := by
            rw [DimVec.onesIdx_succ]
            exact RowMPO.evalVec_cons site tail σ 0 (DimVec.onesIdx N) b₀ vR l
          rw [h1, bondProd_cons]
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
    _ = ∑ r : Fin bR,
          (G 0 b₀ * site (σ 0) 0 b₀ l r) *
            ∑ vR : BondIdx (dimConst b N),
              tail.evalVec (σ ∘ Fin.succ) (DimVec.onesIdx N) vR r *
                bondProd (G ∘ Fin.succ) vR := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
    _ = G 0 b₀ *
          (site (σ 0) 0 b₀ *ᵥ fun r ↦
            ∑ vR : BondIdx (dimConst b N),
              tail.evalVec (σ ∘ Fin.succ) (DimVec.onesIdx N) vR r *
                bondProd (G ∘ Fin.succ) vR) l := by
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring

private theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem inv_sqrt_norm_sq (n : ℕ) :
    ‖((1 / Real.sqrt n : ℝ) : ℂ)‖ ^ 2 = (1 / (n : ℝ)) := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Copy-bottom site tensor (`σ = u`) used by both the GHZ and W vertical-tree isoTNS constructions.
-/
def vertCopyBotSite : Fin 2 → Fin 2 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ :=
  fun σ u _ ↦ Matrix.of fun _ _ ↦ if σ = u then 1 else 0

theorem vertCopyBotSite_apply (σ u : Fin 2) (b l r : Fin 1) :
    vertCopyBotSite σ u b l r = if σ = u then 1 else 0 := by rfl

theorem vertCopyBotSite_iso : IsUpLeftIsometry vertCopyBotSite :=
  (isUpLeftIsometry_iff _).mpr fun u u' l l' ↦ by
    fin_cases u <;> fin_cases u' <;> fin_cases l <;> fin_cases l' <;>
      simp [vertCopyBotSite]

/-! ### Part 1: GHZ State (`eq:GHZ`) and Exact Bond-Dimension-2 2D isoTNS -/

/-- Exact GHZ-state amplitude on an `(M + 1) × (N + 1)` qubit lattice (`eq:GHZ`, line 658). -/
noncomputable def ghzAmplitude (M N : ℕ) (σ : Fin (M + 1) → Fin (N + 1) → Fin 2) : ℂ :=
  if (∀ i j, σ i j = 0) ∨ (∀ i j, σ i j = 1) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

/-- Exact GHZ quantum state `|GHZ⟩ = (|0⟩^{⊗(M+1)(N+1)} + |1⟩^{⊗(M+1)(N+1)}) / √2`. -/
noncomputable def ghzState (M N : ℕ) :
    EuclideanSpace ℂ (Fin (M + 1) → Fin (N + 1) → Fin 2) :=
  WithLp.toLp 2 (ghzAmplitude M N)

/-- The GHZ distribution has exact support size `2` (all-zero and all-one configurations). -/
theorem ghz_support_card (M N : ℕ) :
    (Finset.univ.filter fun σ : Fin (M + 1) → Fin (N + 1) → Fin 2 ↦
      0 < ‖ghzAmplitude M N σ‖ ^ 2).card = 2 := by
  let z0 : Fin (M + 1) → Fin (N + 1) → Fin 2 := fun _ _ ↦ 0
  let z1 : Fin (M + 1) → Fin (N + 1) → Fin 2 := fun _ _ ↦ 1
  have hne : z0 ≠ z1 := fun h ↦ Fin.zero_ne_one (congrFun (congrFun h 0) 0)
  have hset :
      (Finset.univ.filter fun σ : Fin (M + 1) → Fin (N + 1) → Fin 2 ↦
        0 < ‖ghzAmplitude M N σ‖ ^ 2) = ({z0, z1} : Finset _) := by
    ext σ
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, ghzAmplitude]
    constructor
    · intro hpos
      split_ifs at hpos with h
      · rcases h with h0 | h1
        · exact Or.inl (funext fun i ↦ funext fun j ↦ h0 i j)
        · exact Or.inr (funext fun i ↦ funext fun j ↦ h1 i j)
      · simp at hpos
    · rintro (rfl | rfl)
      · simp [z0]
      · simp [z1]
  rw [hset, Finset.card_pair hne]

/-- The GHZ state has unit Euclidean norm (`‖ghzState M N‖ = 1`). -/
theorem ghzState_norm (M N : ℕ) : ‖ghzState M N‖ = 1 := by
  let z0 : Fin (M + 1) → Fin (N + 1) → Fin 2 := fun _ _ ↦ 0
  let z1 : Fin (M + 1) → Fin (N + 1) → Fin 2 := fun _ _ ↦ 1
  have hne : z0 ≠ z1 := fun h ↦ Fin.zero_ne_one (congrFun (congrFun h 0) 0)
  have hnorm_sq : ‖ghzState M N‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum :
        ∑ σ : Fin (M + 1) → Fin (N + 1) → Fin 2, ‖(ghzState M N).ofLp σ‖ ^ 2 =
          ∑ σ ∈ ({z0, z1} : Finset _), ‖(ghzState M N).ofLp σ‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot ↦ ?_
      have hnot0 : ¬∀ i j, σ i j = 0 := fun h ↦ hnot (by
        have hσ : σ = z0 := funext fun i ↦ funext fun j ↦ h i j
        rw [hσ]; exact Finset.mem_insert_self z0 {z1})
      have hnot1 : ¬∀ i j, σ i j = 1 := fun h ↦ hnot (Finset.mem_insert_of_mem <| by
        rw [Finset.mem_singleton]; exact funext fun i ↦ funext fun j ↦ h i j)
      simp [ghzState, ghzAmplitude, hnot0, hnot1]
    rw [hsum, Finset.sum_pair hne]
    simp [ghzState, ghzAmplitude, z0, z1]
    norm_num
  nlinarith [norm_nonneg (ghzState M N)]

private def ghzMidSite : Fin 2 → Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℂ :=
  fun σ u b ↦ Matrix.of fun _ _ ↦ if σ = u ∧ b = u then 1 else 0

private theorem ghzMidSite_iso : IsUpLeftIsometry ghzMidSite :=
  (isUpLeftIsometry_iff _).mpr fun u u' l l' ↦ by
    fin_cases u <;> fin_cases u' <;> fin_cases l <;> fin_cases l' <;>
      simp [ghzMidSite, Fin.sum_univ_two]

/-- Lower `m + 1` vertical-tree rows of the bond-dimension-2 GHZ 2D isoTNS. -/
def ghzLowerGrid : (m N : ℕ) → PEPSGrid 2 N (m + 1) (dimConst 2 N)
  | 0, N => .cons (uniformVertBottomRow vertCopyBotSite N) .nil
  | m + 1, N => .cons (uniformVertRow ghzMidSite N) (ghzLowerGrid m N)

private theorem ghzLowerGrid_iso : ∀ (m N : ℕ), (ghzLowerGrid m N).IsAllUpLeftIsometric
  | 0, N => (PEPSGrid.isAllUpLeftIsometric_cons _ _).mpr
      ⟨uniformVertBottomRow_isAllUpLeftIsometric vertCopyBotSite vertCopyBotSite_iso N,
        PEPSGrid.isAllUpLeftIsometric_nil⟩
  | m + 1, N => (PEPSGrid.isAllUpLeftIsometric_cons _ _).mpr
      ⟨uniformVertRow_isAllUpLeftIsometric ghzMidSite ghzMidSite_iso N, ghzLowerGrid_iso m N⟩

private theorem ghzLowerGrid_maxBond : ∀ (m N : ℕ), (ghzLowerGrid m N).maxBond ≤ 2
  | 0, N => by
    rw [ghzLowerGrid, PEPSGrid.maxBond_cons, PEPSGrid.maxBond_nil]
    have h := uniformVertBottomRow_maxBond_le vertCopyBotSite (le_refl 2) N
    omega
  | m + 1, N => by
    rw [ghzLowerGrid, PEPSGrid.maxBond_cons]
    have h1 := uniformVertRow_maxBond_le ghzMidSite (le_refl 2) (le_refl 2) N
    have h2 := ghzLowerGrid_maxBond m N
    omega

private theorem ghzLowerGrid_evalVec :
    ∀ (m N : ℕ) (σ : Fin (m + 1) → Fin N → Fin 2) (u : BondIdx (dimConst 2 N)),
      (ghzLowerGrid m N).evalVec σ u =
        bondProd (fun j u_j ↦ if ∀ i : Fin (m + 1), σ i j = u_j then 1 else 0) u
  | 0, N, σ, u => by
    rw [ghzLowerGrid, PEPSGrid.evalVec_cons]
    have hsum :
        ∑ b : BondIdx (DimVec.ones N),
            (uniformVertBottomRow vertCopyBotSite N).eval (σ 0) u b *
              (PEPSGrid.nil : PEPSGrid 2 N 0 (DimVec.ones N)).evalVec (σ ∘ Fin.succ) b =
          (uniformVertBottomRow vertCopyBotSite N).eval (σ 0) u (DimVec.onesIdx N) := by
      rw [Finset.sum_eq_single (DimVec.onesIdx N)]
      · rw [PEPSGrid.evalVec_nil, mul_one]
      · intro b _ hne
        exact absurd (DimVec.eq_onesIdx b) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, uniformVertBottomRow_eval]
    congr 1
    funext j u_j
    simp [vertCopyBotSite]
  | m + 1, N, σ, u => by
    rw [ghzLowerGrid, PEPSGrid.evalVec_cons]
    simp_rw [ghzLowerGrid_evalVec m N (σ ∘ Fin.succ), sum_uniformVertRow_mul_bondProd]
    congr 1
    funext j u_j
    rw [Fin.sum_univ_two]
    fin_cases u_j
    · by_cases h0 : σ 0 j = 0 <;> by_cases ht : ∀ i : Fin (m + 1), σ i.succ j = 0
      · have hall : ∀ i : Fin (m + 2), σ i j = 0 := Fin.cases h0 ht
        simp [ghzMidSite, h0, ht, hall]
      · have hnot : ¬∀ i : Fin (m + 2), σ i j = 0 := fun h ↦ ht fun i ↦ h i.succ
        simp [ghzMidSite, h0, ht, hnot]
      · have hnot : ¬∀ i : Fin (m + 2), σ i j = 0 := fun h ↦ h0 (h 0)
        simp [ghzMidSite, h0, ht, hnot]
      · have hnot : ¬∀ i : Fin (m + 2), σ i j = 0 := fun h ↦ h0 (h 0)
        simp [ghzMidSite, h0, ht, hnot]
    · by_cases h1 : σ 0 j = 1 <;> by_cases ht : ∀ i : Fin (m + 1), σ i.succ j = 1
      · have hall : ∀ i : Fin (m + 2), σ i j = 1 := Fin.cases h1 ht
        simp [ghzMidSite, h1, ht, hall]
      · have hnot : ¬∀ i : Fin (m + 2), σ i j = 1 := fun h ↦ ht fun i ↦ h i.succ
        simp [ghzMidSite, h1, ht, hnot]
      · have hnot : ¬∀ i : Fin (m + 2), σ i j = 1 := fun h ↦ h1 (h 0)
        simp [ghzMidSite, h1, ht, hnot]
      · have hnot : ¬∀ i : Fin (m + 2), σ i j = 1 := fun h ↦ h1 (h 0)
        simp [ghzMidSite, h1, ht, hnot]

/-- Top-row tail for `M ≥ 1` (down-bonds all `2`, width `k + 1`). -/
def ghzTopTail2 : (k : ℕ) → RowMPO 2 (DimVec.ones (k + 1)) (dimConst 2 (k + 1)) 2
  | 0 => .cons (fun σ _ b ↦ Matrix.of fun l _ ↦ if σ = l ∧ b = l then 1 else 0) .nil
  | k + 1 =>
    .cons (fun σ _ b ↦ Matrix.of fun l r ↦ if σ = l ∧ b = l ∧ r = l then 1 else 0)
      (ghzTopTail2 k)

/-- Top-row tail for `M = 0` (down-bonds all `1`, width `k + 1`). -/
def ghzTopTail1 : (k : ℕ) → RowMPO 2 (DimVec.ones (k + 1)) (DimVec.ones (k + 1)) 2
  | 0 => .cons (fun σ _ _ ↦ Matrix.of fun l _ ↦ if σ = l then 1 else 0) .nil
  | k + 1 =>
    .cons (fun σ _ _ ↦ Matrix.of fun l r ↦ if σ = l ∧ r = l then 1 else 0) (ghzTopTail1 k)

private theorem ghzTopTail1_iso : ∀ k : ℕ, (ghzTopTail1 k).IsAllUpLeftIsometric
  | 0 => (RowMPO.isAllUpLeftIsometric_cons _ _).mpr
      ⟨(isUpLeftIsometry_iff _).mpr fun u u' l l' ↦ by
        fin_cases u; fin_cases u'; fin_cases l <;> fin_cases l' <;> simp,
        RowMPO.isAllUpLeftIsometric_nil⟩
  | k + 1 => (RowMPO.isAllUpLeftIsometric_cons _ _).mpr
      ⟨(isUpLeftIsometry_iff _).mpr fun u u' l l' ↦ by
        fin_cases u; fin_cases u'; fin_cases l <;> fin_cases l' <;> simp [Fin.sum_univ_two],
        ghzTopTail1_iso k⟩

private theorem ghzTopTail2_iso : ∀ k : ℕ, (ghzTopTail2 k).IsAllUpLeftIsometric
  | 0 => (RowMPO.isAllUpLeftIsometric_cons _ _).mpr
      ⟨(isUpLeftIsometry_iff _).mpr fun u u' l l' ↦ by
        fin_cases u; fin_cases u'; fin_cases l <;> fin_cases l' <;> simp [Fin.sum_univ_two],
        RowMPO.isAllUpLeftIsometric_nil⟩
  | k + 1 => (RowMPO.isAllUpLeftIsometric_cons _ _).mpr
      ⟨(isUpLeftIsometry_iff _).mpr fun u u' l l' ↦ by
        fin_cases u; fin_cases u'; fin_cases l <;> fin_cases l' <;> simp [Fin.sum_univ_two],
        ghzTopTail2_iso k⟩

private theorem ghzTopTail1_maxBond : ∀ k : ℕ, (ghzTopTail1 k).maxBond ≤ 2
  | 0 => by
    have h1 : (ghzTopTail1 0).maxBond =
        max (max 2 (max 1 1))
          (RowMPO.nil : RowMPO 2 (DimVec.ones 0) (DimVec.ones 0) 1).maxBond :=
      RowMPO.maxBond_cons _ RowMPO.nil
    have h2 : (RowMPO.nil : RowMPO 2 (DimVec.ones 0) (DimVec.ones 0) 1).maxBond = 1 :=
      RowMPO.maxBond_nil
    omega
  | k + 1 => by
    have h1 : (ghzTopTail1 (k + 1)).maxBond =
        max (max 2 (max 1 1)) (ghzTopTail1 k).maxBond :=
      RowMPO.maxBond_cons _ (ghzTopTail1 k)
    have ih := ghzTopTail1_maxBond k
    omega

private theorem ghzTopTail2_maxBond : ∀ k : ℕ, (ghzTopTail2 k).maxBond ≤ 2
  | 0 => by
    have h1 : (ghzTopTail2 0).maxBond =
        max (max 2 (max 1 2))
          (RowMPO.nil : RowMPO 2 (DimVec.ones 0) (dimConst 2 0) 1).maxBond :=
      RowMPO.maxBond_cons _ RowMPO.nil
    have h2 : (RowMPO.nil : RowMPO 2 (DimVec.ones 0) (dimConst 2 0) 1).maxBond = 1 :=
      RowMPO.maxBond_nil
    omega
  | k + 1 => by
    have h1 : (ghzTopTail2 (k + 1)).maxBond =
        max (max 2 (max 1 2)) (ghzTopTail2 k).maxBond :=
      RowMPO.maxBond_cons _ (ghzTopTail2 k)
    have ih := ghzTopTail2_maxBond k
    omega

private theorem ghzTopTail1_evalVec :
    ∀ (k : ℕ) (σ : Fin (k + 1) → Fin 2) (l : Fin 2),
      (ghzTopTail1 k).evalVec σ (DimVec.onesIdx (k + 1)) (DimVec.onesIdx (k + 1)) l =
        if ∀ j : Fin (k + 1), σ j = l then 1 else 0
  | 0, σ, l => by
    have h1 : (ghzTopTail1 0).evalVec σ (DimVec.onesIdx 1) (DimVec.onesIdx 1) l =
        ((Matrix.of fun l' (_ : Fin 1) ↦ if σ 0 = l' then (1 : ℂ) else 0) *ᵥ
          (RowMPO.nil : RowMPO 2 .nil .nil 1).evalVec (σ ∘ Fin.succ) .nil .nil) l := by
      rw [DimVec.onesIdx_succ, DimVec.onesIdx_zero]
      exact RowMPO.evalVec_cons (fun σ _ _ ↦ Matrix.of fun l' _ ↦ if σ = l' then 1 else 0)
        RowMPO.nil σ 0 .nil 0 .nil l
    rw [h1]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, RowMPO.evalVec_nil, mul_one,
      Matrix.of_apply]
    by_cases h : σ 0 = l
    · have hall : ∀ j : Fin 1, σ j = l := fun j ↦ by rw [Fin.eq_zero j]; exact h
      simp [h, hall]
    · have hnot : ¬∀ j : Fin 1, σ j = l := fun hall ↦ h (hall 0)
      simp [h, hnot]
  | k + 1, σ, l => by
    have h1 : (ghzTopTail1 (k + 1)).evalVec σ (DimVec.onesIdx (k + 2)) (DimVec.onesIdx (k + 2)) l =
        ((Matrix.of fun l' r ↦ if σ 0 = l' ∧ r = l' then (1 : ℂ) else 0) *ᵥ
          (ghzTopTail1 k).evalVec (σ ∘ Fin.succ) (DimVec.onesIdx (k + 1))
            (DimVec.onesIdx (k + 1))) l := by
      rw [DimVec.onesIdx_succ]
      exact RowMPO.evalVec_cons (fun σ _ _ ↦ Matrix.of fun l' r ↦ if σ = l' ∧ r = l' then 1 else 0)
        (ghzTopTail1 k) σ 0 (DimVec.onesIdx (k + 1)) 0 (DimVec.onesIdx (k + 1)) l
    rw [h1]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    simp_rw [ghzTopTail1_evalVec k (σ ∘ Fin.succ)]
    rw [Fin.sum_univ_two]
    fin_cases l
    · by_cases h0 : σ 0 = 0 <;> by_cases ht : ∀ j : Fin (k + 1), σ j.succ = 0
      · have hall : ∀ j : Fin (k + 2), σ j = 0 := Fin.cases h0 ht
        simp [h0, ht, hall]
      · have hnot : ¬∀ j : Fin (k + 2), σ j = 0 := fun h ↦ ht fun j ↦ h j.succ
        simp [h0, ht, hnot]
      · have hnot : ¬∀ j : Fin (k + 2), σ j = 0 := fun h ↦ h0 (h 0)
        simp [h0, ht, hnot]
      · have hnot : ¬∀ j : Fin (k + 2), σ j = 0 := fun h ↦ h0 (h 0)
        simp [h0, ht, hnot]
    · by_cases h1 : σ 0 = 1 <;> by_cases ht : ∀ j : Fin (k + 1), σ j.succ = 1
      · have hall : ∀ j : Fin (k + 2), σ j = 1 := Fin.cases h1 ht
        simp [h1, ht, hall]
      · have hnot : ¬∀ j : Fin (k + 2), σ j = 1 := fun h ↦ ht fun j ↦ h j.succ
        simp [h1, ht, hnot]
      · have hnot : ¬∀ j : Fin (k + 2), σ j = 1 := fun h ↦ h1 (h 0)
        simp [h1, ht, hnot]
      · have hnot : ¬∀ j : Fin (k + 2), σ j = 1 := fun h ↦ h1 (h 0)
        simp [h1, ht, hnot]

private theorem ghzTopTail2_sum_bondProd :
    ∀ (k : ℕ) (σ₀ : Fin (k + 1) → Fin 2) (G : Fin (k + 1) → Fin 2 → ℂ) (l : Fin 2),
      ∑ v : BondIdx (dimConst 2 (k + 1)),
          (ghzTopTail2 k).evalVec σ₀ (DimVec.onesIdx (k + 1)) v l * bondProd G v =
        if ∀ j : Fin (k + 1), σ₀ j = l then ∏ j : Fin (k + 1), G j l else 0
  | 0, σ₀, G, l => by
    refine (sum_topRow_mul_bondProd_single
      (fun σ _ b ↦ Matrix.of fun l' (_ : Fin 1) ↦ if σ = l' ∧ b = l' then (1 : ℂ) else 0)
      σ₀ G l).trans ?_
    simp only [Matrix.of_apply]
    rw [Fin.sum_univ_two]
    fin_cases l
    · by_cases h0 : σ₀ 0 = 0
      · have hall : ∀ j : Fin 1, σ₀ j = 0 := fun j ↦ by rw [Fin.eq_zero j]; exact h0
        simp [h0, hall]
      · have hnot : ¬∀ j : Fin 1, σ₀ j = 0 := fun h ↦ h0 (h 0)
        simp [h0, hnot]
    · by_cases h1 : σ₀ 0 = 1
      · have hall : ∀ j : Fin 1, σ₀ j = 1 := fun j ↦ by rw [Fin.eq_zero j]; exact h1
        simp [h1, hall]
      · have hnot : ¬∀ j : Fin 1, σ₀ j = 1 := fun h ↦ h1 (h 0)
        simp [h1, hnot]
  | k + 1, σ₀, G, l => by
    refine (sum_topRow_mul_bondProd_cons (b := 2) (N := k + 1)
      (fun σ _ b ↦ Matrix.of fun l' r ↦ if σ = l' ∧ b = l' ∧ r = l' then (1 : ℂ) else 0)
      (ghzTopTail2 k) σ₀ G l).trans ?_
    simp_rw [ghzTopTail2_sum_bondProd k (σ₀ ∘ Fin.succ) (G ∘ Fin.succ)]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Fin.sum_univ_two]
    fin_cases l
    · rw [Fin.sum_univ_two, Fin.sum_univ_two]
      by_cases h0 : σ₀ 0 = 0 <;> by_cases ht : ∀ j : Fin (k + 1), σ₀ j.succ = 0
      · have hall : ∀ j : Fin (k + 2), σ₀ j = 0 := Fin.cases h0 ht
        simp [h0, ht, hall, Fin.prod_univ_succ]
      · have hnot : ¬∀ j : Fin (k + 2), σ₀ j = 0 := fun h ↦ ht fun j ↦ h j.succ
        simp [h0, ht, hnot]
      · have hnot : ¬∀ j : Fin (k + 2), σ₀ j = 0 := fun h ↦ h0 (h 0)
        simp [h0, ht, hnot]
      · have hnot : ¬∀ j : Fin (k + 2), σ₀ j = 0 := fun h ↦ h0 (h 0)
        simp [h0, ht, hnot]
    · rw [Fin.sum_univ_two, Fin.sum_univ_two]
      by_cases h1 : σ₀ 0 = 1 <;> by_cases ht : ∀ j : Fin (k + 1), σ₀ j.succ = 1
      · have hall : ∀ j : Fin (k + 2), σ₀ j = 1 := Fin.cases h1 ht
        simp [h1, ht, hall, Fin.prod_univ_succ]
      · have hnot : ¬∀ j : Fin (k + 2), σ₀ j = 1 := fun h ↦ ht fun j ↦ h j.succ
        simp [h1, ht, hnot]
      · have hnot : ¬∀ j : Fin (k + 2), σ₀ j = 1 := fun h ↦ h1 (h 0)
        simp [h1, ht, hnot]
      · have hnot : ¬∀ j : Fin (k + 2), σ₀ j = 1 := fun h ↦ h1 (h 0)
        simp [h1, ht, hnot]

/-- Explicit exact bond-dimension-2 2D isoTNS for the `(M + 1) × (N + 1)` GHZ state (`eq:GHZ`). -/
noncomputable def ghzIsoTNS : (M N : ℕ) → PEPS (M + 1) (N + 1) 2
  | 0, 0 =>
    let invS2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    .cons (.cons (fun _ _ _ ↦ Matrix.of fun _ _ ↦ invS2) .nil) .nil
  | 0, N + 1 =>
    let invS2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    .cons (.cons (fun σ _ _ ↦ Matrix.of fun _ r ↦ if σ = r then invS2 else 0)
      (ghzTopTail1 N)) .nil
  | m + 1, 0 =>
    let invS2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    .cons (.cons (fun σ _ b ↦ Matrix.of fun _ _ ↦ if σ = b then invS2 else 0) .nil)
      (ghzLowerGrid m 1)
  | m + 1, N + 1 =>
    let invS2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    .cons (.cons (fun σ _ b ↦ Matrix.of fun _ r ↦ if σ = b ∧ σ = r then invS2 else 0)
      (ghzTopTail2 N)) (ghzLowerGrid m (N + 2))

/-- `ghzIsoTNS M N` is a valid 2D isoTNS for all lattice dimensions `M, N`. -/
theorem ghzIsoTNS_isIsoTNS : ∀ M N : ℕ, (ghzIsoTNS M N).IsIsoTNS
  | 0, 0 => (PEPSGrid.isIsoTNS_cons _ _ _).mpr
      ⟨RowMPO.isAllUpLeftIsometric_nil, PEPSGrid.isAllUpLeftIsometric_nil⟩
  | 0, N + 1 => (PEPSGrid.isIsoTNS_cons _ _ _).mpr
      ⟨ghzTopTail1_iso N, PEPSGrid.isAllUpLeftIsometric_nil⟩
  | m + 1, 0 => (PEPSGrid.isIsoTNS_cons _ _ _).mpr
      ⟨RowMPO.isAllUpLeftIsometric_nil, ghzLowerGrid_iso m 1⟩
  | m + 1, N + 1 => (PEPSGrid.isIsoTNS_cons _ _ _).mpr
      ⟨ghzTopTail2_iso N, ghzLowerGrid_iso m (N + 2)⟩

/-- `ghzIsoTNS M N` has maximum bond dimension at most `2`, independent of `M, N` (`main.tex`:660).
-/
theorem ghzIsoTNS_maxBond_le_two : ∀ M N : ℕ, (ghzIsoTNS M N).maxBond ≤ 2
  | 0, 0 => by
    let topRow : RowMPO 2 (DimVec.ones 1) (DimVec.ones 1) 1 :=
      .cons (fun _ _ _ ↦ Matrix.of fun _ _ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ)) .nil
    have h1 : (ghzIsoTNS 0 0).maxBond =
        max topRow.maxBond (PEPSGrid.nil : PEPSGrid 2 1 0 (DimVec.ones 1)).maxBond :=
      PEPSGrid.maxBond_cons topRow PEPSGrid.nil
    have h2 : topRow.maxBond =
        max (max 1 (max 1 1)) (RowMPO.nil : RowMPO 2 .nil .nil 1).maxBond :=
      RowMPO.maxBond_cons _ RowMPO.nil
    have h3 : (RowMPO.nil : RowMPO 2 .nil .nil 1).maxBond = 1 := RowMPO.maxBond_nil
    have h4 : (PEPSGrid.nil : PEPSGrid 2 1 0 (DimVec.ones 1)).maxBond = 1 := PEPSGrid.maxBond_nil
    omega
  | 0, N + 1 => by
    let topRow : RowMPO 2 (DimVec.ones (N + 2)) (DimVec.ones (N + 2)) 1 :=
      .cons (fun σ _ _ ↦ Matrix.of fun _ r ↦
        if σ = r then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) (ghzTopTail1 N)
    have h1 : (ghzIsoTNS 0 (N + 1)).maxBond =
        max topRow.maxBond (PEPSGrid.nil : PEPSGrid 2 (N + 2) 0 (DimVec.ones (N + 2))).maxBond :=
      PEPSGrid.maxBond_cons topRow PEPSGrid.nil
    have h2 : topRow.maxBond = max (max 1 (max 1 1)) (ghzTopTail1 N).maxBond :=
      RowMPO.maxBond_cons _ (ghzTopTail1 N)
    have h3 : (PEPSGrid.nil : PEPSGrid 2 (N + 2) 0 (DimVec.ones (N + 2))).maxBond = 1 :=
      PEPSGrid.maxBond_nil
    have h4 := ghzTopTail1_maxBond N
    omega
  | m + 1, 0 => by
    let topRow : RowMPO 2 (DimVec.ones 1) (dimConst 2 1) 1 :=
      .cons (fun σ _ b ↦ Matrix.of fun _ _ ↦
        if σ = b then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) RowMPO.nil
    have h1 : (ghzIsoTNS (m + 1) 0).maxBond = max topRow.maxBond (ghzLowerGrid m 1).maxBond :=
      PEPSGrid.maxBond_cons topRow (ghzLowerGrid m 1)
    have h2 : topRow.maxBond =
        max (max 1 (max 1 2)) (RowMPO.nil : RowMPO 2 .nil .nil 1).maxBond :=
      RowMPO.maxBond_cons _ RowMPO.nil
    have h3 : (RowMPO.nil : RowMPO 2 .nil .nil 1).maxBond = 1 := RowMPO.maxBond_nil
    have h4 := ghzLowerGrid_maxBond m 1
    omega
  | m + 1, N + 1 => by
    let topRow : RowMPO 2 (DimVec.ones (N + 2)) (dimConst 2 (N + 2)) 1 :=
      .cons (fun σ _ b ↦ Matrix.of fun _ r ↦
        if σ = b ∧ σ = r then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) (ghzTopTail2 N)
    have h1 : (ghzIsoTNS (m + 1) (N + 1)).maxBond =
        max topRow.maxBond (ghzLowerGrid m (N + 2)).maxBond :=
      PEPSGrid.maxBond_cons topRow (ghzLowerGrid m (N + 2))
    have h2 : topRow.maxBond = max (max 1 (max 1 2)) (ghzTopTail2 N).maxBond :=
      RowMPO.maxBond_cons _ (ghzTopTail2 N)
    have h3 := ghzTopTail2_maxBond N
    have h4 := ghzLowerGrid_maxBond m (N + 2)
    omega

/-- `ghzIsoTNS M N` evaluates to the exact GHZ amplitude `ghzAmplitude M N` on every basis state. -/
theorem ghzIsoTNS_eval :
    ∀ (M N : ℕ) (σ : Fin (M + 1) → Fin (N + 1) → Fin 2),
      (ghzIsoTNS M N).eval σ = ghzAmplitude M N σ
  | 0, 0, σ => by
    let topRow : RowMPO 2 (DimVec.ones 1) (DimVec.ones 1) 1 :=
      .cons (fun _ _ _ ↦ Matrix.of fun _ _ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ)) .nil
    have h1 : (ghzIsoTNS 0 0).eval σ =
        ∑ b : BondIdx (DimVec.ones 1),
          topRow.eval (σ 0) (DimVec.onesIdx 1) b *
            (PEPSGrid.nil : PEPSGrid 2 1 0 (DimVec.ones 1)).evalVec (σ ∘ Fin.succ) b :=
      (PEPSGrid.eval_eq _ _).trans (PEPSGrid.evalVec_cons topRow PEPSGrid.nil σ (DimVec.onesIdx 1))
    rw [h1]
    have hsum :
        ∑ b : BondIdx (DimVec.ones 1),
            topRow.eval (σ 0) (DimVec.onesIdx 1) b *
              (PEPSGrid.nil : PEPSGrid 2 1 0 (DimVec.ones 1)).evalVec (σ ∘ Fin.succ) b =
          topRow.eval (σ 0) (DimVec.onesIdx 1) (DimVec.onesIdx 1) := by
      rw [Finset.sum_eq_single (DimVec.onesIdx 1)]
      · rw [PEPSGrid.evalVec_nil, mul_one]
      · intro b _ hne; exact absurd (DimVec.eq_onesIdx b) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    have htop : topRow.eval (σ 0) (DimVec.onesIdx 1) (DimVec.onesIdx 1) =
        ((Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ)) *ᵥ
          (RowMPO.nil : RowMPO 2 .nil .nil 1).evalVec (σ 0 ∘ Fin.succ) .nil .nil) 0 := by
      rw [RowMPO.eval_eq, DimVec.onesIdx_succ, DimVec.onesIdx_zero]
      exact RowMPO.evalVec_cons _ RowMPO.nil (σ 0) 0 .nil 0 .nil 0
    rw [hsum, htop]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, RowMPO.evalVec_nil, mul_one,
      Matrix.of_apply, ghzAmplitude]
    rcases fin2_eq_zero_or_one (σ 0 0) with h | h
    · have hall : ∀ (i : Fin 1) (j : Fin 1), σ i j = 0 := fun i j ↦ by
        rw [Fin.eq_zero i, Fin.eq_zero j]; exact h
      simp [hall]
    · have hall : ∀ (i : Fin 1) (j : Fin 1), σ i j = 1 := fun i j ↦ by
        rw [Fin.eq_zero i, Fin.eq_zero j]; exact h
      simp [hall]
  | 0, N + 1, σ => by
    let topRow : RowMPO 2 (DimVec.ones (N + 2)) (DimVec.ones (N + 2)) 1 :=
      .cons (fun σ _ _ ↦ Matrix.of fun _ r ↦
        if σ = r then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) (ghzTopTail1 N)
    have h1 : (ghzIsoTNS 0 (N + 1)).eval σ =
        ∑ b : BondIdx (DimVec.ones (N + 2)),
          topRow.eval (σ 0) (DimVec.onesIdx (N + 2)) b *
            (PEPSGrid.nil : PEPSGrid 2 (N + 2) 0 (DimVec.ones (N + 2))).evalVec (σ ∘ Fin.succ) b :=
      (PEPSGrid.eval_eq _ _).trans
        (PEPSGrid.evalVec_cons topRow PEPSGrid.nil σ (DimVec.onesIdx (N + 2)))
    rw [h1]
    have hsum :
        ∑ b : BondIdx (DimVec.ones (N + 2)),
            topRow.eval (σ 0) (DimVec.onesIdx (N + 2)) b *
              (PEPSGrid.nil : PEPSGrid 2 (N + 2) 0 (DimVec.ones (N + 2))).evalVec
                (σ ∘ Fin.succ) b =
          topRow.eval (σ 0) (DimVec.onesIdx (N + 2)) (DimVec.onesIdx (N + 2)) := by
      rw [Finset.sum_eq_single (DimVec.onesIdx (N + 2))]
      · rw [PEPSGrid.evalVec_nil, mul_one]
      · intro b _ hne; exact absurd (DimVec.eq_onesIdx b) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    have htop : topRow.eval (σ 0) (DimVec.onesIdx (N + 2)) (DimVec.onesIdx (N + 2)) =
        ((Matrix.of fun (_ : Fin 1) r ↦
            if σ 0 0 = r then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) *ᵥ
          (ghzTopTail1 N).evalVec (σ 0 ∘ Fin.succ) (DimVec.onesIdx (N + 1))
            (DimVec.onesIdx (N + 1))) 0 := by
      rw [RowMPO.eval_eq, DimVec.onesIdx_succ]
      exact RowMPO.evalVec_cons _ (ghzTopTail1 N) (σ 0) 0 (DimVec.onesIdx (N + 1)) 0
        (DimVec.onesIdx (N + 1)) 0
    rw [hsum, htop]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    simp_rw [ghzTopTail1_evalVec N (σ 0 ∘ Fin.succ)]
    rw [Fin.sum_univ_two]
    unfold ghzAmplitude
    rcases fin2_eq_zero_or_one (σ 0 0) with h0 | h0
    · by_cases ht : ∀ j : Fin (N + 1), σ 0 j.succ = 0
      · have hall : ∀ (i : Fin 1) (j : Fin (N + 2)), σ i j = 0 := fun i j ↦ by
          rw [Fin.eq_zero i]; exact Fin.cases h0 ht j
        simp [h0, ht, hall]
      · have hnot0 : ¬∀ (i : Fin 1) (j : Fin (N + 2)), σ i j = 0 := fun h ↦ ht fun j ↦ h 0 j.succ
        have hnot1 : ¬∀ (i : Fin 1) (j : Fin (N + 2)), σ i j = 1 := fun h ↦ by
          have := h 0 0; rw [h0] at this; exact Fin.zero_ne_one this
        simp [h0, ht, hnot0, hnot1]
    · by_cases ht : ∀ j : Fin (N + 1), σ 0 j.succ = 1
      · have hall : ∀ (i : Fin 1) (j : Fin (N + 2)), σ i j = 1 := fun i j ↦ by
          rw [Fin.eq_zero i]; exact Fin.cases h0 ht j
        simp [h0, ht, hall]
      · have hnot0 : ¬∀ (i : Fin 1) (j : Fin (N + 2)), σ i j = 0 := fun h ↦ by
          have := h 0 0; rw [h0] at this; exact Fin.zero_ne_one this.symm
        have hnot1 : ¬∀ (i : Fin 1) (j : Fin (N + 2)), σ i j = 1 := fun h ↦ ht fun j ↦ h 0 j.succ
        simp [h0, ht, hnot0, hnot1]
  | m + 1, 0, σ => by
    let topRow : RowMPO 2 (DimVec.ones 1) (dimConst 2 1) 1 :=
      .cons (fun σ _ b ↦ Matrix.of fun _ _ ↦
        if σ = b then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) RowMPO.nil
    have h1 : (ghzIsoTNS (m + 1) 0).eval σ =
        ∑ b : BondIdx (dimConst 2 1),
          topRow.eval (σ 0) (DimVec.onesIdx 1) b *
            (ghzLowerGrid m 1).evalVec (σ ∘ Fin.succ) b :=
      (PEPSGrid.eval_eq _ _).trans
        (PEPSGrid.evalVec_cons topRow (ghzLowerGrid m 1) σ (DimVec.onesIdx 1))
    rw [h1]
    simp_rw [ghzLowerGrid_evalVec m 1 (σ ∘ Fin.succ), RowMPO.eval_eq]
    refine (sum_topRow_mul_bondProd_single
      (fun σ _ b ↦ Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦
        if σ = b then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0)
      (σ 0) (fun j u_j ↦ if ∀ i : Fin (m + 1), σ i.succ j = u_j then 1 else 0) 0).trans ?_
    simp only [Matrix.of_apply]
    rw [Fin.sum_univ_two]
    unfold ghzAmplitude
    rcases fin2_eq_zero_or_one (σ 0 0) with h0 | h0
    · by_cases ht : ∀ i : Fin (m + 1), σ i.succ 0 = 0
      · have hall : ∀ (i : Fin (m + 2)) (j : Fin 1), σ i j = 0 := fun i j ↦ by
          rw [Fin.eq_zero j]; exact Fin.cases h0 ht i
        simp [h0, ht, hall]
      · have hnot0 : ¬∀ (i : Fin (m + 2)) (j : Fin 1), σ i j = 0 := fun h ↦ ht fun i ↦ h i.succ 0
        have hnot1 : ¬∀ (i : Fin (m + 2)) (j : Fin 1), σ i j = 1 := fun h ↦ by
          have := h 0 0; rw [h0] at this; exact Fin.zero_ne_one this
        rw [ite_eq_right (not_or.mpr ⟨hnot0, hnot1⟩)]
        simp [h0, ht]
    · by_cases ht : ∀ i : Fin (m + 1), σ i.succ 0 = 1
      · have hall : ∀ (i : Fin (m + 2)) (j : Fin 1), σ i j = 1 := fun i j ↦ by
          rw [Fin.eq_zero j]; exact Fin.cases h0 ht i
        simp [h0, ht, hall]
      · have hnot0 : ¬∀ (i : Fin (m + 2)) (j : Fin 1), σ i j = 0 := fun h ↦ by
          have := h 0 0; rw [h0] at this; exact Fin.zero_ne_one this.symm
        have hnot1 : ¬∀ (i : Fin (m + 2)) (j : Fin 1), σ i j = 1 := fun h ↦ ht fun i ↦ h i.succ 0
        rw [ite_eq_right (not_or.mpr ⟨hnot0, hnot1⟩)]
        simp [h0, ht]
  | m + 1, N + 1, σ => by
    let topRow : RowMPO 2 (DimVec.ones (N + 2)) (dimConst 2 (N + 2)) 1 :=
      .cons (fun σ _ b ↦ Matrix.of fun _ r ↦
        if σ = b ∧ σ = r then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) (ghzTopTail2 N)
    have h1 : (ghzIsoTNS (m + 1) (N + 1)).eval σ =
        ∑ b : BondIdx (dimConst 2 (N + 2)),
          topRow.eval (σ 0) (DimVec.onesIdx (N + 2)) b *
            (ghzLowerGrid m (N + 2)).evalVec (σ ∘ Fin.succ) b :=
      (PEPSGrid.eval_eq _ _).trans
        (PEPSGrid.evalVec_cons topRow (ghzLowerGrid m (N + 2)) σ (DimVec.onesIdx (N + 2)))
    rw [h1]
    simp_rw [ghzLowerGrid_evalVec m (N + 2) (σ ∘ Fin.succ), RowMPO.eval_eq]
    refine (sum_topRow_mul_bondProd_cons (b := 2) (N := N + 1)
      (fun σ _ b ↦ Matrix.of fun (_ : Fin 1) r ↦
        if σ = b ∧ σ = r then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0)
      (ghzTopTail2 N) (σ 0)
      (fun j u_j ↦ if ∀ i : Fin (m + 1), σ i.succ j = u_j then 1 else 0) 0).trans ?_
    simp_rw [ghzTopTail2_sum_bondProd N (σ 0 ∘ Fin.succ)]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hprod_eq (c : Fin 2) :
        (∏ j : Fin (N + 1), if ∀ i : Fin (m + 1), σ i.succ j.succ = c then (1 : ℂ) else 0) =
          if ∀ (i : Fin (m + 1)) (j : Fin (N + 1)), σ i.succ j.succ = c then 1 else 0 := by
      by_cases h : ∀ (i : Fin (m + 1)) (j : Fin (N + 1)), σ i.succ j.succ = c
      · simp [h]
      · rw [ite_eq_right h]
        push Not at h
        obtain ⟨i₀, j₀, hij⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by
          rw [ite_eq_right (fun hall ↦ hij (hall i₀))])
    simp_rw [Function.comp_apply, hprod_eq]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    unfold ghzAmplitude
    rcases fin2_eq_zero_or_one (σ 0 0) with h0 | h0
    · by_cases hAll : ∀ (i : Fin (m + 2)) (j : Fin (N + 2)), σ i j = 0
      · have hcol0 : ∀ i : Fin (m + 1), σ i.succ 0 = 0 := fun i ↦ hAll i.succ 0
        have hrow0 : ∀ j : Fin (N + 1), σ 0 j.succ = 0 := fun j ↦ hAll 0 j.succ
        have hrest : ∀ (i : Fin (m + 1)) (j : Fin (N + 1)), σ i.succ j.succ = 0 :=
          fun i j ↦ hAll i.succ j.succ
        simp [h0, hcol0, hrow0, hrest, hAll]
      · have hnot1 : ¬∀ (i : Fin (m + 2)) (j : Fin (N + 2)), σ i j = 1 := fun h ↦ by
          have := h 0 0; rw [h0] at this; exact Fin.zero_ne_one this
        have hfail : ¬((∀ i : Fin (m + 1), σ i.succ 0 = 0) ∧
            (∀ j : Fin (N + 1), σ 0 j.succ = 0) ∧
            (∀ (i : Fin (m + 1)) (j : Fin (N + 1)), σ i.succ j.succ = 0)) := by
          rintro ⟨hc, hr, hre⟩
          exact hAll fun i j ↦
            Fin.cases (Fin.cases h0 hr j) (fun i' ↦ Fin.cases (hc i') (hre i') j) i
        by_cases hc : ∀ i : Fin (m + 1), σ i.succ 0 = 0 <;>
          by_cases hr : ∀ j : Fin (N + 1), σ 0 j.succ = 0 <;>
          by_cases hre : ∀ (i : Fin (m + 1)) (j : Fin (N + 1)), σ i.succ j.succ = 0
        · exact absurd ⟨hc, hr, hre⟩ hfail
        · simp [h0, hAll, hnot1, hc, hr, hre]
        · simp [h0, hAll, hnot1, hc, hr]
        · simp [h0, hAll, hnot1, hc, hr]
        · simp [h0, hAll, hnot1, hc, hr, hre]
        · simp [h0, hAll, hnot1, hc, hr, hre]
        · simp [h0, hAll, hnot1, hc, hr]
        · simp [h0, hAll, hnot1, hc, hr]
    · by_cases hAll : ∀ (i : Fin (m + 2)) (j : Fin (N + 2)), σ i j = 1
      · have hcol1 : ∀ i : Fin (m + 1), σ i.succ 0 = 1 := fun i ↦ hAll i.succ 0
        have hrow1 : ∀ j : Fin (N + 1), σ 0 j.succ = 1 := fun j ↦ hAll 0 j.succ
        have hrest : ∀ (i : Fin (m + 1)) (j : Fin (N + 1)), σ i.succ j.succ = 1 :=
          fun i j ↦ hAll i.succ j.succ
        simp [h0, hcol1, hrow1, hrest, hAll]
      · have hnot0 : ¬∀ (i : Fin (m + 2)) (j : Fin (N + 2)), σ i j = 0 := fun h ↦ by
          have := h 0 0; rw [h0] at this; exact Fin.zero_ne_one this.symm
        have hfail : ¬((∀ i : Fin (m + 1), σ i.succ 0 = 1) ∧
            (∀ j : Fin (N + 1), σ 0 j.succ = 1) ∧
            (∀ (i : Fin (m + 1)) (j : Fin (N + 1)), σ i.succ j.succ = 1)) := by
          rintro ⟨hc, hr, hre⟩
          exact hAll fun i j ↦
            Fin.cases (Fin.cases h0 hr j) (fun i' ↦ Fin.cases (hc i') (hre i') j) i
        by_cases hc : ∀ i : Fin (m + 1), σ i.succ 0 = 1 <;>
          by_cases hr : ∀ j : Fin (N + 1), σ 0 j.succ = 1 <;>
          by_cases hre : ∀ (i : Fin (m + 1)) (j : Fin (N + 1)), σ i.succ j.succ = 1
        · exact absurd ⟨hc, hr, hre⟩ hfail
        · simp [h0, hAll, hnot0, hc, hr, hre]
        · simp [h0, hAll, hnot0, hc, hr]
        · simp [h0, hAll, hnot0, hc, hr]
        · simp [h0, hAll, hnot0, hc, hr, hre]
        · simp [h0, hAll, hnot0, hc, hr, hre]
        · simp [h0, hAll, hnot0, hc, hr]
        · simp [h0, hAll, hnot0, hc, hr]

/-- The state vector of `ghzIsoTNS M N` equals `ghzState M N`. -/
theorem ghzIsoTNS_state_eq (M N : ℕ) : (ghzIsoTNS M N).state = ghzState M N := by
  ext σ
  rw [PEPSGrid.state_apply, ghzIsoTNS_eval]
  rfl

/-- `ghzIsoTNS M N` has unit Euclidean norm. -/
theorem ghzIsoTNS_norm (M N : ℕ) : ‖(ghzIsoTNS M N).state‖ = 1 := by
  rw [ghzIsoTNS_state_eq, ghzState_norm]

/-- **Section 4.2 GHZ benchmark (`main.tex`, line 721)**: exact Algorithm 4 sampling of
`ghzIsoTNS M N` yields zero KL divergence from the analytical GHZ Born distribution. -/
theorem ghzIsoTNS_sample_klDiv_eq_zero (M N : ℕ) :
    klDivReal ((ghzIsoTNS M N).isoSamplePMF (ghzIsoTNS_isIsoTNS M N) (ghzIsoTNS_norm M N))
      (Cslib.Quantum.measure (ghzState M N) (ghzState_norm M N)) = 0 := by
  have h := isoSamplePMF_klDiv_eq_zero (ghzIsoTNS M N) (ghzIsoTNS_isIsoTNS M N)
    (ghzIsoTNS_norm M N)
  have hmeas : Cslib.Quantum.measure (ghzIsoTNS M N).state (ghzIsoTNS_norm M N) =
      Cslib.Quantum.measure (ghzState M N) (ghzState_norm M N) := by
    congr 1; exact ghzIsoTNS_state_eq M N
  rwa [hmeas] at h

/-- **Section 4.3 GHZ top-$K$ benchmark (`main.tex`, line 743, Figure 5 left)**: for any `K ≥ 2`,
Algorithm 6 recovers the entire GHZ distribution with identically zero KL divergence. -/
theorem ghzIsoTNS_topK_klDiv_eq_zero (M N K : ℕ) (hK : 2 ≤ K) :
    have hCard :
        (Finset.univ.filter fun σ : Fin (M + 1) → Fin (N + 1) → Fin 2 ↦
          0 < (ghzIsoTNS M N).bornProb σ).card ≤ K := by
      have hcard_eq :
          (Finset.univ.filter fun σ : Fin (M + 1) → Fin (N + 1) → Fin 2 ↦
            0 < (ghzIsoTNS M N).bornProb σ).card = 2 := by
        simpa only [PEPSGrid.bornProb_eq, ghzIsoTNS_eval] using ghz_support_card M N
      omega
    klDivReal (topKResultPMF K (ghzIsoTNS M N) (ghzIsoTNS_isIsoTNS M N) (ghzIsoTNS_norm M N) hCard)
      (Cslib.Quantum.measure (ghzState M N) (ghzState_norm M N)) = 0 := by
  intro hCard
  have h := isoTopK_klDiv_eq_zero K (ghzIsoTNS M N) (ghzIsoTNS_isIsoTNS M N)
    (ghzIsoTNS_norm M N) hCard
  have hmeas : Cslib.Quantum.measure (ghzIsoTNS M N).state (ghzIsoTNS_norm M N) =
      Cslib.Quantum.measure (ghzState M N) (ghzState_norm M N) := by
    congr 1; exact ghzIsoTNS_state_eq M N
  rwa [hmeas] at h

/-- **Unconditional non-degenerate `2 × 2` GHZ 2D isoTNS witness**:
verifies joint satisfiability of `IsIsoTNS`, `maxBond ≤ 2`, unit norm, exact support size `2`,
and genuine quantum entanglement (non-product state). -/
theorem nondegenerate_2x2_ghz_witness :
    ∃ g : PEPS 2 2 2,
      g.IsIsoTNS ∧ g.maxBond ≤ 2 ∧ ‖g.state‖ = 1 ∧
      (g.eval (fun _ _ ↦ 0) * g.eval (fun _ _ ↦ 1) ≠
        g.eval (fun i _ ↦ if i = 0 then 0 else 1) * g.eval (fun i _ ↦ if i = 0 then 1 else 0)) := by
  refine ⟨ghzIsoTNS 1 1, ghzIsoTNS_isIsoTNS 1 1, ghzIsoTNS_maxBond_le_two 1 1,
    ghzIsoTNS_norm 1 1, ?_⟩
  rw [ghzIsoTNS_eval, ghzIsoTNS_eval, ghzIsoTNS_eval, ghzIsoTNS_eval]
  simp [ghzAmplitude]

end Papers.arxiv_2602_02245

end
