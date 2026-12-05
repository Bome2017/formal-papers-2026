module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Niederer, Christoph Hansknecht,
   Andreas Potschka, Ekaterina Kostina, "Constraint Qualifications and Gradient Flows for Block
   Vanishing Constraint Problems", arXiv:2609.20368, https://arxiv.org/abs/2609.20368. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20368.Defs
public import Mathlib.Data.Matrix.Mul

import PaperLib.Optimization.VariationalAnalysis.NormalCone
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Strong Stationarity under Guignard CQ, KKT Equivalence, and Matrix Farkas Lemma

Section 2.1 and Appendix A theorems from Niederer, Hansknecht, Potschka, and Kostina,
*Constraint Qualifications and Gradient Flows for Block Vanishing Constraint Problems*
(`arXiv:2609.20368`):

- **Appendix Lemma 15** (`vanishing: lem: Farkas`): matrix form of Farkas's lemma
  (`farkas_lemma_matrix`).
- **Theorem 2** (`vanishing: thm: kkt`): under Guignard CQ, every local minimum of `(MPBVC)` is
  strongly stationary (`BlockVanishingProgram.exists_isStronglyStationary_of_isLocalMinOn_hasGCQ`).
- **Theorem 3** (`vanishing: thm: equivalence of KKT points`): equivalence between classical KKT
  stationarity of `P.toNonlinearProgram` and strong stationarity of `(MPBVC)`
  (`BlockVanishingProgram.exists_isKKTPoint_iff_exists_isStronglyStationary`,
  `BlockVanishingProgram.exists_isKKTPoint_and_isStronglyStationary_of_isLocalMinOn_hasGCQ`).
-/

public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace NNReal Matrix

namespace Papers.arxiv_2609_20368

/-! ### 1. Appendix Lemma 15: Matrix Form of Farkas's Lemma (`vanishing: lem: Farkas`) -/

/-- **Appendix Lemma 15** (`vanishing: lem: Farkas`): for `B : Matrix (Fin m) (Fin n) ℝ` and
`c : Fin n → ℝ`, there exists `ξ ≥ 0` with `Bᵀ *ᵥ ξ = c` if and only if `0 ≤ c ⬝ᵥ d` for every
`d` satisfying `∀ i, 0 ≤ (B *ᵥ d) i`. -/
theorem farkas_lemma_matrix {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) :
    (∃ ξ : Fin m → ℝ, (∀ i, 0 ≤ ξ i) ∧ Bᵀ *ᵥ ξ = c) ↔
      ∀ d : Fin n → ℝ, (∀ i, 0 ≤ (B *ᵥ d) i) → 0 ≤ c ⬝ᵥ d := by
  constructor
  · rintro ⟨ξ, hξ, rfl⟩ d hd
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hξ i) (hd i)
  · intro h
    let f : Fin m → StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
      fun i ↦ InnerProductSpace.toDual ℝ _ (WithLp.toLp 2 (B i))
    let g : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
      InnerProductSpace.toDual ℝ _ (WithLp.toLp 2 c)
    have hf_apply : ∀ (i : Fin m) (d : EuclideanSpace ℝ (Fin n)),
        f i d = (B *ᵥ d.ofLp) i := fun i d ↦ by
      simp only [f, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hg_apply : ∀ d : EuclideanSpace ℝ (Fin n), g d = c ⬝ᵥ d.ofLp := fun d ↦ by
      simp only [g, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    obtain ⟨ξ, hξ, hsum⟩ := Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg f g
      fun d hd ↦ by
        rw [hg_apply]
        exact h d.ofLp fun i ↦ by simpa [hf_apply] using hd i
    refine ⟨ξ, hξ, ?_⟩
    ext j
    let ej : Fin n → ℝ := Pi.single j (1 : ℝ)
    have heval := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦
      L (WithLp.toLp 2 ej)) hsum
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, hf_apply, hg_apply,
      Matrix.mulVec, dotProduct] at heval
    have hrhs : ∑ x : Fin n, c x * ej x = c j := by
      simp [ej, Pi.single_apply]
    have hlhs : ∀ i : Fin m, ∑ x : Fin n, B i x * ej x = B i j := fun i ↦ by
      simp [ej, Pi.single_apply]
    simp only [hrhs, hlhs] at heval
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using heval

/-! ### 2. Theorems 2 & 3: Strong Stationarity under GCQ and KKT Equivalence -/

namespace BlockVanishingProgram

section FarkasHelpers

variable {E ιEq ιIneq ιH ιG : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev MPBVCActiveIdx (ιEq ιIneq ιH ιG : Type*) :=
  (ιEq ⊕ ιEq) ⊕ ιIneq ⊕ ιH ⊕ (ιH ⊕ ιH) ⊕ (ιH × ιG)

private noncomputable def mpbvcActiveDuals (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    [DecidablePred (· ∈ P.activeIneqSet x)]
    [DecidablePred (· ∈ P.indexSet00H x ∪ P.indexSet0PosH x)]
    [DecidablePred (· ∈ P.indexSet0NegH x)]
    [DecidablePred (· ∈ P.indexSetPos0 x)] :
    MPBVCActiveIdx ιEq ιIneq ιH ιG → StrongDual ℝ E
  | Sum.inl (Sum.inl k) => fderiv ℝ (P.eqCon k) x
  | Sum.inl (Sum.inr k) => -fderiv ℝ (P.eqCon k) x
  | Sum.inr (Sum.inl l) => if l ∈ P.activeIneqSet x then fderiv ℝ (P.ineqCon l) x else 0
  | Sum.inr (Sum.inr (Sum.inl i)) =>
      if i ∈ P.indexSet00H x ∪ P.indexSet0PosH x then fderiv ℝ (P.controlCon i) x else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl i)))) =>
      if i ∈ P.indexSet0NegH x then fderiv ℝ (P.controlCon i) x else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr i)))) =>
      if i ∈ P.indexSet0NegH x then -fderiv ℝ (P.controlCon i) x else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) =>
      if p ∈ P.indexSetPos0 x then fderiv ℝ (P.vanishCon p.1 p.2) x else 0

private lemma forall_mpbvcActiveDuals_nonneg_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG)
    (x d : E)
    [DecidablePred (· ∈ P.activeIneqSet x)]
    [DecidablePred (· ∈ P.indexSet00H x ∪ P.indexSet0PosH x)]
    [DecidablePred (· ∈ P.indexSet0NegH x)]
    [DecidablePred (· ∈ P.indexSetPos0 x)] :
    (∀ a : MPBVCActiveIdx ιEq ιIneq ιH ιG, 0 ≤ mpbvcActiveDuals P x a d) ↔
      d ∈ P.mpbvcLinearizedCone x := by
  rw [P.mem_mpbvcLinearizedCone_iff]
  constructor
  · intro ha
    refine ⟨fun k ↦ ?_, fun l hl ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun p hp ↦ ?_⟩
    · have h1 := ha (Sum.inl (Sum.inl k))
      have h2 := ha (Sum.inl (Sum.inr k))
      dsimp only [mpbvcActiveDuals] at h1 h2
      change 0 ≤ -(fderiv ℝ (P.eqCon k) x d) at h2
      linarith
    · simpa [mpbvcActiveDuals, hl] using ha (Sum.inr (Sum.inl l))
    · have h1 := ha (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl i)))))
      have h2 := ha (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr i)))))
      simp only [mpbvcActiveDuals, hi, ↓reduceIte, neg_apply] at h1 h2
      linarith
    · simpa [mpbvcActiveDuals, hi] using ha (Sum.inr (Sum.inr (Sum.inl i)))
    · simpa [mpbvcActiveDuals, hp] using ha (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))
  · rintro ⟨hEq, hIneq, h0Neg, h00p, hPos0⟩ a
    rcases a with (k | k) | l | i | (i | i) | p <;> dsimp only [mpbvcActiveDuals]
    · rw [hEq k]
    · change 0 ≤ -(fderiv ℝ (P.eqCon k) x d); rw [hEq k, neg_zero]
    · split_ifs with h <;> [exact hIneq l h; rfl]
    · split_ifs with h <;> [exact h00p i h; rfl]
    · split_ifs with h <;> [rw [h0Neg i h]; rfl]
    · split_ifs with h
      · change 0 ≤ -(fderiv ℝ (P.controlCon i) x d); rw [h0Neg i h, neg_zero]
      · rfl
    · split_ifs with h <;> [exact hPos0 p h; rfl]

end FarkasHelpers

section Theorems

variable {E ιEq ιIneq ιH ιG : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [Fintype ιEq] [Fintype ιIneq] [Fintype ιH] [Fintype ιG]

/-- **Theorem 2** (`vanishing: thm: kkt`): if `x` is a local minimum of `(MPBVC)` where Guignard
CQ (`P.HasGCQ x`) holds, the objective is differentiable at `x`, and `ιG` is nonempty, then there
exist strong-stationarity multipliers `(μEq, μIneq, μG, μH)`. -/
theorem exists_isStronglyStationary_of_isLocalMinOn_hasGCQ [Nonempty ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E}
    (hgcq : P.HasGCQ x) (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hObj : DifferentiableAt ℝ P.obj x) :
    ∃ (μEq : ιEq → ℝ) (μIneq : ιIneq → ℝ) (μG : ιH → ιG → ℝ) (μH : ιH → ℝ),
      P.IsStronglyStationary x μEq μIneq μG μH := by
  classical
  rcases (P.hasGCQ_iff x).1 hgcq with ⟨hx_feas, hpol_eq⟩
  have hnonneg : ∀ d ∈ P.mpbvcLinearizedCone x, 0 ≤ fderiv ℝ P.obj x d := by
    intro d hd
    have hpol_tan : -(∇ P.obj x) ∈ Optimization.polarCone (tangentConeAt ℝ≥0 P.feasibleSet x) := by
      rw [Optimization.mem_polarCone_iff]
      intro w hw
      have hnorm := VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
        ((P.mem_feasibleSet_iff).2 hx_feas) hmin hObj.hasFDerivAt
      have hw_le :=
        VariationalAnalysis.apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt hnorm hw
      have hid : ⟪-(∇ P.obj x), w⟫_ℝ = (-(fderiv ℝ P.obj x)) w := by
        rw [inner_neg_left, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]; simp
      rwa [hid]
    have hpol_lin : -(∇ P.obj x) ∈ Optimization.polarCone (P.mpbvcLinearizedCone x) := by
      rwa [← hpol_eq]
    have hd_le := (Optimization.mem_polarCone_iff.1 hpol_lin) d hd
    have hid : ⟪-(∇ P.obj x), d⟫_ℝ = -(fderiv ℝ P.obj x d) := by
      rw [inner_neg_left, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]; simp
    rw [hid] at hd_le
    linarith
  obtain ⟨c, hc, hcsum⟩ := Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg
    (mpbvcActiveDuals P x) (fderiv ℝ P.obj x) fun d hd ↦
      hnonneg d ((forall_mpbvcActiveDuals_nonneg_iff P x d).1 hd)
  let μEq : ιEq → ℝ := fun k ↦ c (Sum.inl (Sum.inl k)) - c (Sum.inl (Sum.inr k))
  let μIneq : ιIneq → ℝ := fun l ↦ if l ∈ P.activeIneqSet x then c (Sum.inr (Sum.inl l)) else 0
  let μH : ιH → ℝ := fun i ↦
    (if i ∈ P.indexSet00H x ∪ P.indexSet0PosH x then c (Sum.inr (Sum.inr (Sum.inl i))) else 0) +
    (if i ∈ P.indexSet0NegH x then
      c (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl i))))) -
        c (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr i))))) else 0)
  let μG : ιH → ιG → ℝ := fun i j ↦
    if (i, j) ∈ P.indexSetPos0 x then c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j))))) else 0
  refine ⟨μEq, μIneq, μG, μH, (P.isStronglyStationary_iff x μEq μIneq μG μH).2 ⟨hx_feas, ?_, ?_⟩⟩
  · rw [hasStrongStationarySigns_iff]
    refine ⟨fun l ↦ ?_, fun l ↦ ?_, fun i hi ↦ ?_, fun i hi hnotneg ↦ ?_,
      fun i j hp ↦ ?_, fun i j hnp ↦ ?_⟩
    · dsimp only [μIneq]; split_ifs <;> [exact hc _; exact le_rfl]
    · dsimp only [μIneq]; split_ifs with hl
      · rw [(P.mem_activeIneqSet_iff).1 hl, mul_zero]
      · exact zero_mul _
    · have hpos : 0 < P.controlCon i x := (P.controlCon_pos_iff_mem_posH hx_feas).2 hi
      have h1 : i ∉ P.indexSet00H x ∪ P.indexSet0PosH x := by
        rintro (h00 | h0p)
        · rcases (P.mem_indexSet00H_iff).1 h00 with ⟨_, h0, _⟩; linarith
        · rcases (P.mem_indexSet0PosH_iff).1 h0p with ⟨_, h0, _⟩; linarith
      have h2 : i ∉ P.indexSet0NegH x := fun h0n ↦ by
        rcases (P.mem_indexSet0NegH_iff).1 h0n with ⟨_, h0, _⟩; linarith
      simp only [μH, h1, h2, ↓reduceIte, add_zero]
    · simp only [μH, hnotneg, ↓reduceIte, add_zero]
      split_ifs <;> [exact hc _; exact le_rfl]
    · simp only [μG, hp, ↓reduceIte]; exact hc _
    · simp only [μG, hnp, ↓reduceIte]
  · have hEq : (∑ k : ιEq, μEq k • fderiv ℝ (P.eqCon k) x) =
        ∑ k : ιEq, (c (Sum.inl (Sum.inl k)) • mpbvcActiveDuals P x (Sum.inl (Sum.inl k)) +
          c (Sum.inl (Sum.inr k)) • mpbvcActiveDuals P x (Sum.inl (Sum.inr k))) :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [μEq, mpbvcActiveDuals]; rw [sub_smul, smul_neg, sub_eq_add_neg]
    have hIneq : (∑ l : ιIneq, μIneq l • fderiv ℝ (P.ineqCon l) x) =
        ∑ l : ιIneq, c (Sum.inr (Sum.inl l)) • mpbvcActiveDuals P x (Sum.inr (Sum.inl l)) :=
      Finset.sum_congr rfl fun l _ ↦ by
        dsimp only [μIneq, mpbvcActiveDuals]; split_ifs <;> simp
    have hH : (∑ i : ιH, μH i • fderiv ℝ (P.controlCon i) x) =
        ∑ i : ιH, (c (Sum.inr (Sum.inr (Sum.inl i))) •
          mpbvcActiveDuals P x (Sum.inr (Sum.inr (Sum.inl i))) +
        (c (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl i))))) •
          mpbvcActiveDuals P x (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl i))))) +
        c (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr i))))) •
          mpbvcActiveDuals P x (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr i))))))) :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [μH, mpbvcActiveDuals]
        rw [add_smul]
        congr 1
        · split_ifs <;> simp
        · by_cases hneg : i ∈ P.indexSet0NegH x
          · simp only [hneg, ↓reduceIte]
            rw [sub_smul, smul_neg, sub_eq_add_neg]
          · simp only [hneg, ↓reduceIte, zero_smul, smul_zero, add_zero]
    have hG : (∑ p : ιH × ιG, μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) =
        ∑ p : ιH × ιG, c (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))) •
          mpbvcActiveDuals P x (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))) :=
      Finset.sum_congr rfl fun p _ ↦ by
        dsimp only [μG, mpbvcActiveDuals]; split_ifs <;> simp
    have hsplit : (∑ k, μEq k • fderiv ℝ (P.eqCon k) x) +
        (∑ l, μIneq l • fderiv ℝ (P.ineqCon l) x) +
        (∑ p : ιH × ιG, μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
        (∑ i, μH i • fderiv ℝ (P.controlCon i) x) = fderiv ℝ P.obj x := by
      rw [← hcsum, hEq, hIneq, hH, hG]
      simp only [Finset.sum_add_distrib, Fintype.sum_sum_type]
      abel
    rw [← hsplit]; abel

omit [CompleteSpace E] in
/-- **Theorem 3** (`vanishing: thm: equivalence of KKT points`): at any point `x` where
controlling and vanishing constraints are differentiable and `ιG` is nonempty, classical KKT
stationarity of `P.toNonlinearProgram` is equivalent to strong stationarity of `P`. -/
theorem exists_isKKTPoint_iff_exists_isStronglyStationary [Nonempty ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E}
    (hH : ∀ i, DifferentiableAt ℝ (P.controlCon i) x)
    (hG : ∀ i j, DifferentiableAt ℝ (P.vanishCon i j) x) :
    (∃ μ lam, P.toNonlinearProgram.IsKKTPoint x μ lam) ↔
      (∃ μEq μIneq μG μH, P.IsStronglyStationary x μEq μIneq μG μH) := by
  classical
  have hprod : ∀ p : ιH × ιG,
      fderiv ℝ (fun y ↦ P.vanishCon p.1 p.2 y * P.controlCon p.1 y) x =
        P.vanishCon p.1 p.2 x • fderiv ℝ (P.controlCon p.1) x +
          P.controlCon p.1 x • fderiv ℝ (P.vanishCon p.1 p.2) x := fun p ↦
    ((hG p.1 p.2).hasFDerivAt.fun_mul (hH p.1).hasFDerivAt).fderiv
  constructor
  · rintro ⟨μ, lam, hkkt⟩
    rw [Optimization.NonlinearProgram.isKKTPoint_iff, toNonlinearProgram_isFeasible_iff] at hkkt
    rcases hkkt with ⟨hx, hlam_nn, hlam_comp, hstat⟩
    let μIneq : ιIneq → ℝ := fun l ↦ lam (Sum.inl l)
    let μH : ιH → ℝ := fun i ↦
      lam (Sum.inr (Sum.inl i)) + ∑ j : ιG, lam (Sum.inr (Sum.inr (i, j))) * P.vanishCon i j x
    let μG : ιH → ιG → ℝ := fun i j ↦ lam (Sum.inr (Sum.inr (i, j))) * P.controlCon i x
    refine ⟨μ, μIneq, μG, μH, (P.isStronglyStationary_iff x μ μIneq μG μH).2 ⟨hx, ?_, ?_⟩⟩
    · rw [hasStrongStationarySigns_iff]
      refine ⟨fun l ↦ hlam_nn (Sum.inl l), fun l ↦ by
          simpa only [toNonlinearProgram_ineqCon_inl] using hlam_comp (Sum.inl l),
        fun i hi ↦ ?_, fun i hi hnotneg ↦ ?_, fun i j hp ↦ ?_, fun i j hnp ↦ ?_⟩
      · have hHpos : 0 < P.controlCon i x := (P.controlCon_pos_iff_mem_posH hx).2 hi
        have hlamH0 : lam (Sum.inr (Sum.inl i)) = 0 := by
          have hc := hlam_comp (Sum.inr (Sum.inl i))
          simp only [toNonlinearProgram_ineqCon_inr_inl] at hc
          exact (mul_eq_zero.1 hc).resolve_right hHpos.ne'
        have hsum0 : ∑ j : ιG, lam (Sum.inr (Sum.inr (i, j))) * P.vanishCon i j x = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            have hc := hlam_comp (Sum.inr (Sum.inr (i, j)))
            simp only [toNonlinearProgram_ineqCon_inr_inr] at hc
            rw [← mul_assoc] at hc
            exact (mul_eq_zero.1 hc).resolve_right hHpos.ne'
        simp [μH, hlamH0, hsum0]
      · have hH0 : P.controlCon i x = 0 := (P.mem_indexSet0H_iff_eq_zero).1 hi
        have hGnn : ∀ j : ιG, 0 ≤ P.vanishCon i j x := fun j ↦ by
          by_contra! hlt
          exact hnotneg ((P.mem_indexSet0NegH_iff).2 ⟨j, hH0, hlt⟩)
        exact add_nonneg (hlam_nn (Sum.inr (Sum.inl i)))
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam_nn (Sum.inr (Sum.inr (i, j)))) (hGnn j))
      · exact mul_nonneg (hlam_nn (Sum.inr (Sum.inr (i, j)))) ((P.mem_indexSetPos0_iff).1 hp).1.le
      · dsimp only [μG]
        rcases eq_or_lt_of_le (((P.isFeasible_iff x).1 hx).2.2.1 i) with hH0 | hHpos
        · rw [← hH0, mul_zero]
        · have hGne : P.vanishCon i j x ≠ 0 := fun hG0 ↦
            hnp ((P.mem_indexSetPos0_iff).2 ⟨hHpos, hG0⟩)
          have hc := hlam_comp (Sum.inr (Sum.inr (i, j)))
          simp only [toNonlinearProgram_ineqCon_inr_inr] at hc
          have hlam0 : lam (Sum.inr (Sum.inr (i, j))) = 0 :=
            (mul_eq_zero.1 hc).resolve_right (mul_ne_zero hGne hHpos.ne')
          rw [hlam0, zero_mul]
    · have hsum_lam : (∑ s : ιIneq ⊕ ιH ⊕ (ιH × ιG),
          lam s • fderiv ℝ (P.toNonlinearProgram.ineqCon s) x) =
          (∑ l : ιIneq, μIneq l • fderiv ℝ (P.ineqCon l) x) +
            (∑ p : ιH × ιG, μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
            (∑ i : ιH, μH i • fderiv ℝ (P.controlCon i) x) := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [toNonlinearProgram_ineqCon_inl, toNonlinearProgram_ineqCon_inr_inl,
          toNonlinearProgram_ineqCon_inr_inr, hprod, smul_add, smul_smul, Finset.sum_add_distrib]
        have hHsum : (∑ i : ιH, μH i • fderiv ℝ (P.controlCon i) x) =
            (∑ i : ιH, lam (Sum.inr (Sum.inl i)) • fderiv ℝ (P.controlCon i) x) +
            (∑ p : ιH × ιG,
              (lam (Sum.inr (Sum.inr p)) * P.vanishCon p.1 p.2 x) •
                fderiv ℝ (P.controlCon p.1) x) := by
          simp only [μH, add_smul, Finset.sum_add_distrib, Finset.sum_smul]
          rw [Fintype.sum_prod_type]
        rw [hHsum]; abel
      rw [toNonlinearProgram_obj, toNonlinearProgram_eqCon, hsum_lam] at hstat
      rw [← hstat]; abel
  · rintro ⟨μEq, μIneq, μG, μH, hss⟩
    rcases (P.isStronglyStationary_iff x μEq μIneq μG μH).1 hss with ⟨hx, hsigns, hstat⟩
    rw [hasStrongStationarySigns_iff] at hsigns
    rcases hsigns with ⟨hIneq_nn, hIneq_comp, hH_pos0, hH_nn, hG_nn, hG_zero⟩
    let jNeg : ∀ i : ιH, i ∈ P.indexSet0NegH x → ιG :=
      fun i h ↦ ((P.mem_indexSet0NegH_iff).1 h).choose
    have hjNeg_spec : ∀ (i : ιH) (h : i ∈ P.indexSet0NegH x),
        P.controlCon i x = 0 ∧ P.vanishCon i (jNeg i h) x < 0 :=
      fun i h ↦ ((P.mem_indexSet0NegH_iff).1 h).choose_spec
    let lamGH : ιH → ιG → ℝ := fun i j ↦
      if (i, j) ∈ P.indexSetPos0 x then μG i j / P.controlCon i x
      else if h : i ∈ P.indexSet0NegH x then
        if j = jNeg i h then max 0 (μH i / P.vanishCon i j x) else 0
      else 0
    let lamH : ιH → ℝ := fun i ↦ μH i - ∑ j : ιG, lamGH i j * P.vanishCon i j x
    let lam : ιIneq ⊕ ιH ⊕ (ιH × ιG) → ℝ :=
      Sum.elim μIneq (Sum.elim lamH (fun p ↦ lamGH p.1 p.2))
    have hlamGH_nn : ∀ i j, 0 ≤ lamGH i j := fun i j ↦ by
      dsimp only [lamGH]
      split_ifs with hp hneg
      · exact div_nonneg (hG_nn i j hp) ((P.mem_indexSetPos0_iff).1 hp).1.le
      · exact le_max_left _ _
      · exact le_rfl
      · exact le_rfl
    have hlamGH_mul_H : ∀ i j, lamGH i j * P.controlCon i x = μG i j := fun i j ↦ by
      dsimp only [lamGH]
      split_ifs with hp hneg
      · exact div_mul_cancel₀ _ ((P.mem_indexSetPos0_iff).1 hp).1.ne'
      · rw [(hjNeg_spec i hneg).1, mul_zero, hG_zero i j hp]
      · rw [zero_mul, hG_zero i j hp]
      · rw [zero_mul, hG_zero i j hp]
    refine ⟨μEq, lam, ?_⟩
    rw [Optimization.NonlinearProgram.isKKTPoint_iff, toNonlinearProgram_isFeasible_iff]
    refine ⟨hx, fun s ↦ ?_, fun s ↦ ?_, ?_⟩
    · rcases s with l | i | p
      · exact hIneq_nn l
      · dsimp only [lam, Sum.elim_inr, Sum.elim_inl, lamH]
        rcases eq_or_lt_of_le (((P.isFeasible_iff x).1 hx).2.2.1 i) with hH0 | hHpos
        · by_cases hneg : i ∈ P.indexSet0NegH x
          · have hj0_neg : P.vanishCon i (jNeg i hneg) x < 0 := (hjNeg_spec i hneg).2
            have hsum_eq : ∑ j : ιG, lamGH i j * P.vanishCon i j x =
                max 0 (μH i / P.vanishCon i (jNeg i hneg) x) * P.vanishCon i (jNeg i hneg) x := by
              rw [Finset.sum_eq_single (jNeg i hneg)]
              · have hnotp : (i, jNeg i hneg) ∉ P.indexSetPos0 x := fun hp ↦ by
                  linarith [((P.mem_indexSetPos0_iff).1 hp).1]
                simp only [lamGH, hnotp, hneg, ↓reduceIte, ↓reduceDIte]
              · intro j _ hjne
                have hnotp : (i, j) ∉ P.indexSetPos0 x := fun hp ↦ by
                  linarith [((P.mem_indexSetPos0_iff).1 hp).1]
                simp only [lamGH, hnotp, hneg, hjne, ↓reduceIte, ↓reduceDIte, zero_mul]
              · intro habs; exact absurd (Finset.mem_univ _) habs
            rw [hsum_eq]
            have hle : μH i / P.vanishCon i (jNeg i hneg) x ≤
                max 0 (μH i / P.vanishCon i (jNeg i hneg) x) := le_max_right _ _
            have hmul :
                max 0 (μH i / P.vanishCon i (jNeg i hneg) x) * P.vanishCon i (jNeg i hneg) x ≤
                (μH i / P.vanishCon i (jNeg i hneg) x) * P.vanishCon i (jNeg i hneg) x :=
              mul_le_mul_of_nonpos_right hle hj0_neg.le
            rw [div_mul_cancel₀ _ hj0_neg.ne] at hmul
            linarith
          · have hsum0 : ∑ j : ιG, lamGH i j * P.vanishCon i j x = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by
                have hnotp : (i, j) ∉ P.indexSetPos0 x := fun hp ↦ by
                  linarith [((P.mem_indexSetPos0_iff).1 hp).1]
                simp only [lamGH, hnotp, hneg, ↓reduceIte, ↓reduceDIte, zero_mul]
            rw [hsum0, sub_zero]
            exact hH_nn i ((P.mem_indexSet0H_iff_eq_zero).2 hH0.symm) hneg
        · have hμH0 : μH i = 0 := hH_pos0 i ((P.controlCon_pos_iff_mem_posH hx).1 hHpos)
          have hsum0 : ∑ j : ιG, lamGH i j * P.vanishCon i j x = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              dsimp only [lamGH]
              split_ifs with hp hneg
              · rw [((P.mem_indexSetPos0_iff).1 hp).2, mul_zero]
              · exfalso; linarith [(hjNeg_spec i hneg).1]
              · exact zero_mul _
              · exact zero_mul _
          rw [hμH0, hsum0, sub_zero]
      · exact hlamGH_nn p.1 p.2
    · rcases s with l | i | p
      · simpa only [lam, Sum.elim_inl, toNonlinearProgram_ineqCon_inl] using hIneq_comp l
      · simp only [lam, Sum.elim_inr, Sum.elim_inl, toNonlinearProgram_ineqCon_inr_inl, lamH]
        rcases eq_or_lt_of_le (((P.isFeasible_iff x).1 hx).2.2.1 i) with hH0 | hHpos
        · rw [← hH0, mul_zero]
        · have hμH0 : μH i = 0 := hH_pos0 i ((P.controlCon_pos_iff_mem_posH hx).1 hHpos)
          have hsum0 : ∑ j : ιG, lamGH i j * P.vanishCon i j x = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              dsimp only [lamGH]
              split_ifs with hp hneg
              · rw [((P.mem_indexSetPos0_iff).1 hp).2, mul_zero]
              · exfalso; linarith [(hjNeg_spec i hneg).1]
              · exact zero_mul _
              · exact zero_mul _
          rw [hμH0, hsum0, sub_self, zero_mul]
      · simp only [lam, Sum.elim_inr, toNonlinearProgram_ineqCon_inr_inr]
        rw [← mul_assoc, mul_comm (lamGH p.1 p.2) (P.vanishCon p.1 p.2 x), mul_assoc,
          hlamGH_mul_H p.1 p.2]
        by_cases hp : p ∈ P.indexSetPos0 x
        · rw [((P.mem_indexSetPos0_iff).1 hp).2, zero_mul]
        · rw [hG_zero p.1 p.2 hp, mul_zero]
    · have hsum_lam : (∑ s : ιIneq ⊕ ιH ⊕ (ιH × ιG),
          lam s • fderiv ℝ (P.toNonlinearProgram.ineqCon s) x) =
          (∑ l : ιIneq, μIneq l • fderiv ℝ (P.ineqCon l) x) +
            (∑ p : ιH × ιG, μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
            (∑ i : ιH, μH i • fderiv ℝ (P.controlCon i) x) := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [lam, Sum.elim_inl, Sum.elim_inr, toNonlinearProgram_ineqCon_inl,
          toNonlinearProgram_ineqCon_inr_inl, toNonlinearProgram_ineqCon_inr_inr, hprod, smul_add,
          smul_smul, Finset.sum_add_distrib, hlamGH_mul_H]
        have hHsum : (∑ i : ιH, lamH i • fderiv ℝ (P.controlCon i) x) +
            (∑ p : ιH × ιG,
              (lamGH p.1 p.2 * P.vanishCon p.1 p.2 x) • fderiv ℝ (P.controlCon p.1) x) =
            ∑ i : ιH, μH i • fderiv ℝ (P.controlCon i) x := by
          rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [lamH, sub_smul, Finset.sum_smul, sub_add_cancel]
        rw [← hHsum]; abel
      rw [toNonlinearProgram_obj, toNonlinearProgram_eqCon, hsum_lam]
      rw [← hstat]; abel

/-- Combined consequence of Theorems 2 and 3: at a local minimum `x` of `(MPBVC)` satisfying
Guignard CQ with differentiable objective, controlling, and vanishing constraints, `x` is both a
classical KKT point of `P.toNonlinearProgram` and a strongly stationary point of `P`. -/
theorem exists_isKKTPoint_and_isStronglyStationary_of_isLocalMinOn_hasGCQ [Nonempty ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E}
    (hgcq : P.HasGCQ x) (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hObj : DifferentiableAt ℝ P.obj x)
    (hH : ∀ i, DifferentiableAt ℝ (P.controlCon i) x)
    (hG : ∀ i j, DifferentiableAt ℝ (P.vanishCon i j) x) :
    (∃ μ lam, P.toNonlinearProgram.IsKKTPoint x μ lam) ∧
      (∃ μEq μIneq μG μH, P.IsStronglyStationary x μEq μIneq μG μH) := by
  have hss := P.exists_isStronglyStationary_of_isLocalMinOn_hasGCQ hgcq hmin hObj
  exact ⟨(P.exists_isKKTPoint_iff_exists_isStronglyStationary hH hG).2 hss, hss⟩

end Theorems

end BlockVanishingProgram

end Papers.arxiv_2609_20368
