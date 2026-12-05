module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Harold Nieuwboer, Akshay
   Ramachandran, Michael Walter, "Robustness of Hidden-Variable Theories and Matrix Scaling",
   arXiv:2609.14519 (v1), https://arxiv.org/abs/2609.14519v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14519.MatrixScaling
public import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Counterexample to Robustness of Schrödinger's Hidden-Variable Theory

Formalizes the Section 3 matrix-scaling instability construction, its unitary quantum lift, the
strictly positive-marginal perturbation, and the unconditional Section 1 no-go results for
Schrödinger's hidden-variable theory from Malavolta, Nieuwboer, Ramachandran, and Walter,
*Robustness of Hidden-Variable Theories and Matrix Scaling* (`arXiv:2609.14519v1`).

## Main declarations

- `Papers.arxiv_2609_14519.counterexampleMat`,
  `Papers.arxiv_2609_14519.counterexampleScaling`,
  `Papers.arxiv_2609_14519.unique_doublyStochastic_scaling_counterexampleMat`,
  `Papers.arxiv_2609_14519.counterexampleMat_scaling_instability`
- `Papers.arxiv_2609_14519.liftedUnitaryReal`,
  `Papers.arxiv_2609_14519.liftedUnitaryReal_mem_orthogonalGroup`,
  `Papers.arxiv_2609_14519.liftedUnitary`, `Papers.arxiv_2609_14519.liftedState`,
  `Papers.arxiv_2609_14519.liftedJointTarget`, `Papers.arxiv_2609_14519.schrodingerJoint_lifted`
- `Papers.arxiv_2609_14519.schrodingerJoint_instability`,
  `Papers.arxiv_2609_14519.exists_pos_bornMarginal_schrodingerJoint_instability`
- `Papers.arxiv_2609_14519.not_isBlockRobust_of_jointDist_eq_pos_bornMarginal`,
  `Papers.arxiv_2609_14519.not_isRobust_of_jointDist_eq_pos_bornMarginal`,
  `Papers.arxiv_2609_14519.not_isBlockRobust_schrodingerTheory`,
  `Papers.arxiv_2609_14519.not_isRobust_schrodingerTheory`,
  `Papers.arxiv_2609_14519.not_isBlockRobust_schrodingerHiddenVariableTheory`,
  `Papers.arxiv_2609_14519.not_isRobust_schrodingerHiddenVariableTheory`

## Source correspondence

- `draft.tex` (`arXiv:2609.14519v1`):
  - `\label{sec:counterexample}`, `\label{lem:scale}`: `counterexampleMat`,
    `counterexampleScaling`, `counterexampleScaling_mem_doublyStochastic`,
    `counterexampleScaling_eq_zero_iff`, `exists_isDiagonalScaling_counterexampleScaling`,
    `unique_doublyStochastic_scaling_counterexampleMat`, `counterexampleMat_scaling_instability`
  - `\label{eq:Pdelta}`, `\label{thm:instability}`: `liftedUnitaryReal`,
    `liftedUnitaryReal_mem_orthogonalGroup`, `liftedUnitary`, `liftedStateVec`, `liftedState`,
    `liftedJointTarget`, `liftedUnitary_mem_unitaryGroup`, `liftedState_isDensityMatrix`,
    `bornMarginal_liftedState`, `liftedUnitary_conj_liftedState`, `schrodingerJoint_lifted`,
    `schrodingerJoint_instability`, `exists_pos_bornMarginal_schrodingerJoint_instability`
  - `\label{thm:no go}`: `not_isBlockRobust_of_jointDist_eq_pos_bornMarginal`,
    `not_isRobust_of_jointDist_eq_pos_bornMarginal`, `not_isBlockRobust_schrodingerTheory`,
    `not_isRobust_schrodingerTheory`, `not_isBlockRobust_of_trans_eq_schrodingerTheory`,
    `not_isRobust_of_trans_eq_schrodingerTheory`,
    `not_isBlockRobust_schrodingerHiddenVariableTheory`,
    `not_isRobust_schrodingerHiddenVariableTheory`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_14519

open Finset Matrix Filter
open scoped BigOperators Topology ComplexOrder

/-! ### Counterexample matrix $M_\delta$ and unique doubly stochastic scaling -/

section CounterexampleMatrix

/-- Sparse $n \times n$ nonnegative matrix $M_\delta$ with $1$ on the diagonal and superdiagonal and
$\delta$ in entry $(n - 1, 0)$. -/
def counterexampleMat (n : ℕ) (δ : ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c ↦
  if c = r then 1 else if r.val + 1 = c.val then 1
  else if r.val + 1 = n ∧ c.val = 0 then δ else 0

theorem counterexampleMat_apply (n : ℕ) (δ : ℝ) (r c : Fin n) :
    counterexampleMat n δ r c = if c = r then 1 else if r.val + 1 = c.val then 1
      else if r.val + 1 = n ∧ c.val = 0 then δ else 0 := by rfl

/-- Doubly stochastic diagonal scaling $T_\delta$ of `counterexampleMat n δ`. -/
noncomputable def counterexampleScaling (n : ℕ) (δ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let t : ℝ := (1 + δ ^ (n : ℝ)⁻¹)⁻¹
  Matrix.of fun r c ↦ if c = r then t
    else if r.val + 1 = c.val ∨ (r.val + 1 = n ∧ c.val = 0) then 1 - t else 0

theorem counterexampleScaling_apply (n : ℕ) (δ : ℝ) (r c : Fin n) :
    counterexampleScaling n δ r c =
      let t : ℝ := (1 + δ ^ (n : ℝ)⁻¹)⁻¹
      if c = r then t else if r.val + 1 = c.val ∨ (r.val + 1 = n ∧ c.val = 0) then 1 - t
      else 0 := by rfl

private def cycNext {n : ℕ} (hn : 2 ≤ n) (r : Fin n) : Fin n :=
  ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩

private lemma cycNext_eq_iff {n : ℕ} (hn : 2 ≤ n) (r c : Fin n) :
    cycNext hn r = c ↔ r.val + 1 = c.val ∨ (r.val + 1 = n ∧ c.val = 0) := by
  rw [Fin.ext_iff]; dsimp [cycNext]; by_cases htop : r.val + 1 = n
  · simp only [htop, Nat.mod_self, true_and]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma cycNext_ne_self {n : ℕ} (hn : 2 ≤ n) (r : Fin n) : cycNext hn r ≠ r := fun h ↦ by
  have := (cycNext_eq_iff hn r r).mp h; omega

private lemma cycNext_bijective {n : ℕ} (hn : 2 ≤ n) : Function.Bijective (cycNext hn) := by
  rw [Fintype.bijective_iff_injective_and_card]; refine ⟨fun r₁ r₂ h ↦ ?_, rfl⟩
  have := (cycNext_eq_iff hn r₁ (cycNext hn r₂)).mp h
  have := (cycNext_eq_iff hn r₂ (cycNext hn r₂)).mp rfl; ext; omega

private lemma sum_eq_add_cycNext {n : ℕ} (hn : 2 ≤ n) (g : Fin n → ℝ) (r : Fin n)
    (h0 : ∀ x, x ≠ r → x ≠ cycNext hn r → g x = 0) :
    ∑ x : Fin n, g x = g r + g (cycNext hn r) := by
  rw [← add_sum_erase univ _ (mem_univ r),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨cycNext_ne_self hn r, mem_univ _⟩), sum_eq_zero, add_zero]
  intro x hx; have h1 := mem_erase.mp hx; exact h0 x (mem_erase.mp h1.2).1 h1.1

private lemma counterexampleMat_cycNext {n : ℕ} (hn : 2 ≤ n) (δ : ℝ) {r c : Fin n}
    (h : cycNext hn r = c) : counterexampleMat n δ r c = if c.val = 0 then δ else 1 := by
  have hne : c ≠ r := fun h' ↦ cycNext_ne_self hn r (h.trans h')
  rcases (cycNext_eq_iff hn r c).mp h with h2a | ⟨h2b, h2c⟩
  · simp [counterexampleMat, hne, h2a, show c.val ≠ 0 by omega]
  · simp only [counterexampleMat, Matrix.of_apply, hne, ↓reduceIte, h2c]
    rw [ite_eq_right_iff.mpr (by omega)]; simp [h2b]

private lemma counterexampleMat_zero_of_ne {n : ℕ} (hn : 2 ≤ n) (δ : ℝ) {r c : Fin n}
    (h1 : c ≠ r) (h2 : cycNext hn r ≠ c) : counterexampleMat n δ r c = 0 := by
  have h2' := mt (cycNext_eq_iff hn r c).mpr h2
  simp [counterexampleMat, h1, show r.val + 1 ≠ c.val from fun h ↦ h2' (Or.inl h),
    show ¬ (r.val + 1 = n ∧ c.val = 0) from fun h ↦ h2' (Or.inr h)]

private lemma counterexampleScaling_cycNext {n : ℕ} (hn : 2 ≤ n) (δ : ℝ) {r c : Fin n}
    (h : cycNext hn r = c) : counterexampleScaling n δ r c = 1 - (1 + δ ^ (n : ℝ)⁻¹)⁻¹ := by
  simp [counterexampleScaling, show c ≠ r from fun h' ↦ cycNext_ne_self hn r (h.trans h'),
    (cycNext_eq_iff hn r c).mp h]

private lemma counterexampleScaling_zero_of_ne {n : ℕ} (hn : 2 ≤ n) (δ : ℝ) {r c : Fin n}
    (h1 : c ≠ r) (h2 : cycNext hn r ≠ c) : counterexampleScaling n δ r c = 0 := by
  simp [counterexampleScaling, h1, mt (cycNext_eq_iff hn r c).mpr h2]

/-- `counterexampleScaling n δ` is doubly stochastic for $n \ge 2$ and $\delta > 0$. -/
theorem counterexampleScaling_mem_doublyStochastic {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    counterexampleScaling n δ ∈ doublyStochastic ℝ (Fin n) := by
  have hrp := Real.rpow_pos_of_pos hδ (n : ℝ)⁻¹
  have ht0 : 0 < (1 + δ ^ (n : ℝ)⁻¹)⁻¹ := inv_pos.mpr (by linarith)
  have ht1 : (1 + δ ^ (n : ℝ)⁻¹)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  rw [mem_doublyStochastic_iff_sum]; refine ⟨fun r c ↦ ?_, fun r ↦ ?_, fun c ↦ ?_⟩
  · by_cases h1 : c = r; · subst h1; simp [counterexampleScaling, le_of_lt ht0]
    by_cases h2 : cycNext hn r = c; · rw [counterexampleScaling_cycNext hn δ h2]; linarith
    rw [counterexampleScaling_zero_of_ne hn δ h1 h2]
  · rw [sum_eq_add_cycNext hn _ r fun x h1 h2 ↦ counterexampleScaling_zero_of_ne hn δ h1 h2.symm,
      counterexampleScaling_cycNext hn δ rfl]; simp [counterexampleScaling]
  · obtain ⟨r₀, hr₀⟩ := (cycNext_bijective hn).2 c
    rw [sum_eq_add_cycNext hn (fun r ↦ counterexampleScaling n δ r c) r₀ fun r h1 h2 ↦
      counterexampleScaling_zero_of_ne hn δ (fun h ↦ h2 (h ▸ hr₀.symm))
        (fun h ↦ h1 ((cycNext_bijective hn).1 (h.trans hr₀.symm))),
      counterexampleScaling_cycNext hn δ hr₀, ← hr₀]; simp [counterexampleScaling]

/-- `counterexampleScaling n δ` and `counterexampleMat n δ` share the same zero pattern for
$n \ge 2$ and $\delta > 0$. -/
theorem counterexampleScaling_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (r c : Fin n) : counterexampleScaling n δ r c = 0 ↔ counterexampleMat n δ r c = 0 := by
  have hrp := Real.rpow_pos_of_pos hδ (n : ℝ)⁻¹
  have ht0 : 0 < (1 + δ ^ (n : ℝ)⁻¹)⁻¹ := inv_pos.mpr (by linarith)
  have ht1 : (1 + δ ^ (n : ℝ)⁻¹)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  by_cases h1 : c = r; · subst h1; simp [counterexampleScaling, counterexampleMat, ne_of_gt ht0]
  by_cases h2 : cycNext hn r = c
  · rw [counterexampleScaling_cycNext hn δ h2, counterexampleMat_cycNext hn δ h2]
    split_ifs <;> simp [sub_ne_zero.mpr (ne_of_gt ht1), ne_of_gt hδ]
  · rw [counterexampleScaling_zero_of_ne hn δ h1 h2, counterexampleMat_zero_of_ne hn δ h1 h2]

/-- `counterexampleScaling n δ` is a positive diagonal scaling of `counterexampleMat n δ`. -/
theorem exists_isDiagonalScaling_counterexampleScaling {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (u v : Fin n → ℝ), (∀ r, 0 < u r) ∧ (∀ c, 0 < v c) ∧
      Matrix.IsDiagonalScaling (counterexampleScaling n δ) (counterexampleMat n δ) u v := by
  set t : ℝ := (1 + δ ^ (n : ℝ)⁻¹)⁻¹; have hrp := Real.rpow_pos_of_pos hδ (n : ℝ)⁻¹
  have ht0 : 0 < t := inv_pos.mpr (by linarith); have hn0 : (n : ℝ) ≠ 0 := by positivity
  have ht_rel : t * δ ^ (n : ℝ)⁻¹ = 1 - t := by
    dsimp [t]; field_simp [show 1 + δ ^ (n : ℝ)⁻¹ ≠ 0 by linarith]; ring
  refine ⟨fun r ↦ δ ^ (-(r.val : ℝ) / (n : ℝ)), fun c ↦ t * δ ^ ((c.val : ℝ) / (n : ℝ)),
    fun _ ↦ Real.rpow_pos_of_pos hδ _, fun _ ↦ mul_pos ht0 (Real.rpow_pos_of_pos hδ _),
    (Matrix.isDiagonalScaling_def _ _ _ _).mpr fun r c ↦ ?_⟩
  by_cases h1 : c = r
  · subst h1
    simp only [counterexampleScaling, counterexampleMat, Matrix.of_apply, ↓reduceIte, mul_one]
    rw [← mul_assoc, mul_right_comm, ← Real.rpow_add hδ, neg_div, neg_add_cancel,
      Real.rpow_zero, one_mul]
  · by_cases h2 : cycNext hn r = c
    · rw [counterexampleScaling_cycNext hn δ h2, counterexampleMat_cycNext hn δ h2]
      rcases (cycNext_eq_iff hn r c).mp h2 with h2a | ⟨h2b, h2c⟩
      · simp only [show c.val ≠ 0 by omega, ↓reduceIte, mul_one]
        have heq : -(r.val : ℝ) / (n : ℝ) + (c.val : ℝ) / (n : ℝ) = (n : ℝ)⁻¹ := by
          have : (c.val : ℝ) = (r.val : ℝ) + 1 := by exact_mod_cast h2a.symm
          rw [this]; field_simp [hn0]; ring
        rw [← mul_assoc, mul_right_comm, ← Real.rpow_add hδ, heq, mul_comm _ t, ht_rel]
      · simp only [h2c, ↓reduceIte, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
        have hmul : δ * δ ^ (-(r.val : ℝ) / (n : ℝ)) = δ ^ ((n : ℝ)⁻¹) := by
          have : (r.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h2b
          rw [mul_comm, ← Real.rpow_add_one (ne_of_gt hδ)]; congr 1; field_simp [hn0]; linarith
        rw [mul_comm _ t, mul_comm (δ ^ _) δ, hmul, ht_rel]
    · simp [counterexampleScaling_zero_of_ne hn δ h1 h2, counterexampleMat_zero_of_ne hn δ h1 h2]

/-- `counterexampleScaling n δ` is the unique doubly stochastic matrix that is a positive diagonal
scaling of `counterexampleMat n δ`. -/
theorem unique_doublyStochastic_scaling_counterexampleMat {n : ℕ} (hn : 2 ≤ n) {δ : ℝ}
    (hδ : 0 < δ) {T : Matrix (Fin n) (Fin n) ℝ} (hT_ds : T ∈ doublyStochastic ℝ (Fin n))
    {u v : Fin n → ℝ} (hu : ∀ r, 0 < u r) (hv : ∀ c, 0 < v c)
    (hT_scale : Matrix.IsDiagonalScaling T (counterexampleMat n δ) u v) :
    T = counterexampleScaling n δ := by
  have hTs := (Matrix.isDiagonalScaling_def _ _ _ _).mp hT_scale
  obtain ⟨_, hrow, hcol⟩ := mem_doublyStochastic_iff_sum.mp hT_ds
  have hsupp (r c : Fin n) (h1 : c ≠ r) (h2 : cycNext hn r ≠ c) : T r c = 0 := by
    simp [hTs r c, counterexampleMat_zero_of_ne hn δ h1 h2]
  have hrow2 (r : Fin n) : T r r + T r (cycNext hn r) = 1 := by
    rw [← hrow r]; exact (sum_eq_add_cycNext hn _ r fun c h1 h2 ↦ hsupp r c h1 h2.symm).symm
  have hcol2 (r : Fin n) : T r (cycNext hn r) + T (cycNext hn r) (cycNext hn r) = 1 := by
    set c := cycNext hn r; rw [← hcol c]
    exact (sum_eq_add_cycNext hn (fun r' ↦ T r' c) r fun r' h1 h2 ↦
      hsupp r' c (fun h ↦ h2 (h ▸ rfl)) (fun h ↦ h1 ((cycNext_bijective hn).1 h))).symm
  let f0 : Fin n := ⟨0, by omega⟩; have hdiag : ∀ r : Fin n, T r r = T f0 f0 := fun ⟨k, hk⟩ ↦ by
    induction k with | zero => rfl | succ k ih =>
      have hstep : T (cycNext hn ⟨k, by omega⟩) (cycNext hn ⟨k, by omega⟩) =
          T ⟨k, by omega⟩ ⟨k, by omega⟩ := by linarith [hrow2 ⟨k, by omega⟩, hcol2 ⟨k, by omega⟩]
      rw [show cycNext hn ⟨k, by omega⟩ = ⟨k + 1, hk⟩ by
        ext; dsimp [cycNext]; exact Nat.mod_eq_of_lt hk] at hstep; exact hstep.trans (ih (by omega))
  have hoff (r : Fin n) : T r (cycNext hn r) = 1 - T f0 f0 := by linarith [hrow2 r, hdiag r]
  have hM_off : ∏ r : Fin n, counterexampleMat n δ r (cycNext hn r) = δ := by
    let last : Fin n := ⟨n - 1, by omega⟩; rw [← mul_prod_erase univ _ (mem_univ last)]
    have hlast0 : (cycNext hn last).val = 0 := by
      dsimp [cycNext, last]; rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    rw [counterexampleMat_cycNext hn δ rfl, prod_eq_one fun r hr ↦ ?_, mul_one]
    · simp only [hlast0, ↓reduceIte]
    · have hr_ne : r.val ≠ n - 1 := fun h ↦ (mem_erase.mp hr).1 (Fin.ext h)
      have hr0 : (cycNext hn r).val ≠ 0 := by
        dsimp [cycNext]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [counterexampleMat_cycNext hn δ rfl, hr0]
  have hcross : (1 - T f0 f0) ^ n = δ * T f0 f0 ^ n := by
    have h1 : ∏ r, T r (cycNext hn r) = (∏ r, u r) * (∏ r, v r) * δ := by
      simp_rw [hTs _ (cycNext hn _), prod_mul_distrib, hM_off,
        Fintype.prod_bijective (cycNext hn) (cycNext_bijective hn) _ _ fun _ ↦ rfl]; ring
    have h2 : ∏ r, T r r = (∏ r, u r) * (∏ r, v r) := by
      simp [hTs, counterexampleMat, prod_mul_distrib]
    rw [show ∏ r, T r (cycNext hn r) = (1 - T f0 f0) ^ n by simp [hoff]] at h1
    rw [show ∏ r, T r r = T f0 f0 ^ n by simp [hdiag]] at h2; rw [← h2] at h1; linarith
  have hT00_pos : 0 < T f0 f0 := by
    rw [hTs f0 f0]; simp [counterexampleMat, mul_pos (hu f0) (hv f0)]
  have hT01_pos : 0 < 1 - T f0 f0 := by
    rw [← hoff f0, hTs f0 (cycNext hn f0), counterexampleMat_cycNext hn δ rfl]
    split_ifs <;> exact mul_pos (mul_pos (hu f0) (by linarith)) (hv _)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hlin_eq : 1 - T f0 f0 = δ ^ (n : ℝ)⁻¹ * T f0 f0 := (Real.rpow_left_inj (le_of_lt hT01_pos)
      (mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hδ _)) (le_of_lt hT00_pos)) hn0).mp <| by
    rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos hδ _)) (le_of_lt hT00_pos),
      ← Real.rpow_mul (le_of_lt hδ), inv_mul_cancel₀ hn0, Real.rpow_one,
      Real.rpow_natCast, Real.rpow_natCast]; exact hcross
  have hT00_val : T f0 f0 = (1 + δ ^ (n : ℝ)⁻¹)⁻¹ := eq_inv_of_mul_eq_one_left (by linarith)
  ext r c; by_cases h1 : c = r; · subst h1; simp [counterexampleScaling, hdiag c, hT00_val]
  by_cases h2 : cycNext hn r = c
  · rw [counterexampleScaling_cycNext hn δ h2, ← h2, hoff r, hT00_val]
  · rw [counterexampleScaling_zero_of_ne hn δ h1 h2, hsupp r c h1 h2]

private lemma inv_one_add_two_inv_pow_rpow {n : ℕ} (hn0 : (n : ℝ) ≠ 0) :
    (1 + ((2 : ℝ)⁻¹ ^ n) ^ (n : ℝ)⁻¹)⁻¹ = 2 / 3 ∧
      (1 + ((2 : ℝ)⁻¹ ^ (3 * n)) ^ (n : ℝ)⁻¹)⁻¹ = 8 / 9 := by
  have hr0 : ((2 : ℝ)⁻¹ ^ n) ^ (n : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hn0, Real.rpow_one]
  have hr1 : ((2 : ℝ)⁻¹ ^ (3 * n)) ^ (n : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ 3 := by
    rw [show (2 : ℝ)⁻¹ ^ (3 * n) = ((2 : ℝ)⁻¹ ^ 3) ^ n by rw [← pow_mul, mul_comm 3 n],
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hn0, Real.rpow_one]
  rw [hr0, hr1]; constructor <;> norm_num

/-- At $\delta = 2^{-n}$ and $\delta' = 2^{-3n}$ ($n \ge 2$), `counterexampleMat` changes by less
than $2^{-n}$ in max-norm while its doubly stochastic scaling `counterexampleScaling` changes by
$2/9$. -/
theorem counterexampleMat_scaling_instability {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    let δ : ℝ := (2 : ℝ)⁻¹ ^ n
    let δ' : ℝ := (2 : ℝ)⁻¹ ^ (3 * n)
    maxNorm (counterexampleMat n δ - counterexampleMat n δ') < (2 : ℝ)⁻¹ ^ n ∧
      maxNorm (counterexampleScaling n δ - counterexampleScaling n δ') = 2 / 9 := by
  intro δ δ'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hδ'0 : 0 < δ' := by positivity
  have hδ'_lt_δ : δ' < δ := pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  obtain ⟨ht0, ht1⟩ : (1 + δ ^ (n : ℝ)⁻¹)⁻¹ = 2 / 3 ∧ (1 + δ' ^ (n : ℝ)⁻¹)⁻¹ = 8 / 9 :=
    inv_one_add_two_inv_pow_rpow hn0
  refine ⟨lt_of_le_of_lt (maxNorm_le (c := δ - δ') fun r c ↦ ?_) (sub_lt_self δ hδ'0),
    le_antisymm (maxNorm_le fun r c ↦ ?_) ?_⟩
  · simp only [Matrix.sub_apply, counterexampleMat_apply, Real.norm_eq_abs]
    split_ifs <;> simp [abs_of_nonneg (sub_nonneg.mpr hδ'_lt_δ.le), hδ'_lt_δ.le]
  · simp only [Matrix.sub_apply, counterexampleScaling_apply, Real.norm_eq_abs, ht0, ht1]
    split_ifs <;> norm_num
  · let f0 : Fin n := ⟨0, by omega⟩
    have hf0 : ‖(counterexampleScaling n δ - counterexampleScaling n δ') f0 f0‖ = 2 / 9 := by
      simp only [Matrix.sub_apply, counterexampleScaling_apply, ↓reduceIte, Real.norm_eq_abs,
        ht0, ht1]
      norm_num
    exact hf0 ▸ norm_entry_le_maxNorm _ f0 f0

end CounterexampleMatrix

/-! ### Quantum lift and instability of Schrödinger's joint distribution -/

section QuantumLift

/-- Sign factor $(-1)^b \in \{1, -1\}$ for $b \in \mathrm{Fin}\,2$. -/
def sign2 (b : Fin 2) : ℝ := if b.val = 0 then 1 else -1

/-- Active basis index $2x + b \in \mathrm{Fin}\,(2n+1)$. -/
abbrev actIdx (n : ℕ) (x : Fin n) (b : Fin 2) : Fin (2 * n + 1) := ⟨2 * x.val + b.val, by omega⟩

/-- Ancilla basis index $2n \in \mathrm{Fin}\,(2n+1)$. -/
abbrev botIdx (n : ℕ) : Fin (2 * n + 1) := ⟨2 * n, by omega⟩

/-- Equivalence splitting $\mathrm{Fin}\,(2n+1)$ into active and ancilla indices. -/
def actBotEquiv (n : ℕ) : Fin n × Fin 2 ⊕ Unit ≃ Fin (2 * n + 1) where
  toFun | Sum.inl q => actIdx n q.1 q.2 | Sum.inr _ => botIdx n
  invFun k := if hk : k.val < 2 * n then
    Sum.inl (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩) else Sum.inr ()
  left_inv
    | Sum.inl ⟨⟨xv, hx⟩, ⟨bv, hb⟩⟩ => by
      dsimp only [actIdx]; split_ifs with h
      · exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
      · exfalso; omega
    | Sum.inr () => by simp
  right_inv k := by
    dsimp only; split_ifs with hk <;> (ext; dsimp [actIdx, botIdx]; omega)

@[simp] private lemma actBotEquiv_inl (n : ℕ) (x : Fin n) (b : Fin 2) :
    actBotEquiv n (Sum.inl (x, b)) = actIdx n x b := rfl

@[simp] private lemma actBotEquiv_inr (n : ℕ) (u : Unit) :
    actBotEquiv n (Sum.inr u) = botIdx n := rfl

@[simp] private lemma actBotEquiv_symm_act (n : ℕ) (x : Fin n) (b : Fin 2) :
    (actBotEquiv n).symm (actIdx n x b) = Sum.inl (x, b) :=
  (actBotEquiv n).symm_apply_apply (Sum.inl (x, b))

@[simp] private lemma actBotEquiv_symm_bot (n : ℕ) :
    (actBotEquiv n).symm (botIdx n) = Sum.inr () := (actBotEquiv n).symm_apply_apply (Sum.inr ())

private lemma sum_fin_split (n : ℕ) (f : Fin (2 * n + 1) → ℝ) :
    ∑ k : Fin (2 * n + 1), f k = (∑ x : Fin n, ∑ b : Fin 2, f (actIdx n x b)) + f (botIdx n) := by
  rw [← Equiv.sum_comp (actBotEquiv n)]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type]

/-- Real $(2n+1) \times (2n+1)$ orthogonal matrix lifting `counterexampleMat n δ`. -/
noncomputable def liftedUnitaryReal (n : ℕ) (δ : ℝ) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
  Matrix.of fun j i ↦ match (actBotEquiv n).symm j, (actBotEquiv n).symm i with
    | Sum.inl (y, a), Sum.inl (x, b) =>
      if y = x then 1 / 2 else if y.val + 1 = x.val ∨ (y.val + 1 = n ∧ x.val = 0) then
        (1 / 2) * counterexampleMat n δ y x * sign2 a * sign2 b else 0
    | Sum.inr (), Sum.inl (x, b) =>
      if x.val = 0 then sign2 b * Real.sqrt (1 - δ ^ 2) / Real.sqrt 2 else 0
    | Sum.inl (y, a), Sum.inr () =>
      if y.val + 1 = n then sign2 a * Real.sqrt (1 - δ ^ 2) / Real.sqrt 2 else 0
    | Sum.inr (), Sum.inr () => -δ

/-- Complex $(2n+1) \times (2n+1)$ unitary matrix $U_\delta$ obtained from `liftedUnitaryReal`. -/
noncomputable def liftedUnitary (n : ℕ) (δ : ℝ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ :=
  Matrix.of fun j i ↦ (liftedUnitaryReal n δ j i : ℂ)

/-- Initial state vector $\ket{\psi} = \frac{1}{\sqrt{n}}\sum_{x=1}^n \ket{x, +}$. -/
noncomputable def liftedStateVec (n : ℕ) : Fin (2 * n + 1) → ℂ := fun k ↦
  match (actBotEquiv n).symm k with
  | Sum.inl _ => ((1 / Real.sqrt (2 * (n : ℝ)) : ℝ) : ℂ) | Sum.inr () => 0

@[simp] private lemma liftedStateVec_act (n : ℕ) (x : Fin n) (b : Fin 2) :
    liftedStateVec n (actIdx n x b) = (((Real.sqrt (2 * (n : ℝ)))⁻¹ : ℝ) : ℂ) := by
  simp only [liftedStateVec, actBotEquiv_symm_act, one_div]

@[simp] private lemma liftedStateVec_bot (n : ℕ) : liftedStateVec n (botIdx n) = 0 := by
  simp only [liftedStateVec, actBotEquiv_symm_bot]

/-- Pure density matrix $\rho = \ket{\psi}\bra{\psi}$ on $\mathbb{C}^{2n+1}$. -/
noncomputable def liftedState (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ :=
  pureState (liftedStateVec n)

/-- Target joint distribution $\frac{1}{4n} T_\delta \otimes J$ on the active block and $0$ on the
ancilla row and column. -/
noncomputable def liftedJointTarget (n : ℕ) (δ : ℝ) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
  Matrix.of fun j i ↦ match (actBotEquiv n).symm j, (actBotEquiv n).symm i with
    | Sum.inl (y, _), Sum.inl (x, _) => (4 * (n : ℝ))⁻¹ * counterexampleScaling n δ y x
    | _, _ => 0

@[simp] private lemma liftedJointTarget_act (n : ℕ) (δ : ℝ) (y x : Fin n) (a b : Fin 2) :
    liftedJointTarget n δ (actIdx n y a) (actIdx n x b) =
      (4 * (n : ℝ))⁻¹ * counterexampleScaling n δ y x := by simp [liftedJointTarget]

private lemma liftedUnitaryReal_act_act {n : ℕ} (hn : 2 ≤ n) (δ : ℝ) (y x : Fin n) (a b : Fin 2) :
    liftedUnitaryReal n δ (actIdx n y a) (actIdx n x b) = if y = x then 1 / 2
      else if cycNext hn y = x then (1 / 2) * counterexampleMat n δ y x * sign2 a * sign2 b
      else 0 := by simp only [liftedUnitaryReal, Matrix.of_apply, actBotEquiv_symm_act,
        cycNext_eq_iff hn]

@[simp] private lemma liftedUnitaryReal_bot_act (n : ℕ) (δ : ℝ) (x : Fin n) (b : Fin 2) :
    liftedUnitaryReal n δ (botIdx n) (actIdx n x b) =
      if x.val = 0 then sign2 b * Real.sqrt (1 - δ ^ 2) / Real.sqrt 2 else 0 := by
  simp only [liftedUnitaryReal, Matrix.of_apply, actBotEquiv_symm_bot, actBotEquiv_symm_act]

@[simp] private lemma liftedUnitaryReal_act_bot (n : ℕ) (δ : ℝ) (y : Fin n) (a : Fin 2) :
    liftedUnitaryReal n δ (actIdx n y a) (botIdx n) =
      if y.val + 1 = n then sign2 a * Real.sqrt (1 - δ ^ 2) / Real.sqrt 2 else 0 := by
  simp only [liftedUnitaryReal, Matrix.of_apply, actBotEquiv_symm_act, actBotEquiv_symm_bot]

@[simp] private lemma liftedUnitaryReal_bot_bot (n : ℕ) (δ : ℝ) :
    liftedUnitaryReal n δ (botIdx n) (botIdx n) = -δ := by
  simp only [liftedUnitaryReal, Matrix.of_apply, actBotEquiv_symm_bot]

private lemma liftedUnitaryReal_col_dot {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ1 : δ ^ 2 ≤ 1)
    (i₁ i₂ : Fin (2 * n + 1)) :
    ∑ j : Fin (2 * n + 1), liftedUnitaryReal n δ j i₁ * liftedUnitaryReal n δ j i₂ =
      if i₁ = i₂ then 1 else 0 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hdiv (b₁ b₂ : Fin 2) : (sign2 b₁ * Real.sqrt (1 - δ ^ 2) / Real.sqrt 2) *
      (sign2 b₂ * Real.sqrt (1 - δ ^ 2) / Real.sqrt 2) =
      sign2 b₁ * sign2 b₂ * (1 - δ ^ 2) / 2 := by
    calc _ = sign2 b₁ * sign2 b₂ * Real.sqrt (1 - δ ^ 2) ^ 2 / Real.sqrt 2 ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by norm_num)]
  have hbot_col (x : Fin n) (b : Fin 2) :
      ∑ j, liftedUnitaryReal n δ j (actIdx n x b) * liftedUnitaryReal n δ j (botIdx n) = 0 := by
    rw [sum_fin_split]; simp only [liftedUnitaryReal_act_act hn, liftedUnitaryReal_act_bot,
      liftedUnitaryReal_bot_act, liftedUnitaryReal_bot_bot]
    rw [sum_eq_single last _ (by simp)]
    · have hln : last.val + 1 = n := by dsimp [last]; omega
      have hnext : cycNext hn last = x ↔ x.val = 0 := by simp [cycNext_eq_iff hn, hln]; omega
      by_cases hx0 : x.val = 0
      · have hne : last ≠ x := fun h ↦ by have := congrArg Fin.val h; dsimp [last] at this; omega
        simp only [hln, ↓reduceIte, hne, hnext.mpr hx0,
          counterexampleMat_cycNext hn δ (hnext.mpr hx0), hx0, Fin.sum_univ_two, sign2]
        fin_cases b <;> simp <;> ring
      · simp only [hln, ↓reduceIte, mt hnext.mp hx0, hx0, zero_mul, add_zero]
        by_cases hlast_x : last = x <;> simp [hlast_x, Fin.sum_univ_two, sign2]; ring
    · intro y _ hy; simp [show y.val + 1 ≠ n from fun h ↦ hy (Fin.ext (by dsimp [last]; omega))]
  obtain ⟨p₁, rfl⟩ := (actBotEquiv n).surjective i₁
  obtain ⟨p₂, rfl⟩ := (actBotEquiv n).surjective i₂
  rcases p₁ with ⟨x₁, b₁⟩ | ⟨⟩ <;> rcases p₂ with ⟨x₂, b₂⟩ | ⟨⟩
  · simp only [actBotEquiv_inl, sum_fin_split, liftedUnitaryReal_act_act hn,
      liftedUnitaryReal_bot_act, show (actIdx n x₁ b₁ = actIdx n x₂ b₂) ↔ (x₁ = x₂ ∧ b₁ = b₂) by
        simp only [Fin.ext_iff]; constructor <;> intro h <;> omega]
    by_cases hx : x₁ = x₂
    · subst hx; obtain ⟨y₀, hy₀⟩ := (cycNext_bijective hn).2 x₁
      have hy₀_ne : y₀ ≠ x₁ := fun h ↦ cycNext_ne_self hn y₀ (hy₀.trans h.symm)
      rw [← add_sum_erase univ _ (mem_univ x₁),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hy₀_ne, mem_univ y₀⟩),
        sum_eq_zero (s := (univ.erase x₁).erase y₀) fun y hy ↦ by
          have h1 := mem_erase.mp hy; have h2 := mem_erase.mp h1.2
          simp [h2.1, show cycNext hn y ≠ x₁ from
            fun h ↦ h1.1 ((cycNext_bijective hn).1 (h.trans hy₀.symm))], add_zero]
      simp only [↓reduceIte, hy₀_ne, hy₀, Fin.sum_univ_two,
        counterexampleMat_cycNext hn δ hy₀, true_and]
      by_cases hx0 : x₁.val = 0
      · simp only [hx0, ↓reduceIte, hdiv]
        fin_cases b₁ <;> fin_cases b₂ <;> simp [sign2] <;> ring
      · simp only [hx0, ↓reduceIte]
        fin_cases b₁ <;> fin_cases b₂ <;> simp [sign2] <;> ring
    · simp only [hx, false_and, ↓reduceIte]
      rw [sum_eq_zero fun y _ ↦ by
        by_cases hy1 : y = x₁; · subst hy1; simp [hx, Fin.sum_univ_two, sign2]
        by_cases hy2 : y = x₂; · subst hy2; simp [hy1, Fin.sum_univ_two, sign2]
        by_cases hc1 : cycNext hn y = x₁ <;> simp [hy1, hy2, hc1, hx]]
      by_cases hx10 : x₁.val = 0 <;> by_cases hx20 : x₂.val = 0
      · exact absurd (Fin.ext (hx10.trans hx20.symm)) hx
      all_goals simp [hx10, hx20]
  · have hne : actIdx n x₁ b₁ ≠ botIdx n := by simp [Fin.ext_iff]; omega
    simp only [actBotEquiv_inl, actBotEquiv_inr, hne, ↓reduceIte]; exact hbot_col x₁ b₁
  · have hne : botIdx n ≠ actIdx n x₂ b₂ := by simp [Fin.ext_iff]; omega
    simp only [actBotEquiv_inl, actBotEquiv_inr, hne, ↓reduceIte]
    simpa [mul_comm] using hbot_col x₂ b₂
  · simp only [actBotEquiv_inr, ↓reduceIte, sum_fin_split, liftedUnitaryReal_act_bot,
      liftedUnitaryReal_bot_bot]
    rw [sum_eq_single last _ (by simp)]
    · simp only [last, show n - 1 + 1 = n by omega, ↓reduceIte, Fin.sum_univ_two, sign2,
        Fin.val_zero, Fin.val_one, one_ne_zero]
      have h1 := hdiv ⟨0, by omega⟩ ⟨0, by omega⟩; have h2 := hdiv ⟨1, by omega⟩ ⟨1, by omega⟩
      simp only [sign2, one_ne_zero, ↓reduceIte] at h1 h2; linarith
    · intro y _ hy; simp [show y.val + 1 ≠ n from fun h ↦ hy (Fin.ext (by dsimp [last]; omega))]

/-- `liftedUnitaryReal n δ` belongs to the real orthogonal group for $n \ge 2$ and
$\delta^2 \le 1$. -/
theorem liftedUnitaryReal_mem_orthogonalGroup {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ1 : δ ^ 2 ≤ 1) :
    liftedUnitaryReal n δ ∈ Matrix.orthogonalGroup (Fin (2 * n + 1)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']; ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  exact liftedUnitaryReal_col_dot hn hδ1 i₁ i₂

/-- `liftedUnitary n δ` is unitary for $n \ge 2$ and $\delta^2 \le 1$. -/
theorem liftedUnitary_mem_unitaryGroup {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ1 : δ ^ 2 ≤ 1) :
    liftedUnitary n δ ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']; ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.star_apply, liftedUnitary, Matrix.of_apply, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Matrix.one_apply]
  rw [liftedUnitaryReal_col_dot hn hδ1 i₁ i₂]; split_ifs <;> simp

/-- `liftedState n` is a density matrix for $n \ge 1$. -/
theorem liftedState_isDensityMatrix {n : ℕ} (hn : 1 ≤ n) : (liftedState n).IsDensityMatrix := by
  refine isDensityMatrix_pureState ?_
  rw [sum_fin_split]; simp only [liftedStateVec_act, liftedStateVec_bot,
    Complex.normSq_ofReal, Complex.normSq_zero, ← sq, inv_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * n), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, add_zero]
  ring_nf; rw [mul_inv_cancel₀ (by positivity : (n : ℝ) ≠ 0)]

/-- Born marginal of `liftedState n`: $(2n)^{-1}$ on the first $2n$ coordinates and $0$ at
`botIdx n`. -/
theorem bornMarginal_liftedState (n : ℕ) (k : Fin (2 * n + 1)) :
    bornMarginal (liftedState n) k = if k.val < 2 * n then (2 * (n : ℝ))⁻¹ else 0 := by
  obtain ⟨p, rfl⟩ := (actBotEquiv n).surjective k; rcases p with ⟨x, b⟩ | ⟨⟩
  · simp only [actBotEquiv_inl, bornMarginal_apply, liftedState, pureState_apply,
      liftedStateVec_act, show (actIdx n x b).val < 2 * n by dsimp; omega, ↓reduceIte,
      Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, Complex.ofReal_re,
      inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * n)]
  · simp [bornMarginal_apply, liftedState, pureState_apply]

/-- `liftedUnitary n δ` leaves `liftedState n` invariant under conjugation. -/
theorem liftedUnitary_conj_liftedState {n : ℕ} (hn : 2 ≤ n) (δ : ℝ) :
    liftedUnitary n δ * liftedState n * (liftedUnitary n δ)ᴴ = liftedState n := by
  have hvec (j : Fin (2 * n + 1)) :
      ∑ i : Fin (2 * n + 1), liftedUnitary n δ j i * liftedStateVec n i = liftedStateVec n j := by
    have hre (i) : liftedUnitary n δ j i * liftedStateVec n i =
        ((liftedUnitaryReal n δ j i * (liftedStateVec n i).re : ℝ) : ℂ) := by
      obtain ⟨q, rfl⟩ := (actBotEquiv n).surjective i; rcases q with ⟨x, b⟩ | ⟨⟩
      · simp only [actBotEquiv_inl, liftedUnitary, Matrix.of_apply, liftedStateVec_act,
          Complex.ofReal_re, Complex.ofReal_mul]
      · simp only [actBotEquiv_inr, liftedStateVec_bot, Complex.zero_re, mul_zero,
          Complex.ofReal_zero]
    simp_rw [hre]; rw [← Complex.ofReal_sum, sum_fin_split]
    simp only [liftedStateVec_act, liftedStateVec_bot, Complex.ofReal_re,
      Complex.zero_re, mul_zero, add_zero]
    obtain ⟨p, rfl⟩ := (actBotEquiv n).surjective j; rcases p with ⟨y, a⟩ | ⟨⟩
    · simp only [actBotEquiv_inl, liftedStateVec_act, liftedUnitaryReal_act_act hn]
      congr 1; rw [sum_eq_single y _ (by simp)]
      · simp
      · intro x _ hx
        by_cases hnext : cycNext hn y = x <;> simp [Ne.symm hx, hnext, Fin.sum_univ_two, sign2]
    · simp only [actBotEquiv_inr, liftedStateVec_bot, liftedUnitaryReal_bot_act,
        Complex.ofReal_eq_zero]
      refine sum_eq_zero fun (x : Fin n) _ ↦ ?_
      by_cases hx0 : x.val = 0
      · simp [hx0, Fin.sum_univ_two, sign2]; ring
      · simp [hx0]
  ext j i; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftedState, pureState_apply]
  have hprod : (∑ l, liftedUnitary n δ j l * liftedStateVec n l) *
      star (∑ k, liftedUnitary n δ i k * liftedStateVec n k) =
      ∑ k, (∑ l, liftedUnitary n δ j l * (liftedStateVec n l * star (liftedStateVec n k))) *
        star (liftedUnitary n δ i k) := by
    simp_rw [star_sum, sum_mul, mul_sum]; rw [Finset.sum_comm]
    exact sum_congr rfl fun k _ ↦ by simp_rw [star_mul, ← mul_assoc]
  rw [← hprod, hvec j, hvec i]

/-- For $n \ge 2$ and $0 < \delta < 1$, `schrodingerJoint` on `(liftedState n, liftedUnitary n δ)`
equals `liftedJointTarget n δ`. -/
theorem schrodingerJoint_lifted {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    schrodingerJoint (2 * n + 1) (liftedState n) (liftedUnitary n δ) = liftedJointTarget n δ := by
  have hconj := liftedUnitary_conj_liftedState hn δ
  obtain ⟨u₀, v₀, hu₀, hv₀, hscale₀⟩ := exists_isDiagonalScaling_counterexampleScaling hn hδ0
  obtain ⟨hT_nonneg, hT_row, hT_col⟩ :=
    mem_doublyStochastic_iff_sum.mp (counterexampleScaling_mem_doublyStochastic hn hδ0)
  have hscale_apply := (Matrix.isDiagonalScaling_def _ _ _ _).mp hscale₀
  let u : Fin (2 * n + 1) → ℝ := fun j ↦ match (actBotEquiv n).symm j with
    | Sum.inl (y, _) => u₀ y | Sum.inr () => 1
  let v : Fin (2 * n + 1) → ℝ := fun i ↦ match (actBotEquiv n).symm i with
    | Sum.inl (x, _) => (2 * (n : ℝ))⁻¹ * v₀ x | Sum.inr () => 1
  refine schrodingerJoint_eq_of_isDiagonalScaling (u := u) (v := v)
    (liftedState_isDensityMatrix (by omega)) (liftedUnitary_mem_unitaryGroup hn (by nlinarith))
    (fun j ↦ by
      obtain ⟨p, rfl⟩ := (actBotEquiv n).surjective j
      rcases p with ⟨y, a⟩ | ⟨⟩ <;> simp [u, hu₀])
    (fun i ↦ by
      obtain ⟨p, rfl⟩ := (actBotEquiv n).surjective i; rcases p with ⟨x, b⟩ | ⟨⟩
      · simp only [actBotEquiv_inl, actBotEquiv_symm_act, v]; exact mul_pos (by positivity) (hv₀ x)
      · simp [v])
    (fun j i ↦ by
      obtain ⟨p, rfl⟩ := (actBotEquiv n).surjective j
      obtain ⟨q, rfl⟩ := (actBotEquiv n).surjective i
      rcases p with ⟨y, a⟩ | ⟨⟩ <;> rcases q with ⟨x, b⟩ | ⟨⟩ <;>
        simp [liftedJointTarget, mul_nonneg, hT_nonneg])
    ((Matrix.hasMarginals_def _ _ _).mpr ⟨fun j ↦ ?_, fun i ↦ ?_⟩) (fun j i hq hp ↦ ?_)
  · rw [hconj, bornMarginal_liftedState, sum_fin_split]
    obtain ⟨p, rfl⟩ := (actBotEquiv n).surjective j; rcases p with ⟨y, a⟩ | ⟨⟩
    · simp only [actBotEquiv_inl, liftedJointTarget, Matrix.of_apply, actBotEquiv_symm_act,
        actBotEquiv_symm_bot, show 2 * y.val + a.val < 2 * n by omega, ↓reduceIte, add_zero,
        Fin.sum_univ_two, sum_add_distrib, ← mul_sum, hT_row y]
      ring
    · simp [liftedJointTarget]
  · rw [bornMarginal_liftedState, sum_fin_split]
    obtain ⟨p, rfl⟩ := (actBotEquiv n).surjective i; rcases p with ⟨x, b⟩ | ⟨⟩
    · simp only [actBotEquiv_inl, liftedJointTarget, Matrix.of_apply, actBotEquiv_symm_act,
        actBotEquiv_symm_bot, show 2 * x.val + b.val < 2 * n by omega, ↓reduceIte, add_zero,
        Fin.sum_univ_two, sum_add_distrib, ← mul_sum, hT_col x]
      ring
    · simp [liftedJointTarget]
  · rw [hconj, bornMarginal_liftedState] at hq; rw [bornMarginal_liftedState] at hp
    obtain ⟨p, rfl⟩ := (actBotEquiv n).surjective j
    obtain ⟨q, rfl⟩ := (actBotEquiv n).surjective i
    rcases p with ⟨y, a⟩ | ⟨⟩ <;> rcases q with ⟨x, b⟩ | ⟨⟩
    · simp only [actBotEquiv_inl, liftedJointTarget_act, liftedUnitary, Matrix.of_apply,
        actBotEquiv_symm_act, u, v, Complex.norm_real, Real.norm_eq_abs,
        liftedUnitaryReal_act_act hn]
      rw [hscale_apply y x]
      by_cases hyx : y = x
      · subst hyx; simp [counterexampleMat]; norm_num; ring
      by_cases hnext : cycNext hn y = x
      · have hM0 : 0 ≤ counterexampleMat n δ y x := by
          rw [counterexampleMat_cycNext hn δ hnext]; split_ifs <;> linarith
        have habs : |(1 / 2) * counterexampleMat n δ y x * sign2 a * sign2 b| =
            (1 / 2) * counterexampleMat n δ y x := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hM0]
          fin_cases a <;> fin_cases b <;> simp [sign2]
        simp only [hyx, hnext, ↓reduceIte, habs]; ring
      · simp [hyx, hnext, counterexampleMat_zero_of_ne hn δ (Ne.symm hyx) hnext]
    all_goals simp at hq hp

/-- Exponential sensitivity of `schrodingerJoint` at $N = 2n + 1$, $\delta = 2^{-n}$, and
$\delta' = 2^{-3n}$ for $n \ge 2$. -/
theorem schrodingerJoint_instability {n : ℕ} (hn : 2 ≤ n) :
    let N := 2 * n + 1
    let δ : ℝ := (2 : ℝ)⁻¹ ^ n
    let δ' : ℝ := (2 : ℝ)⁻¹ ^ (3 * n)
    let ρ := liftedState n
    let U₀ := liftedUnitary n δ
    let U₁ := liftedUnitary n δ'
    ρ.IsDensityMatrix ∧ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ ∧ U₁ ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
      U₀ * ρ * U₀ᴴ = ρ ∧ U₁ * ρ * U₁ᴴ = ρ ∧ (∀ j i : Fin N, U₀ j i = 0 ↔ U₁ j i = 0) ∧
      (∀ I J : Finset (Fin N), IsMinimalBlock U₀ I J ↔ IsMinimalBlock U₁ I J) ∧
      maxNorm (U₀ - U₁) < (2 : ℝ)⁻¹ ^ n ∧
      maxNorm (schrodingerJoint N ρ U₀ - schrodingerJoint N ρ U₁) > (10 * (N : ℝ))⁻¹ ∧
      tvDist (schrodingerJoint N ρ U₀) (schrodingerJoint N ρ U₁) = 2 / 9 := by
  intro N δ δ' ρ U₀ U₁
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδ'0 : 0 < δ' := by positivity
  have hδ_le : δ ≤ 1 / 4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_eq (by norm_num)
  have hδ'_lt_δ : δ' < δ := pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hsupp (j i : Fin N) : U₀ j i = 0 ↔ U₁ j i = 0 := by
    have hsq0 : Real.sqrt (1 - δ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by nlinarith))
    have hsq1 : Real.sqrt (1 - δ' ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by nlinarith))
    obtain ⟨p, rfl⟩ := (actBotEquiv n).surjective j; obtain ⟨q, rfl⟩ := (actBotEquiv n).surjective i
    simp only [U₀, U₁, liftedUnitary, Matrix.of_apply, Complex.ofReal_eq_zero]
    rcases p with ⟨y, a⟩ | ⟨⟩ <;> rcases q with ⟨x, b⟩ | ⟨⟩
    · simp only [actBotEquiv_inl, liftedUnitaryReal_act_act hn]
      by_cases hyx : y = x
      · simp [hyx]
      by_cases hnext : cycNext hn y = x
      · simp only [hyx, hnext, ↓reduceIte, counterexampleMat_cycNext hn δ hnext,
          counterexampleMat_cycNext hn δ' hnext]
        by_cases hx0 : x.val = 0
        · fin_cases a <;> fin_cases b <;> simp [hx0, sign2, ne_of_gt hδ0, ne_of_gt hδ'0]
        · fin_cases a <;> fin_cases b <;> simp [hx0, sign2]
      · simp [hyx, hnext]
    · simp only [actBotEquiv_inl, actBotEquiv_inr, liftedUnitaryReal_act_bot]
      split_ifs <;> fin_cases a <;> simp [sign2, hsq0, hsq1]
    · simp only [actBotEquiv_inr, actBotEquiv_inl, liftedUnitaryReal_bot_act]
      split_ifs <;> fin_cases b <;> simp [sign2, hsq0, hsq1]
    · simp [ne_of_gt hδ0, ne_of_gt hδ'0]
  have hU_norm : maxNorm (U₀ - U₁) < δ := by
    have h0_dd : (0 : ℝ) ≤ δ - δ' := by linarith
    refine lt_of_le_of_lt (maxNorm_le (c := δ - δ') fun j i ↦ ?_) (sub_lt_self δ hδ'0)
    have hhalf {x : ℝ} (hx : x ^ 2 ≤ 1 / 16) : 1 / 2 ≤ Real.sqrt (1 - x ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt (by linarith)
    have hsub0 : 0 ≤ Real.sqrt (1 - δ' ^ 2) - Real.sqrt (1 - δ ^ 2) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by nlinarith))
    have hsqrt0 : 0 ≤ Real.sqrt (1 - δ' ^ 2) / Real.sqrt 2 -
        Real.sqrt (1 - δ ^ 2) / Real.sqrt 2 := by rw [← sub_div]; positivity
    have hsqrt : Real.sqrt (1 - δ' ^ 2) / Real.sqrt 2 -
        Real.sqrt (1 - δ ^ 2) / Real.sqrt 2 ≤ δ - δ' := by
      rw [← sub_div]; refine (div_le_self hsub0
        (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))).trans ?_
      nlinarith [hhalf (by nlinarith : δ ^ 2 ≤ 1 / 16), hhalf (by nlinarith : δ' ^ 2 ≤ 1 / 16),
        Real.sq_sqrt (by nlinarith : 0 ≤ 1 - δ ^ 2), Real.sq_sqrt (by nlinarith : 0 ≤ 1 - δ' ^ 2)]
    simp only [U₀, U₁, Matrix.sub_apply, liftedUnitary, Matrix.of_apply, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨p, rfl⟩ := (actBotEquiv n).surjective j; obtain ⟨q, rfl⟩ := (actBotEquiv n).surjective i
    rcases p with ⟨y, a⟩ | ⟨⟩ <;> rcases q with ⟨x, b⟩ | ⟨⟩
    · simp only [actBotEquiv_inl, liftedUnitaryReal_act_act hn]
      by_cases hyx : y = x
      · simp [hyx, h0_dd]
      by_cases hnext : cycNext hn y = x
      · simp only [hyx, hnext, ↓reduceIte, counterexampleMat_cycNext hn δ hnext,
          counterexampleMat_cycNext hn δ' hnext]
        split_ifs
        · fin_cases a <;> fin_cases b <;>
            simp only [sign2, one_ne_zero, ↓reduceIte] <;>
            (rw [abs_le]; constructor <;> linarith)
        · simp [h0_dd]
      · simp [hyx, hnext, h0_dd]
    · simp only [actBotEquiv_inl, actBotEquiv_inr, liftedUnitaryReal_act_bot]
      by_cases hy_last : y.val + 1 = n
      · fin_cases a <;>
          simp only [hy_last, ↓reduceIte, sign2, one_ne_zero, one_mul, neg_one_mul, neg_div] <;>
          (rw [abs_le]; constructor <;> linarith)
      · simp [hy_last, h0_dd]
    · simp only [actBotEquiv_inr, actBotEquiv_inl, liftedUnitaryReal_bot_act]
      by_cases hx0 : x.val = 0
      · fin_cases b <;>
          simp only [hx0, ↓reduceIte, sign2, one_ne_zero, one_mul, neg_one_mul, neg_div] <;>
          (rw [abs_le]; constructor <;> linarith)
      · simp [hx0, h0_dd]
    · rw [actBotEquiv_inr, liftedUnitaryReal_bot_bot, liftedUnitaryReal_bot_bot,
        show -δ - -δ' = -(δ - δ') by ring, abs_neg, abs_of_nonneg h0_dd]
  have hP₀ := schrodingerJoint_lifted hn hδ0 (by linarith)
  have hP₁ := schrodingerJoint_lifted hn hδ'0 (by linarith)
  obtain ⟨ht0, ht1⟩ : (1 + δ ^ (n : ℝ)⁻¹)⁻¹ = 2 / 3 ∧ (1 + δ' ^ (n : ℝ)⁻¹)⁻¹ = 8 / 9 :=
    inv_one_add_two_inv_pow_rpow hn0
  have hP_norm :
      (10 * (N : ℝ))⁻¹ < maxNorm (schrodingerJoint N ρ U₀ - schrodingerJoint N ρ U₁) := by
    let z0 : Fin N := actIdx n ⟨0, by omega⟩ ⟨0, by omega⟩
    have hentry : ‖(schrodingerJoint N ρ U₀ - schrodingerJoint N ρ U₁) z0 z0‖ = (18 * (n : ℝ))⁻¹ :=
      by
      rw [hP₀, hP₁, Real.norm_eq_abs, Matrix.sub_apply]; dsimp only [z0]
      simp only [liftedJointTarget_act, counterexampleScaling, Matrix.of_apply, ↓reduceIte,
        ht0, ht1]
      have h4n : 0 ≤ (4 * (n : ℝ))⁻¹ := by positivity
      rw [abs_of_nonpos (by linarith)]
      field_simp; ring
    exact lt_of_lt_of_le (hentry ▸ inv_strictAnti₀ (by positivity) (by
      have : (N : ℝ) = 2 * (n : ℝ) + 1 := by simp [N]
      nlinarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])) (norm_entry_le_maxNorm _ z0 z0)
  have htv : tvDist (schrodingerJoint N ρ U₀) (schrodingerJoint N ρ U₁) = 2 / 9 := by
    rw [tvDist_def, l1Norm_def, hP₀, hP₁]
    dsimp only [N]
    simp_rw [Matrix.sub_apply, sum_fin_split]
    simp only [liftedJointTarget, Matrix.of_apply, actBotEquiv_symm_act, actBotEquiv_symm_bot,
      sub_self, abs_zero, sum_const_zero, add_zero, Fin.sum_univ_two, ← sum_add_distrib]
    have h4 (a : ℝ) : |a| + |a| + (|a| + |a|) = 4 * |a| := by ring
    have hrow_sum (y : Fin n) :
        ∑ x : Fin n, |counterexampleScaling n δ y x - counterexampleScaling n δ' y x| = 4 / 9 := by
      rw [sum_eq_add_cycNext hn _ y fun x h1 h2 ↦ by
        rw [counterexampleScaling_zero_of_ne hn δ h1 h2.symm,
          counterexampleScaling_zero_of_ne hn δ' h1 h2.symm, sub_self, abs_zero],
        counterexampleScaling_cycNext hn δ rfl, counterexampleScaling_cycNext hn δ' rfl]
      simp only [counterexampleScaling, Matrix.of_apply, ↓reduceIte, ht0, ht1]
      norm_num
    rw [sum_congr rfl (g := fun _ ↦ (n : ℝ)⁻¹ * (4 / 9)) fun y _ ↦ by
      rw [← hrow_sum y, mul_sum]; refine sum_congr rfl fun x _ ↦ ?_
      rw [h4, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]; ring,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0]; ring
  have hblk_iff (I J : Finset (Fin N)) : IsBlock U₀ I J ↔ IsBlock U₁ I J :=
    ⟨fun ⟨hI, hJ, h0⟩ ↦ ⟨hI, hJ, fun i j ↦ ⟨fun hi hj ↦ (hsupp j i).mp ((h0 i j).1 hi hj),
      fun hi hj ↦ (hsupp j i).mp ((h0 i j).2 hi hj)⟩⟩,
     fun ⟨hI, hJ, h1⟩ ↦ ⟨hI, hJ, fun i j ↦ ⟨fun hi hj ↦ (hsupp j i).mpr ((h1 i j).1 hi hj),
      fun hi hj ↦ (hsupp j i).mpr ((h1 i j).2 hi hj)⟩⟩⟩
  exact ⟨liftedState_isDensityMatrix (by omega), liftedUnitary_mem_unitaryGroup hn (by nlinarith),
    liftedUnitary_mem_unitaryGroup hn (by nlinarith), liftedUnitary_conj_liftedState hn δ,
    liftedUnitary_conj_liftedState hn δ', hsupp,
    fun I J ↦ ⟨fun ⟨hb, hm⟩ ↦ ⟨(hblk_iff I J).mp hb, fun I' J' hb' ↦
      hm I' J' ((hblk_iff I' J').mpr hb')⟩, fun ⟨hb, hm⟩ ↦ ⟨(hblk_iff I J).mpr hb,
      fun I' J' hb' ↦ hm I' J' ((hblk_iff I' J').mp hb')⟩⟩, hU_norm, hP_norm, htv⟩

/-- Perturbing `liftedState n` via `depolarizedState` yields a density matrix with strictly positive
Born marginals on which the exponential sensitivity of `schrodingerJoint` persists. -/
theorem exists_pos_bornMarginal_schrodingerJoint_instability {n : ℕ} (hn : 2 ≤ n) :
    let N := 2 * n + 1
    ∃ ρ' U₀ U₁ : Matrix (Fin N) (Fin N) ℂ,
      ρ'.IsDensityMatrix ∧ (∀ i : Fin N, 0 < bornMarginal ρ' i) ∧
      U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ ∧ U₁ ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
      (∀ I J : Finset (Fin N), IsMinimalBlock U₀ I J ↔ IsMinimalBlock U₁ I J) ∧
      maxNorm (U₀ - U₁) < (2 : ℝ)⁻¹ ^ n ∧
      (10 * (N : ℝ))⁻¹ < maxNorm (schrodingerJoint N ρ' U₀ - schrodingerJoint N ρ' U₁) := by
  intro N; have : NeZero N := ⟨by omega⟩
  let δ : ℝ := (2 : ℝ)⁻¹ ^ n; let δ' : ℝ := (2 : ℝ)⁻¹ ^ (3 * n)
  let ρ := liftedState n; let U₀ := liftedUnitary n δ; let U₁ := liftedUnitary n δ'
  obtain ⟨hρ, hU₀, hU₁, -, -, -, hmin, hU_dist, hP_dist, -⟩ := schrodingerJoint_instability hn
  obtain ⟨⟨j₀, i₀⟩, -, hsup⟩ := exists_mem_eq_sup' univ_nonempty
    fun p : Fin N × Fin N ↦ ‖(schrodingerJoint N ρ U₀ - schrodingerJoint N ρ U₁) p.1 p.2‖
  have hji_gt :
      (10 * (N : ℝ))⁻¹ < ‖(schrodingerJoint N ρ U₀ - schrodingerJoint N ρ U₁) j₀ i₀‖ :=
    hsup ▸ hP_dist
  have hseq : Tendsto (fun k : ℕ ↦ ((k + 2 : ℝ)⁻¹)) atTop (nhdsWithin 0 (Set.Ioo 0 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun k ↦
        ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩)
  have hlim0 := tendsto_pi_nhds.mp
    (tendsto_pi_nhds.mp ((tendsto_schrodingerJoint_depolarized N hρ hU₀).comp hseq) j₀) i₀
  have hlim1 := tendsto_pi_nhds.mp
    (tendsto_pi_nhds.mp ((tendsto_schrodingerJoint_depolarized N hρ hU₁).comp hseq) j₀) i₀
  obtain ⟨k, hk⟩ := (((hlim0.sub hlim1).norm).eventually (Ioi_mem_nhds hji_gt)).exists
  let ε : ℝ := (k + 2 : ℝ)⁻¹
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  dsimp only [Function.comp_apply] at hk
  rw [← Matrix.sub_apply] at hk
  exact ⟨depolarizedState ρ ε, U₀, U₁, isDensityMatrix_depolarizedState hρ hε0.le hε1,
    bornMarginal_depolarizedState_pos hρ hε0 hε1, hU₀, hU₁, hmin, hU_dist,
    lt_of_lt_of_le hk (norm_entry_le_maxNorm _ j₀ i₀)⟩

end QuantumLift

/-! ### Unconditional non-robustness of Schrödinger's hidden-variable theory -/

section MainNoGo

private lemma exists_nat_poly_eval_le_two_pow (s : Polynomial ℝ) :
    ∃ n : ℕ, 2 ≤ n ∧ s.eval ((2 * n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
  let q : Polynomial ℝ := s.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1)
  have hlim : Tendsto (fun n : ℕ ↦ q.eval (n : ℝ) / (2 : ℝ) ^ n) atTop (nhds 0) := by
    have hpow := tendsto_pow_const_div_const_pow_of_one_lt q.natDegree (by norm_num : (1 : ℝ) < 2)
    refine squeeze_zero_norm' ?_ (by simpa using hpow.const_mul (q.sum fun _ a ↦ |a|))
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) n),
      ← mul_div_assoc, Polynomial.eval_eq_sum]
    refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
    rw [Polynomial.sum, sum_mul]
    exact sum_le_sum fun i hi ↦ by
      dsimp only; rw [abs_mul, abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ n) i)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hn_ge (Polynomial.le_natDegree_of_mem_supp i hi))
        (abs_nonneg _)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max N₀ 2, le_max_right _ _, ?_⟩
  have hlt := hN₀ (max N₀ 2) (le_max_left _ _); rw [div_lt_one (by positivity)] at hlt
  have hq : q.eval ((max N₀ 2 : ℕ) : ℝ) = s.eval ((2 * max N₀ 2 + 1 : ℕ) : ℝ) := by
    simp [q, Polynomial.eval_comp]
  linarith

/-- Any hidden-variable theory whose joint distribution agrees with `schrodingerJoint` on states
with strictly positive Born marginals fails `IsBlockRobust`. -/
theorem not_isBlockRobust_of_jointDist_eq_pos_bornMarginal (S : HiddenVariableTheory)
    (hS : ∀ (N : ℕ) [NeZero N] (ρ U : Matrix (Fin N) (Fin N) ℂ),
      ρ.IsDensityMatrix → (∀ i : Fin N, 0 < bornMarginal ρ i) →
      U ∈ Matrix.unitaryGroup (Fin N) ℂ → S.jointDist N ρ U = schrodingerJoint N ρ U) :
    ¬ IsBlockRobust S := by
  intro hrob; let r : Polynomial ℝ := Polynomial.C 10 * Polynomial.X
  obtain ⟨s, hs, hbound⟩ := hrob r fun N hN ↦ by
    have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN; simp [r]; linarith
  obtain ⟨n, hn, hs_le⟩ := exists_nat_poly_eval_le_two_pow s
  let N := 2 * n + 1; have : NeZero N := ⟨by omega⟩
  obtain ⟨ρ', U₀, U₁, hρ', hpos, hU₀, hU₁, hmin, hU_dist, hP_dist⟩ :=
    exists_pos_bornMarginal_schrodingerJoint_instability hn
  have hs_pos : 0 < s.eval (N : ℝ) := hs N (by omega)
  have hP_le := hbound N ρ' ρ' U₀ U₁ hρ' hρ' hU₀ hU₁ hmin
    (maxNorm_le fun _ _ ↦ by
      rw [sub_self, Matrix.zero_apply, norm_zero]; exact inv_nonneg.mpr hs_pos.le)
    ((le_of_lt hU_dist).trans ((inv_pow (2 : ℝ) n).symm ▸ inv_anti₀ hs_pos hs_le))
  rw [hS N ρ' U₀ hρ' hpos hU₀, hS N ρ' U₁ hρ' hpos hU₁] at hP_le
  simp only [r, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hP_le; linarith

/-- Any hidden-variable theory whose joint distribution agrees with `schrodingerJoint` on states
with strictly positive Born marginals fails `IsRobust`. -/
theorem not_isRobust_of_jointDist_eq_pos_bornMarginal (S : HiddenVariableTheory)
    (hS : ∀ (N : ℕ) [NeZero N] (ρ U : Matrix (Fin N) (Fin N) ℂ),
      ρ.IsDensityMatrix → (∀ i : Fin N, 0 < bornMarginal ρ i) →
      U ∈ Matrix.unitaryGroup (Fin N) ℂ → S.jointDist N ρ U = schrodingerJoint N ρ U) :
    ¬ IsRobust S :=
  fun h ↦ not_isBlockRobust_of_jointDist_eq_pos_bornMarginal S hS h.isBlockRobust

/-- Any hidden-variable theory whose joint distribution agrees with `schrodingerJoint` fails
`IsBlockRobust`. -/
theorem not_isBlockRobust_schrodingerTheory (S : HiddenVariableTheory)
    (hS : ∀ (N : ℕ) [NeZero N] (ρ U : Matrix (Fin N) (Fin N) ℂ),
      ρ.IsDensityMatrix → U ∈ Matrix.unitaryGroup (Fin N) ℂ →
      S.jointDist N ρ U = schrodingerJoint N ρ U) : ¬ IsBlockRobust S :=
  not_isBlockRobust_of_jointDist_eq_pos_bornMarginal S fun N _ ρ U hρ _ hU ↦ hS N ρ U hρ hU

/-- Any hidden-variable theory whose joint distribution agrees with `schrodingerJoint` fails
`IsRobust`. -/
theorem not_isRobust_schrodingerTheory (S : HiddenVariableTheory)
    (hS : ∀ (N : ℕ) [NeZero N] (ρ U : Matrix (Fin N) (Fin N) ℂ),
      ρ.IsDensityMatrix → U ∈ Matrix.unitaryGroup (Fin N) ℂ →
      S.jointDist N ρ U = schrodingerJoint N ρ U) : ¬ IsRobust S :=
  fun h ↦ not_isBlockRobust_schrodingerTheory S hS h.isBlockRobust

/-- Any hidden-variable theory whose transition matrix equals `schrodingerTheory` on states with
strictly positive Born marginals fails `IsBlockRobust`. -/
theorem not_isBlockRobust_of_trans_eq_schrodingerTheory (S : HiddenVariableTheory)
    (hS : ∀ (N : ℕ) [NeZero N] (ρ U : Matrix (Fin N) (Fin N) ℂ),
      ρ.IsDensityMatrix → (∀ i : Fin N, 0 < bornMarginal ρ i) →
      U ∈ Matrix.unitaryGroup (Fin N) ℂ → S.trans N ρ U = schrodingerTheory N ρ U) :
    ¬ IsBlockRobust S :=
  not_isBlockRobust_of_jointDist_eq_pos_bornMarginal S fun N _ ρ U hρ hpos hU ↦ by
    ext j i
    rw [HiddenVariableTheory.jointDist_apply, hS N ρ U hρ hpos hU, ← Matrix.mul_diagonal,
      schrodingerTheory_mul_diagonal N hρ hU]

/-- Any hidden-variable theory whose transition matrix equals `schrodingerTheory` on states with
strictly positive Born marginals fails `IsRobust`. -/
theorem not_isRobust_of_trans_eq_schrodingerTheory (S : HiddenVariableTheory)
    (hS : ∀ (N : ℕ) [NeZero N] (ρ U : Matrix (Fin N) (Fin N) ℂ),
      ρ.IsDensityMatrix → (∀ i : Fin N, 0 < bornMarginal ρ i) →
      U ∈ Matrix.unitaryGroup (Fin N) ℂ → S.trans N ρ U = schrodingerTheory N ρ U) :
    ¬ IsRobust S :=
  fun h ↦ not_isBlockRobust_of_trans_eq_schrodingerTheory S hS h.isBlockRobust

/-- Unconditional failure of `IsBlockRobust` for `schrodingerHiddenVariableTheory`. -/
theorem not_isBlockRobust_schrodingerHiddenVariableTheory :
    ¬ IsBlockRobust schrodingerHiddenVariableTheory :=
  not_isBlockRobust_schrodingerTheory schrodingerHiddenVariableTheory
    fun N _ _ _ hρ hU ↦ schrodingerHiddenVariableTheory_jointDist N hρ hU

/-- Unconditional failure of `IsRobust` for `schrodingerHiddenVariableTheory`. -/
theorem not_isRobust_schrodingerHiddenVariableTheory :
    ¬ IsRobust schrodingerHiddenVariableTheory :=
  fun h ↦ not_isBlockRobust_schrodingerHiddenVariableTheory h.isBlockRobust

end MainNoGo

end Papers.arxiv_2609_14519
