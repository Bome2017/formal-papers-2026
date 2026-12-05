module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, Leo Rebholz, "On a blended
   Anderson / NGMRES acceleration for the Navier-Stokes Picard iteration: convergence analysis
   and adaptive depth selection", arXiv:2605.17664, https://arxiv.org/abs/2605.17664. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17664.GeneralDepth

/-!
# Counterexample to the Omitted Sign in the General-Depth Difference Identity

Explicit two-dimensional contractive steady Navier–Stokes `AAg(4)` trajectory (`M = 1`, `ν = 1`,
`F = 1 / 4`, `κ = 1 / 4 < 1`) demonstrating that replacing the leading minus sign on the tail
terms `(1 - α_{k+1} - ... - α_j) ẽ_j` (`j < k - 1`) in the general-depth difference identity
with a plus sign fails strictly at step `k = 5`, `j = 3` (`i = 3`), proved under standard Lean
axioms.

## Main declarations

- `exists_counterexample_ilemma_plus_sign`: explicit constrained `AAg(4)` trajectory counterexample
  refuting the `+` sign variant of Lemma `\ref{ilemma}`.

## Source correspondence

- `Modified_AA_NSE.tex` (`arXiv:2605.17664`, Section 3.2,
  Lemma 3.2 `\label{ilemma}`, lines 450–451, and Appendix lines 1112–1113).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_17664

open TauCeti.PDE

section SignCounterexample

private def ceA : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y ↦ x 0 * y 0 + x 1 * y 1)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

private def ceBStar : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun x y ↦ { toFun z := x 0 * (-y 1 * z 0 + y 0 * z 1)
                 map_add' _ _ := by simp; ring, map_smul' _ _ := by simp; ring })
    (fun _ _ _ ↦ by ext _; simp; ring) (fun _ _ _ ↦ by ext _; simp; ring)
    (fun _ _ _ ↦ by ext _; simp; ring) (fun _ _ _ ↦ by ext _; simp; ring)

private def ceF : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  { toFun z := (1 / 4 : ℝ) * z 1, map_add' _ _ := by simp; ring, map_smul' _ _ := by simp; ring }

private theorem ceIsInner : IsInnerProductForm ceA := by
  refine ⟨fun x y ↦ by dsimp [ceA]; ring, fun x hx ↦ ?_⟩
  dsimp [ceA]; by_contra hle; push Not at hle
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact hx (by ext i; fin_cases i <;> assumption)

private theorem ceSkew (w v : Fin 2 → ℝ) : ceBStar w v v = 0 := by dsimp [ceBStar]; ring

private theorem ceFormNorm_eq (v : Fin 2 → ℝ) : formNorm ceA v = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  rw [formNorm_def]; dsimp [ceA]; congr 1; ring

private theorem ceBBound (x y z : Fin 2 → ℝ) :
    |ceBStar x y z| ≤ 1 * formNorm ceA x * formNorm ceA y * formNorm ceA z := by
  dsimp [ceBStar]; rw [ceFormNorm_eq, ceFormNorm_eq, ceFormNorm_eq, one_mul]
  have hx : x 0 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hyz : (-y 1 * z 0 + y 0 * z 1) ^ 2 ≤ (y 0 ^ 2 + y 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2) := by
    nlinarith [sq_nonneg (y 0 * z 0 + y 1 * z 1)]
  have hsq : |x 0 * (-y 1 * z 0 + y 0 * z 1)| ^ 2 ≤ (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) *
      Real.sqrt (y 0 ^ 2 + y 1 ^ 2) * Real.sqrt (z 0 ^ 2 + z 1 ^ 2)) ^ 2 := by
    simp only [mul_pow, sq_abs, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    nlinarith [mul_le_mul hx hyz (sq_nonneg _) (by positivity)]
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)

private theorem ceFBound (χ : Fin 2 → ℝ) : |ceF χ| ≤ (1 / 4 : ℝ) * formNorm ceA χ := by
  dsimp [ceF]; rw [abs_mul, abs_of_nonneg (by norm_num), ceFormNorm_eq]
  have hle : |χ 1| ≤ Real.sqrt (χ 0 ^ 2 + χ 1 ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (χ 0)])
  exact mul_le_mul_of_nonneg_left hle (by norm_num)

private def ceRiesz (φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) : Fin 2 → ℝ := ![φ ![1, 0], φ ![0, 1]]

private theorem ceDualFormNorm_eq (φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) :
    dualFormNorm ceA φ = formNorm ceA (ceRiesz φ) := by
  have h : φ = ceA (ceRiesz φ) := LinearMap.ext fun z ↦ by
    conv_lhs => rw [show z = z 0 • ![1, 0] + z 1 • ![0, 1] by ext i; fin_cases i <;> simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; simp [ceA, ceRiesz]; ring
  conv_lhs => rw [h]; exact dualFormNorm_apply_left ceIsInner (ceRiesz φ)

private theorem ceRiesz_add (φ ψ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) :
    ceRiesz (φ + ψ) = ceRiesz φ + ceRiesz ψ := by ext i; fin_cases i <;> simp [ceRiesz]
private theorem ceRiesz_smul (c : ℝ) (φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) :
    ceRiesz (c • φ) = c • ceRiesz φ := by ext i; fin_cases i <;> simp [ceRiesz]

private theorem ceMin_two_vec (r₁ r₀ : Fin 2 → ℝ) (hd : r₁ - r₀ ≠ 0) (t : ℝ)
    (ht : t = (r₁ 0 * (r₁ 0 - r₀ 0) + r₁ 1 * (r₁ 1 - r₀ 1)) /
      ((r₁ 0 - r₀ 0) ^ 2 + (r₁ 1 - r₀ 1) ^ 2)) (α' : Fin 2 → ℝ) (hα' : IsAffineWeight α') :
    formNorm ceA ((1 - t) • r₁ + t • r₀) ^ 2 ≤ formNorm ceA (α' 0 • r₁ + α' 1 • r₀) ^ 2 := by
  have hdd : (r₁ 0 - r₀ 0) ^ 2 + (r₁ 1 - r₀ 1) ^ 2 ≠ 0 := by
    have hp := ceIsInner.apply_self_pos hd; dsimp [ceA] at hp; nlinarith
  have hsum : α' 0 + α' 1 = 1 := by simpa [isAffineWeight_iff, Fin.sum_univ_two] using hα'
  have hq (s : ℝ) : formNorm ceA ((1 - s) • r₁ + s • r₀) ^ 2 =
      ((1 - s) * r₁ 0 + s * r₀ 0) ^ 2 + ((1 - s) * r₁ 1 + s * r₀ 1) ^ 2 := by
    rw [formNorm_sq ceIsInner]; dsimp [ceA]; ring
  rw [show α' 0 = 1 - α' 1 by linarith, hq (α' 1), hq t]
  have hid : (((1 - α' 1) * r₁ 0 + α' 1 * r₀ 0) ^ 2 + ((1 - α' 1) * r₁ 1 + α' 1 * r₀ 1) ^ 2) -
      (((1 - t) * r₁ 0 + t * r₀ 0) ^ 2 + ((1 - t) * r₁ 1 + t * r₀ 1) ^ 2) =
      (α' 1 - t) ^ 2 * ((r₁ 0 - r₀ 0) ^ 2 + (r₁ 1 - r₀ 1) ^ 2) := by rw [ht]; field_simp [hdd]; ring
  linarith [show 0 ≤ (α' 1 - t) ^ 2 * ((r₁ 0 - r₀ 0) ^ 2 + (r₁ 1 - r₀ 1) ^ 2) by positivity]

private def ceToVec (p : ℚ × ℚ) : Fin 2 → ℝ := ![(p.1 : ℝ), (p.2 : ℝ)]
private def ceQStepQ (x : ℚ) : ℚ × ℚ := let d := 4 * (1 + x * x); (x / d, 1 / d)
private def ceGVecQ (p : ℚ × ℚ) : ℚ × ℚ := (p.1 * (1 - p.2), p.2 + p.1 * p.1 - 1 / 4)
private def ceDetQ (v₀ v₁ v₂ : ℚ × ℚ) : ℚ :=
  (v₁.1 - v₀.1) * (v₂.2 - v₀.2) - (v₁.2 - v₀.2) * (v₂.1 - v₀.1)
private def ceCramerQ (v₀ v₁ v₂ : ℚ × ℚ) : ℚ × ℚ × ℚ :=
  let w₁ := (-v₀.1 * (v₂.2 - v₀.2) + v₀.2 * (v₂.1 - v₀.1)) / ceDetQ v₀ v₁ v₂
  let w₂ := ((v₁.1 - v₀.1) * (-v₀.2) - (v₁.2 - v₀.2) * (-v₀.1)) / ceDetQ v₀ v₁ v₂
  (1 - w₁ - w₂, w₁, w₂)
private def ceQu0Q : ℚ × ℚ := ceQStepQ 1
private def ceQu1Q : ℚ × ℚ := ceQStepQ ceQu0Q.1
private def ceG0Q : ℚ × ℚ := ceGVecQ ceQu0Q
private def ceG1Q : ℚ × ℚ := ceGVecQ ceQu1Q
private def ceT1Q : ℚ := (ceG1Q.1 * (ceG1Q.1 - ceG0Q.1) + ceG1Q.2 * (ceG1Q.2 - ceG0Q.2)) /
  ((ceG1Q.1 - ceG0Q.1) ^ 2 + (ceG1Q.2 - ceG0Q.2) ^ 2)
private def ceU2Q : ℚ × ℚ :=
  ((1 - ceT1Q) * ceQu1Q.1 + ceT1Q * ceQu0Q.1, (1 - ceT1Q) * ceQu1Q.2 + ceT1Q * ceQu0Q.2)
private def ceQu2Q : ℚ × ℚ := ceQStepQ ceU2Q.1
private def ceG2Q : ℚ × ℚ := ceGVecQ ceQu2Q
private def ceWQ : ℚ × ℚ × ℚ := ceCramerQ ceG2Q ceG1Q ceG0Q
private def ceU3Q : ℚ × ℚ := (ceWQ.1 * ceQu2Q.1 + ceWQ.2.1 * ceQu1Q.1 + ceWQ.2.2 * ceQu0Q.1,
  ceWQ.1 * ceQu2Q.2 + ceWQ.2.1 * ceQu1Q.2 + ceWQ.2.2 * ceQu0Q.2)
private def ceQu3Q : ℚ × ℚ := ceQStepQ ceU3Q.1
private def ceG3Q : ℚ × ℚ := ceGVecQ ceQu3Q
private def ceBQ : ℚ × ℚ × ℚ := ceCramerQ ceG3Q ceG2Q ceG1Q

private theorem cePicard_toVec (p : ℚ × ℚ) :
    oseenPicardMap ceIsInner one_pos ceSkew ceF (ceToVec p) = ceToVec (ceQStepQ p.1) := by
  symm; refine eq_oseenPicardMap_of_isOseenPicardStep ceIsInner one_pos ceSkew fun z ↦ ?_
  have hd : 4 * (1 + (p.1 : ℝ) * (p.1 : ℝ)) ≠ 0 := by nlinarith [mul_self_nonneg (p.1 : ℝ)]
  rw [one_mul]; dsimp [ceA, ceBStar, ceF]
  simp only [ceToVec, ceQStepQ, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_div,
    Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat]
  field_simp [hd]; ring

private theorem ceRiesz_g_toVec (p : ℚ × ℚ) :
    ceRiesz (nsNonlinearResidual ceA ceBStar 1 ceF (ceToVec p)) = ceToVec (ceGVecQ p) := by
  ext i; fin_cases i
  · simp [ceRiesz, nsNonlinearResidual_apply, ceA, ceBStar, ceF, ceToVec, ceGVecQ]; ring
  · simp [ceRiesz, nsNonlinearResidual_apply, ceA, ceBStar, ceF, ceToVec, ceGVecQ]

private def ceUPre : ℕ → Fin 2 → ℝ
  | 0 => ceToVec (1, 0) | 1 => ceToVec ceQu0Q | 2 => ceToVec ceU2Q | _ => ceToVec ceU3Q

private def ceAlpha0 : ∀ k : ℕ, Fin (min k 4 + 1) → ℝ
  | 0 => ![1]
  | 1 => ![1 - (ceT1Q : ℝ), (ceT1Q : ℝ)]
  | 2 => ![(ceWQ.1 : ℝ), (ceWQ.2.1 : ℝ), (ceWQ.2.2 : ℝ)]
  | 3 => ![0, (ceWQ.1 : ℝ), (ceWQ.2.1 : ℝ), (ceWQ.2.2 : ℝ)]
  | 4 => ![0, 0, (ceWQ.1 : ℝ), (ceWQ.2.1 : ℝ), (ceWQ.2.2 : ℝ)]
  | 5 => ![(ceBQ.1 : ℝ), 0, 0, (ceBQ.2.1 : ℝ), (ceBQ.2.2 : ℝ)]
  | _ => fun j ↦ if j.1 = 0 then 1 else 0

private def ceU0 (n : ℕ) : Fin 2 → ℝ :=
  if n = 6 then aagConsStep (oseenPicardMap ceIsInner one_pos ceSkew ceF) ceUPre 4 5 (ceAlpha0 5)
  else ceUPre n

private theorem ceCramerQ_spec (v₀ v₁ v₂ : ℚ × ℚ) (hdet : ceDetQ v₀ v₁ v₂ ≠ 0) :
    let w := ceCramerQ v₀ v₁ v₂
    w.1 + w.2.1 + w.2.2 = 1 ∧
      (w.1 : ℝ) • ceToVec v₀ + (w.2.1 : ℝ) • ceToVec v₁ + (w.2.2 : ℝ) • ceToVec v₂ = 0 := by
  have hx : (ceCramerQ v₀ v₁ v₂).1 * v₀.1 + (ceCramerQ v₀ v₁ v₂).2.1 * v₁.1 +
      (ceCramerQ v₀ v₁ v₂).2.2 * v₂.1 = 0 := by
    dsimp [ceCramerQ]; field_simp [hdet]; dsimp [ceDetQ]; ring
  have hy : (ceCramerQ v₀ v₁ v₂).1 * v₀.2 + (ceCramerQ v₀ v₁ v₂).2.1 * v₁.2 +
      (ceCramerQ v₀ v₁ v₂).2.2 * v₂.2 = 0 := by
    dsimp [ceCramerQ]; field_simp [hdet]; dsimp [ceDetQ]; ring
  refine ⟨by dsimp [ceCramerQ]; ring, ?_⟩
  ext i; fin_cases i
  · simpa [ceToVec] using (by exact_mod_cast hx :
      ((ceCramerQ v₀ v₁ v₂).1 : ℝ) * v₀.1 + ((ceCramerQ v₀ v₁ v₂).2.1 : ℝ) * v₁.1 +
        ((ceCramerQ v₀ v₁ v₂).2.2 : ℝ) * v₂.1 = 0)
  · simpa [ceToVec] using (by exact_mod_cast hy :
      ((ceCramerQ v₀ v₁ v₂).1 : ℝ) * v₀.2 + ((ceCramerQ v₀ v₁ v₂).2.1 : ℝ) * v₁.2 +
        ((ceCramerQ v₀ v₁ v₂).2.2 : ℝ) * v₂.2 = 0)

private theorem ceConsMin_of_riesz_zero {k : ℕ} {αk : Fin (min k 4 + 1) → ℝ}
    (hsum : IsAffineWeight αk)
    (h0 : ceRiesz (aagConstrainedResidualComb (nsNonlinearResidual ceA ceBStar 1 ceF)
      (oseenPicardMap ceIsInner one_pos ceSkew ceF) ceU0 4 k αk) = 0) :
    IsAAgConsDualMinimizer ceA (nsNonlinearResidual ceA ceBStar 1 ceF)
      (oseenPicardMap ceIsInner one_pos ceSkew ceF) ceU0 4 k αk :=
  (isAAgConsDualMinimizer_iff).mpr ⟨hsum, fun _ _ ↦ by
    rw [ceDualFormNorm_eq, h0, formNorm_zero, sq, zero_mul]; exact sq_nonneg _⟩

private theorem sum_fin1 {M : Type*} [AddCommMonoid M] {n : ℕ} (h : n = 1) (f : Fin n → M) :
    ∑ i, f i = f ⟨0, by omega⟩ := by subst h; simp
private theorem sum_fin2 {M : Type*} [AddCommMonoid M] {n : ℕ} (h : n = 2) (f : Fin n → M) :
    ∑ i, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by subst h; rw [Fin.sum_univ_two]; rfl
private theorem sum_fin3 {M : Type*} [AddCommMonoid M] {n : ℕ} (h : n = 3) (f : Fin n → M) :
    ∑ i, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  subst h; rw [Fin.sum_univ_three]; rfl
private theorem sum_fin4 {M : Type*} [AddCommMonoid M] {n : ℕ} (h : n = 4) (f : Fin n → M) :
    ∑ i, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  subst h; rw [Fin.sum_univ_four]; rfl
private theorem sum_fin5 {M : Type*} [AddCommMonoid M] {n : ℕ} (h : n = 5) (f : Fin n → M) :
    ∑ i, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
      f ⟨4, by omega⟩ := by subst h; rw [Fin.sum_univ_five]; rfl

private theorem cePrefix_steps : ∀ k < 6,
    IsAAgConsDualMinimizer ceA (nsNonlinearResidual ceA ceBStar 1 ceF)
      (oseenPicardMap ceIsInner one_pos ceSkew ceF) ceU0 4 k (ceAlpha0 k) ∧
    ceU0 (k + 1) = aagConsStep (oseenPicardMap ceIsInner one_pos ceSkew ceF) ceU0 4 k
      (ceAlpha0 k) := by
  have hw_det : ceDetQ ceG2Q ceG1Q ceG0Q ≠ 0 := by
    norm_num [ceDetQ, ceG2Q, ceG1Q, ceG0Q, ceGVecQ, ceQu2Q, ceU2Q, ceT1Q, ceQu1Q, ceQu0Q, ceQStepQ]
  have hb_det : ceDetQ ceG3Q ceG2Q ceG1Q ≠ 0 := by
    norm_num [ceDetQ, ceG3Q, ceG2Q, ceG1Q, ceG0Q, ceGVecQ, ceQu3Q, ceU3Q, ceWQ, ceCramerQ,
      ceQu2Q, ceU2Q, ceT1Q, ceQu1Q, ceQu0Q, ceQStepQ]
  obtain ⟨hw_sum, hw_zero⟩ := ceCramerQ_spec ceG2Q ceG1Q ceG0Q hw_det
  obtain ⟨hb_sum, hb_zero⟩ := ceCramerQ_spec ceG3Q ceG2Q ceG1Q hb_det
  change ceWQ.1 + ceWQ.2.1 + ceWQ.2.2 = 1 at hw_sum
  change (ceWQ.1 : ℝ) • ceToVec ceG2Q + (ceWQ.2.1 : ℝ) • ceToVec ceG1Q +
    (ceWQ.2.2 : ℝ) • ceToVec ceG0Q = 0 at hw_zero
  change ceBQ.1 + ceBQ.2.1 + ceBQ.2.2 = 1 at hb_sum
  change (ceBQ.1 : ℝ) • ceToVec ceG3Q + (ceBQ.2.1 : ℝ) • ceToVec ceG2Q +
    (ceBQ.2.2 : ℝ) • ceToVec ceG1Q = 0 at hb_zero
  have hG0 : ceGVecQ ceQu0Q = ceG0Q := rfl; have hG1 : ceGVecQ ceQu1Q = ceG1Q := rfl
  have hG2 : ceGVecQ ceQu2Q = ceG2Q := rfl; have hG3 : ceGVecQ ceQu3Q = ceG3Q := rfl
  have hu0 : ceU0 0 = ceToVec (1, 0) := by rw [ceU0, ite_eq_right_iff.mpr (by decide)]; rfl
  have hu1 : ceU0 1 = ceToVec ceQu0Q := by rw [ceU0, ite_eq_right_iff.mpr (by decide)]; rfl
  have hu2 : ceU0 2 = ceToVec ceU2Q := by rw [ceU0, ite_eq_right_iff.mpr (by decide)]; rfl
  have hu3 : ceU0 3 = ceToVec ceU3Q := by rw [ceU0, ite_eq_right_iff.mpr (by decide)]; rfl
  have hu4 : ceU0 4 = ceToVec ceU3Q := by rw [ceU0, ite_eq_right_iff.mpr (by decide)]; rfl
  have hu5 : ceU0 5 = ceToVec ceU3Q := by rw [ceU0, ite_eq_right_iff.mpr (by decide)]; rfl
  have hq0 : oseenPicardMap ceIsInner one_pos ceSkew ceF (ceU0 0) = ceToVec ceQu0Q := by
    rw [hu0]; exact cePicard_toVec (1, 0)
  have hq1 : oseenPicardMap ceIsInner one_pos ceSkew ceF (ceU0 1) = ceToVec ceQu1Q := by
    rw [hu1]; exact cePicard_toVec ceQu0Q
  have hq2 : oseenPicardMap ceIsInner one_pos ceSkew ceF (ceU0 2) = ceToVec ceQu2Q := by
    rw [hu2]; exact cePicard_toVec ceU2Q
  have hq3 : oseenPicardMap ceIsInner one_pos ceSkew ceF (ceU0 3) = ceToVec ceQu3Q := by
    rw [hu3]; exact cePicard_toVec ceU3Q
  have hq4 : oseenPicardMap ceIsInner one_pos ceSkew ceF (ceU0 4) = ceToVec ceQu3Q := by
    rw [hu4]; exact cePicard_toVec ceU3Q
  have hq5 : oseenPicardMap ceIsInner one_pos ceSkew ceF (ceU0 5) = ceToVec ceQu3Q := by
    rw [hu5]; exact cePicard_toVec ceU3Q
  intro k hk
  match k with
  | 0 =>
    refine ⟨(isAAgConsDualMinimizer_iff).mpr ⟨by simp [ceAlpha0, isAffineWeight_iff],
      fun α' hα' ↦ ?_⟩, ?_⟩
    · have hα'0 : α' ⟨0, by decide⟩ = 1 := by
        rw [isAffineWeight_iff, sum_fin1 (by decide)] at hα'; exact hα'
      have hα'_eq : α' = ceAlpha0 0 := funext fun i ↦ by
        obtain rfl : i = ⟨0, by decide⟩ := Fin.ext (by have := i.2; omega)
        exact hα'0
      rw [hα'_eq]
    · rw [aagConsStep_apply, sum_fin1 (by decide), show (0 : ℕ) - 0 = 0 by decide, hu1, hq0]
      change ceToVec ceQu0Q = ceAlpha0 0 ⟨0, by decide⟩ • ceToVec ceQu0Q
      have ha : ceAlpha0 0 ⟨0, by decide⟩ = 1 := rfl
      rw [ha, one_smul]
  | 1 =>
    refine ⟨(isAAgConsDualMinimizer_iff).mpr ⟨by
      rw [isAffineWeight_iff, sum_fin2 (by decide)]; simp [ceAlpha0], fun α' hα' ↦ ?_⟩, ?_⟩
    · have hne : ceG1Q.1 ≠ ceG0Q.1 := by
        norm_num [ceG1Q, ceG0Q, ceGVecQ, ceQu1Q, ceQu0Q, ceQStepQ]
      have hd : ceToVec ceG1Q - ceToVec ceG0Q ≠ 0 := fun h ↦ by
        have h0 : (ceG1Q.1 : ℝ) - ceG0Q.1 = 0 := by simpa [ceToVec] using congrFun h 0
        exact hne (sub_eq_zero.mp (by exact_mod_cast h0))
      have hcomb (w : Fin (min 1 4 + 1) → ℝ) :
          ceRiesz (aagConstrainedResidualComb (nsNonlinearResidual ceA ceBStar 1 ceF)
            (oseenPicardMap ceIsInner one_pos ceSkew ceF) ceU0 4 1 w) =
            w ⟨0, by decide⟩ • ceToVec ceG1Q + w ⟨1, by decide⟩ • ceToVec ceG0Q := by
        rw [aagConstrainedResidualComb_apply, sum_fin2 (by decide),
          show (1 : ℕ) - 0 = 1 by decide, show (1 : ℕ) - 1 = 0 by decide, hq1, hq0,
          ceRiesz_add, ceRiesz_smul, ceRiesz_smul, ceRiesz_g_toVec, ceRiesz_g_toVec, hG1, hG0]
      rw [ceDualFormNorm_eq, ceDualFormNorm_eq, hcomb, hcomb]
      simpa [ceAlpha0] using ceMin_two_vec (ceToVec ceG1Q) (ceToVec ceG0Q) hd (ceT1Q : ℝ)
        (by simp [ceToVec, ceT1Q]) ![α' ⟨0, by decide⟩, α' ⟨1, by decide⟩] (by
          rw [isAffineWeight_iff, Fin.sum_univ_two]
          rw [isAffineWeight_iff, sum_fin2 (by decide)] at hα'; exact hα')
    · rw [aagConsStep_apply, sum_fin2 (by decide), show (1 : ℕ) - 0 = 1 by decide,
        show (1 : ℕ) - 1 = 0 by decide, hu2, hq1, hq0]
      have ha0 : ceAlpha0 1 ⟨0, by decide⟩ = 1 - (ceT1Q : ℝ) := rfl
      have ha1 : ceAlpha0 1 ⟨1, by decide⟩ = (ceT1Q : ℝ) := rfl
      rw [ha0, ha1]; ext i; fin_cases i <;> simp [ceToVec, ceU2Q]
  | 2 =>
    refine ⟨ceConsMin_of_riesz_zero
      (by rw [isAffineWeight_iff, sum_fin3 (by decide)]
          change (ceWQ.1 : ℝ) + (ceWQ.2.1 : ℝ) + (ceWQ.2.2 : ℝ) = 1
          exact_mod_cast hw_sum)
      (by rw [aagConstrainedResidualComb_apply, sum_fin3 (by decide),
            show (2 : ℕ) - 0 = 2 by decide, show (2 : ℕ) - 1 = 1 by decide,
            show (2 : ℕ) - 2 = 0 by decide, hq2, hq1, hq0, ceRiesz_add, ceRiesz_add, ceRiesz_smul,
            ceRiesz_smul, ceRiesz_smul, ceRiesz_g_toVec, ceRiesz_g_toVec, ceRiesz_g_toVec,
            hG2, hG1, hG0]
          have ha0 : ceAlpha0 2 ⟨0, by decide⟩ = (ceWQ.1 : ℝ) := rfl
          have ha1 : ceAlpha0 2 ⟨1, by decide⟩ = (ceWQ.2.1 : ℝ) := rfl
          have ha2 : ceAlpha0 2 ⟨2, by decide⟩ = (ceWQ.2.2 : ℝ) := rfl
          rw [ha0, ha1, ha2]; exact hw_zero), ?_⟩
    rw [aagConsStep_apply, sum_fin3 (by decide), show (2 : ℕ) - 0 = 2 by decide,
      show (2 : ℕ) - 1 = 1 by decide, show (2 : ℕ) - 2 = 0 by decide, hu3, hq2, hq1, hq0]
    have ha0 : ceAlpha0 2 ⟨0, by decide⟩ = (ceWQ.1 : ℝ) := rfl
    have ha1 : ceAlpha0 2 ⟨1, by decide⟩ = (ceWQ.2.1 : ℝ) := rfl
    have ha2 : ceAlpha0 2 ⟨2, by decide⟩ = (ceWQ.2.2 : ℝ) := rfl
    rw [ha0, ha1, ha2]; ext i; fin_cases i <;> simp [ceToVec, ceU3Q]
  | 3 =>
    refine ⟨ceConsMin_of_riesz_zero
      (by rw [isAffineWeight_iff, sum_fin4 (by decide)]
          change 0 + (ceWQ.1 : ℝ) + (ceWQ.2.1 : ℝ) + (ceWQ.2.2 : ℝ) = 1
          rw [zero_add]; exact_mod_cast hw_sum)
      (by rw [aagConstrainedResidualComb_apply, sum_fin4 (by decide),
            show (3 : ℕ) - 0 = 3 by decide, show (3 : ℕ) - 1 = 2 by decide,
            show (3 : ℕ) - 2 = 1 by decide, show (3 : ℕ) - 3 = 0 by decide, hq3, hq2, hq1, hq0,
            ceRiesz_add, ceRiesz_add, ceRiesz_add, ceRiesz_smul, ceRiesz_smul, ceRiesz_smul,
            ceRiesz_smul, ceRiesz_g_toVec, ceRiesz_g_toVec, ceRiesz_g_toVec, ceRiesz_g_toVec,
            hG2, hG1, hG0]
          have ha0 : ceAlpha0 3 ⟨0, by decide⟩ = 0 := rfl
          have ha1 : ceAlpha0 3 ⟨1, by decide⟩ = (ceWQ.1 : ℝ) := rfl
          have ha2 : ceAlpha0 3 ⟨2, by decide⟩ = (ceWQ.2.1 : ℝ) := rfl
          have ha3 : ceAlpha0 3 ⟨3, by decide⟩ = (ceWQ.2.2 : ℝ) := rfl
          rw [ha0, ha1, ha2, ha3, zero_smul, zero_add]; exact hw_zero), ?_⟩
    rw [aagConsStep_apply, sum_fin4 (by decide), show (3 : ℕ) - 0 = 3 by decide,
      show (3 : ℕ) - 1 = 2 by decide, show (3 : ℕ) - 2 = 1 by decide,
      show (3 : ℕ) - 3 = 0 by decide, hu4, hq3, hq2, hq1, hq0]
    have ha0 : ceAlpha0 3 ⟨0, by decide⟩ = 0 := rfl
    have ha1 : ceAlpha0 3 ⟨1, by decide⟩ = (ceWQ.1 : ℝ) := rfl
    have ha2 : ceAlpha0 3 ⟨2, by decide⟩ = (ceWQ.2.1 : ℝ) := rfl
    have ha3 : ceAlpha0 3 ⟨3, by decide⟩ = (ceWQ.2.2 : ℝ) := rfl
    rw [ha0, ha1, ha2, ha3, zero_smul, zero_add]
    ext i; fin_cases i <;> simp [ceToVec, ceU3Q]
  | 4 =>
    refine ⟨ceConsMin_of_riesz_zero
      (by rw [isAffineWeight_iff, sum_fin5 (by decide)]
          change 0 + 0 + (ceWQ.1 : ℝ) + (ceWQ.2.1 : ℝ) + (ceWQ.2.2 : ℝ) = 1
          rw [add_zero, zero_add]; exact_mod_cast hw_sum)
      (by rw [aagConstrainedResidualComb_apply, sum_fin5 (by decide),
            show (4 : ℕ) - 0 = 4 by decide, show (4 : ℕ) - 1 = 3 by decide,
            show (4 : ℕ) - 2 = 2 by decide, show (4 : ℕ) - 3 = 1 by decide,
            show (4 : ℕ) - 4 = 0 by decide, hq4, hq3, hq2, hq1, hq0]
          simp only [ceRiesz_add, ceRiesz_smul, ceRiesz_g_toVec, hG2, hG1, hG0]
          have ha0 : ceAlpha0 4 ⟨0, by decide⟩ = 0 := rfl
          have ha1 : ceAlpha0 4 ⟨1, by decide⟩ = 0 := rfl
          have ha2 : ceAlpha0 4 ⟨2, by decide⟩ = (ceWQ.1 : ℝ) := rfl
          have ha3 : ceAlpha0 4 ⟨3, by decide⟩ = (ceWQ.2.1 : ℝ) := rfl
          have ha4 : ceAlpha0 4 ⟨4, by decide⟩ = (ceWQ.2.2 : ℝ) := rfl
          rw [ha0, ha1, ha2, ha3, ha4, zero_smul, zero_add, zero_add]; exact hw_zero), ?_⟩
    rw [aagConsStep_apply, sum_fin5 (by decide), show (4 : ℕ) - 0 = 4 by decide,
      show (4 : ℕ) - 1 = 3 by decide, show (4 : ℕ) - 2 = 2 by decide,
      show (4 : ℕ) - 3 = 1 by decide, show (4 : ℕ) - 4 = 0 by decide, hu5, hq4, hq3, hq2, hq1, hq0]
    have ha0 : ceAlpha0 4 ⟨0, by decide⟩ = 0 := rfl
    have ha1 : ceAlpha0 4 ⟨1, by decide⟩ = 0 := rfl
    have ha2 : ceAlpha0 4 ⟨2, by decide⟩ = (ceWQ.1 : ℝ) := rfl
    have ha3 : ceAlpha0 4 ⟨3, by decide⟩ = (ceWQ.2.1 : ℝ) := rfl
    have ha4 : ceAlpha0 4 ⟨4, by decide⟩ = (ceWQ.2.2 : ℝ) := rfl
    rw [ha0, ha1, ha2, ha3, ha4, zero_smul, zero_add, zero_add]
    ext i; fin_cases i <;> simp [ceToVec, ceU3Q]
  | 5 =>
    refine ⟨ceConsMin_of_riesz_zero
      (by rw [isAffineWeight_iff, sum_fin5 (by decide)]
          change (ceBQ.1 : ℝ) + 0 + 0 + (ceBQ.2.1 : ℝ) + (ceBQ.2.2 : ℝ) = 1
          rw [add_zero, add_zero]; exact_mod_cast hb_sum)
      (by rw [aagConstrainedResidualComb_apply, sum_fin5 (by decide),
            show (5 : ℕ) - 0 = 5 by decide, show (5 : ℕ) - 1 = 4 by decide,
            show (5 : ℕ) - 2 = 3 by decide, show (5 : ℕ) - 3 = 2 by decide,
            show (5 : ℕ) - 4 = 1 by decide, hq5, hq4, hq3, hq2, hq1]
          simp only [ceRiesz_add, ceRiesz_smul, ceRiesz_g_toVec, hG3, hG2, hG1]
          have ha0 : ceAlpha0 5 ⟨0, by decide⟩ = (ceBQ.1 : ℝ) := rfl
          have ha1 : ceAlpha0 5 ⟨1, by decide⟩ = 0 := rfl
          have ha2 : ceAlpha0 5 ⟨2, by decide⟩ = 0 := rfl
          have ha3 : ceAlpha0 5 ⟨3, by decide⟩ = (ceBQ.2.1 : ℝ) := rfl
          have ha4 : ceAlpha0 5 ⟨4, by decide⟩ = (ceBQ.2.2 : ℝ) := rfl
          rw [ha0, ha1, ha2, ha3, ha4, zero_smul, add_zero, add_zero]; exact hb_zero), ?_⟩
    simp only [ceU0, ↓reduceIte, aagConsStep_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [show 5 - j.1 ≠ 6 by omega]
  | k + 6 => omega

/-- Genuine constrained `AAg(4)` trajectory counterexample in `Fin 2 → ℝ` showing that replacing
the minus sign by a plus sign on the `(1 - α_{k+1} - ... - α_j) ẽ_j` term (`j < k - 1`) in the
general-depth difference identity fails at `m = 4`, `k = 5`, and `j = 3` (`i = 3`). -/
theorem exists_counterexample_ilemma_plus_sign :
    ∃ (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
      (bStar : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
      (f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (M ν F : ℝ) (hν : 0 < ν) (hA : IsInnerProductForm A)
      (hskew : ∀ w v : Fin 2 → ℝ, bStar w v v = 0)
      (m k : ℕ) (u : ℕ → Fin 2 → ℝ) (α : ∀ n : ℕ, Fin (min n m + 1) → ℝ)
      (i : Fin (min k m + 1)),
      0 ≤ M ∧ 0 ≤ F ∧ oseenKappa M ν F < 1 ∧ 1 < m ∧ m < k ∧ 2 < i.1 ∧ i.1 ≤ min k m ∧
      (∀ x y z : Fin 2 → ℝ, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z) ∧
      (∀ χ : Fin 2 → ℝ, |f χ| ≤ F * formNorm A χ) ∧
      IsAAgConsDualTrajectory A (nsNonlinearResidual A bStar ν f)
        (oseenPicardMap hA hν hskew f) m u α ∧
      aagConsStep (oseenPicardMap hA hν hskew f) u m k (α k) -
          oseenPicardMap hA hν hskew f (u (k - i.1)) ≠
        (∑ s ∈ Finset.univ.filter (fun s : Fin (min k m) ↦ s.1 < i.1),
          andersonWeightToDiff (α k) s •
            aagPicardDiff (oseenPicardMap hA hν hskew f) u m k s) +
        (∑ s ∈ Finset.univ.filter (fun s : Fin (min k m) ↦ i.1 ≤ s.1),
          (1 - andersonWeightToDiff (α k) s) •
            aagPicardDiff (oseenPicardMap hA hν hskew f) u m k s) := by
  let q := oseenPicardMap ceIsInner one_pos ceSkew ceF
  obtain ⟨u, α, hu_le, hα_lt, htraj⟩ := exists_isAAgConsDualTrajectory_ext ceIsInner
    (nsNonlinearResidual ceA ceBStar 1 ceF) q 4 6 ceU0 ceAlpha0 cePrefix_steps
  let i : Fin (min 5 4 + 1) := ⟨3, by decide⟩
  refine ⟨ceA, ceBStar, ceF, 1, 1, 1 / 4, one_pos, ceIsInner, ceSkew, 4, 5, u, α, i,
    by norm_num, by norm_num, by rw [oseenKappa_def]; norm_num, by decide, by decide,
    by decide, by decide, ceBBound, ceFBound, htraj, ?_⟩
  intro hplus
  have hα5 := ((isAAgConsDualMinimizer_iff).mp ((isAAgConsDualTrajectory_iff.mp htraj) 5).1).1
  have htrue := aagConsStep_sub_picard_eq_add_sub q u 4 5 hα5 i
  have hfilt : Finset.univ.filter (fun s : Fin (min 5 4) ↦ i.1 ≤ s.1) = {⟨3, by decide⟩} := by
    ext s; fin_cases s <;> simp [i]
  have hlast : 1 - andersonWeightToDiff (α 5) ⟨3, by decide⟩ = α 5 (Fin.last 4) :=
    one_sub_andersonWeightToDiff_last (by decide : 0 < min 5 4) hα5
  have hzero : (2 * α 5 (Fin.last 4)) • aagPicardDiff q u 4 5 ⟨3, by decide⟩ = 0 := by
    have hdiff := congrArg (fun x ↦ x - (aagConsStep q u 4 5 (α 5) - q (u (5 - i.1)))) hplus
    change aagConsStep q u 4 5 (α 5) - q (u (5 - i.1)) -
        (aagConsStep q u 4 5 (α 5) - q (u (5 - i.1))) =
      ((∑ s ∈ Finset.univ.filter (fun s : Fin (min 5 4) ↦ s.1 < i.1),
          andersonWeightToDiff (α 5) s • aagPicardDiff q u 4 5 s) +
        ∑ s ∈ Finset.univ.filter (fun s : Fin (min 5 4) ↦ i.1 ≤ s.1),
          (1 - andersonWeightToDiff (α 5) s) • aagPicardDiff q u 4 5 s) -
        (aagConsStep q u 4 5 (α 5) - q (u (5 - i.1))) at hdiff
    rw [htrue, sub_self, hfilt, Finset.sum_singleton, hlast] at hdiff
    rw [show (2 * α 5 (Fin.last 4)) • aagPicardDiff q u 4 5 ⟨3, by decide⟩ =
      ((∑ s ∈ Finset.univ.filter (fun s : Fin (min 5 4) ↦ s.1 < i.1),
          andersonWeightToDiff (α 5) s • aagPicardDiff q u 4 5 s) +
        α 5 (Fin.last 4) • aagPicardDiff q u 4 5 ⟨3, by decide⟩) -
      ((∑ s ∈ Finset.univ.filter (fun s : Fin (min 5 4) ↦ s.1 < i.1),
          andersonWeightToDiff (α 5) s • aagPicardDiff q u 4 5 s) -
        α 5 (Fin.last 4) • aagPicardDiff q u 4 5 ⟨3, by decide⟩) by rw [two_mul, add_smul]; abel,
      ← hdiff]
  have hbc : ceBQ.2.2 ≠ 0 := by
    norm_num [ceBQ, ceCramerQ, ceDetQ, ceG3Q, ceG2Q, ceG1Q, ceG0Q, ceGVecQ, ceQu3Q, ceU3Q, ceWQ,
      ceQu2Q, ceU2Q, ceT1Q, ceQu1Q, ceQu0Q, ceQStepQ]
  have he3 : q (u 2) - q (u 1) = 0 := by
    have hαlast : α 5 (Fin.last 4) = (ceBQ.2.2 : ℝ) := by
      rw [hα_lt 5 (by decide)]; simp [ceAlpha0, Fin.last]
    simpa [aagPicardDiff_apply] using (smul_eq_zero.mp hzero).resolve_left
      (mul_ne_zero two_ne_zero (hαlast ▸ by exact_mod_cast hbc))
  have hq21 : ceQu2Q.1 ≠ ceQu1Q.1 := by
    norm_num [ceQu2Q, ceU2Q, ceT1Q, ceG1Q, ceG0Q, ceGVecQ, ceQu1Q, ceQu0Q, ceQStepQ]
  have h0 : (oseenPicardMap ceIsInner one_pos ceSkew ceF (u 2) -
      oseenPicardMap ceIsInner one_pos ceSkew ceF (u 1)) 0 = 0 := congrFun he3 0
  rw [hu_le 2 (by decide), hu_le 1 (by decide), show ceU0 2 = ceToVec ceU2Q from rfl,
    show ceU0 1 = ceToVec ceQu0Q from rfl, cePicard_toVec, cePicard_toVec] at h0
  dsimp only [ceQu2Q, ceQu1Q] at hq21
  exact (by exact_mod_cast hq21 : ((ceQStepQ ceU2Q.1).1 : ℝ) ≠ (ceQStepQ ceQu0Q.1).1)
    (sub_eq_zero.mp (by simpa [ceToVec] using h0))

end SignCounterexample

end Papers.arxiv_2605_17664

end
