module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Dogon and Thomas Vidick,
   "Polynomial Hilbert-Schmidt stability of the lamplighter group",
   arXiv:2607.20135 (v1), https://arxiv.org/abs/2607.20135.
   Original paper copyright (c) 2026 Alon Dogon and Thomas Vidick, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2607_20135.HilbertSchmidt

import Mathlib.Tactic.NoncommRing

/-!
# Pinching Channels and Kraus Diagonal Bounds

Algebraic pinching maps, iterated pinching along a list of orthogonal projections, Kraus product
operators `LinearMap.krausProd`, and Hilbert–Schmidt diagonal concentration bounds used to round
almost-commuting projections in Dogon–Vidick (`arXiv:2607.20135v1`).

## Main declarations

- `LinearMap.pinch`, `LinearMap.pinchPerp`, `LinearMap.pinchList`: single-projection and
  iterated pinching operators.
- `LinearMap.krausProd`: Kraus operators $\prod_{k < m} P_k^{(s_k)}$.
- `LinearMap.hsNorm_orth_sum_sq`: Hilbert–Schmidt orthogonality identity.
- `LinearMap.hsNorm_sub_pinchList_le`: linear distance bound $\|V - \mathcal{C}_L(V)\|_{\mathrm{HS}}
  \le \sum_{R \in L} \|[R, V]\|_{\mathrm{HS}}$.
- `LinearMap.sum_star_mul_self_krausProd`, `LinearMap.sum_if_coord_star_mul_self_krausProd`:
  Kraus completeness and coordinate marginal identities.
- `LinearMap.one_sub_sum_hsNorm_krausDiag_sq_le`: quadratic diagonal defect bound
  $1 - \sum_s \|V_s V_s^*\|_{\mathrm{HS}}^2 \le 8 m^2 \varepsilon_0^2$.

## Source correspondence

- `main_v1.tex` (`arXiv:2607.20135v1`):
  - Section 4, Lemma 4.1 (`\label{lem:ab-close}`, lines 663–668): pinching and Kraus operator
    machinery supporting `LinearMap.exists_commuting_isStarProjection_hsNorm_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_20135

open scoped InnerProductSpace ComplexOrder ComplexConjugate

namespace LinearMap

open _root_.LinearMap

section PinchingAlgebraic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Single-step pinching channel `R * X * R + (1 - R) * X * (1 - R)` for a projection `R`. -/
def pinch (R X : H →ₗ[ℂ] H) : H →ₗ[ℂ] H := R * X * R + (1 - R) * X * (1 - R)

/-- Definitional unfolding of `pinch`. -/
lemma pinch_def (R X : H →ₗ[ℂ] H) : pinch R X = R * X * R + (1 - R) * X * (1 - R) := by rfl

/-- Off-diagonal complement `R * X * (1 - R) + (1 - R) * X * R` of `pinch`. -/
def pinchPerp (R X : H →ₗ[ℂ] H) : H →ₗ[ℂ] H := R * X * (1 - R) + (1 - R) * X * R

/-- Definitional unfolding of `pinchPerp`. -/
lemma pinchPerp_def (R X : H →ₗ[ℂ] H) :
    pinchPerp R X = R * X * (1 - R) + (1 - R) * X * R := by rfl

private def projBranch (R : H →ₗ[ℂ] H) (b : Bool) : H →ₗ[ℂ] H := if b then R else 1 - R

/-- Iterated pinching channel along a list of operators. -/
def pinchList : List (H →ₗ[ℂ] H) → (H →ₗ[ℂ] H) → (H →ₗ[ℂ] H)
  | [], X => X
  | R :: L, X => pinch R (pinchList L X)

/-- Base equation for `pinchList` on the empty list. -/
lemma pinchList_nil (X : H →ₗ[ℂ] H) : pinchList [] X = X := by rfl

/-- Recursive step equation for `pinchList` on a cons list. -/
lemma pinchList_cons (R : H →ₗ[ℂ] H) (L : List (H →ₗ[ℂ] H)) (X : H →ₗ[ℂ] H) :
    pinchList (R :: L) X = pinch R (pinchList L X) := by rfl

/-- Kraus product operator $\prod_{k < m} P_k^{(s_k)}$ where $P_k^{(true)} = P_k$ and
$P_k^{(false)} = 1 - P_k$. -/
def krausProd (P : ℕ → (H →ₗ[ℂ] H)) : (m : ℕ) → (Fin m → Bool) → (H →ₗ[ℂ] H)
  | 0, _ => 1
  | m + 1, s => projBranch (P m) (s (Fin.last m)) * krausProd P m (Fin.init s)

/-- Base equation for `krausProd` at length `0`. -/
lemma krausProd_zero (P : ℕ → (H →ₗ[ℂ] H)) (s : Fin 0 → Bool) :
    krausProd P 0 s = 1 := by rfl

/-- Recursive step equation for `krausProd` at length `m + 1`. -/
lemma krausProd_succ (P : ℕ → (H →ₗ[ℂ] H)) (m : ℕ) (s : Fin (m + 1) → Bool) :
    krausProd P (m + 1) s =
      (if s (Fin.last m) then P m else 1 - P m) * krausProd P m (Fin.init s) := by rfl

private def snocBoolEquiv (m : ℕ) : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun s := (Fin.init s, s (Fin.last m))
  left_inv p := by ext <;> simp
  right_inv s := Fin.snoc_init_self s

private lemma snocBoolEquiv_apply (m : ℕ) (s₀ : Fin m → Bool) (b : Bool) :
    snocBoolEquiv m (s₀, b) = Fin.snoc s₀ b := rfl

private lemma krausProd_snoc (P : ℕ → (H →ₗ[ℂ] H)) (m : ℕ) (s₀ : Fin m → Bool) (b : Bool) :
    krausProd P (m + 1) (Fin.snoc s₀ b) = projBranch (P m) b * krausProd P m s₀ := by
  simp [krausProd, Fin.snoc_last, Fin.init_snoc]

private lemma pinch_add_pinchPerp (R X : H →ₗ[ℂ] H) : pinch R X + pinchPerp R X = X := by
  dsimp [pinch, pinchPerp]; noncomm_ring

private lemma sub_pinch_eq_pinchPerp (R X : H →ₗ[ℂ] H) : X - pinch R X = pinchPerp R X :=
  (eq_sub_of_add_eq' (pinch_add_pinchPerp R X)).symm

private lemma lie_eq_sub_compl (R X : H →ₗ[ℂ] H) :
    ⁅R, X⁆ = R * X * (1 - R) - (1 - R) * X * R := by rw [Ring.lie_def]; noncomm_ring

private lemma pinch_sub (R X Y : H →ₗ[ℂ] H) : pinch R (X - Y) = pinch R X - pinch R Y := by
  dsimp [pinch]; noncomm_ring

private lemma pinchList_append_singleton (L : List (H →ₗ[ℂ] H)) (R X : H →ₗ[ℂ] H) :
    pinchList (L ++ [R]) X = pinchList L (pinch R X) := by
  induction L with
  | nil => rfl
  | cons Q L ih => simp [pinchList, ih]

private lemma mul_orth_sandwich {P Q : H →ₗ[ℂ] H} (hPQ : P * Q = 0) (A B : H →ₗ[ℂ] H) :
    A * P * (Q * B) = 0 := by
  calc A * P * (Q * B) = A * (P * Q) * B := by simp only [mul_assoc]
    _ = 0 := by rw [hPQ, mul_zero, zero_mul]

private lemma mul_idem_sandwich {P : H →ₗ[ℂ] H} (hP : IsIdempotentElem P) (A B : H →ₗ[ℂ] H) :
    A * P * (P * B) = A * P * B := by
  calc A * P * (P * B) = A * (P * P) * B := by simp only [mul_assoc]
    _ = A * P * B := by rw [hP.eq]

end PinchingAlgebraic

section PinchingAndKraus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma isStarProjection_compl {R : H →ₗ[ℂ] H} (hR : IsStarProjection R) :
    IsStarProjection (1 - R) := by
  rw [isStarProjection_iff, IsIdempotentElem, sub_mul, one_mul, mul_sub, mul_one,
    hR.isIdempotentElem.eq]
  exact ⟨by abel, by rw [IsSelfAdjoint, star_sub, star_one, hR.isSelfAdjoint.star_eq]⟩

private lemma isStarProjection_projBranch {R : H →ₗ[ℂ] H} (hR : IsStarProjection R) (b : Bool) :
    IsStarProjection (projBranch R b) := by cases b; exacts [isStarProjection_compl hR, hR]

private lemma mul_compl_of_isStarProjection {R : H →ₗ[ℂ] H} (hR : IsStarProjection R) :
    R * (1 - R) = 0 := by rw [mul_sub, mul_one, hR.isIdempotentElem.eq, sub_self]

private lemma compl_mul_of_isStarProjection {R : H →ₗ[ℂ] H} (hR : IsStarProjection R) :
    (1 - R) * R = 0 := by rw [sub_mul, one_mul, hR.isIdempotentElem.eq, sub_self]

private lemma pinch_one {R : H →ₗ[ℂ] H} (hR : IsStarProjection R) : pinch R 1 = 1 := by
  dsimp [pinch]; rw [mul_one, mul_one, hR.isIdempotentElem.eq,
    (isStarProjection_compl hR).isIdempotentElem.eq, add_sub_cancel]

private lemma pinchList_one {L : List (H →ₗ[ℂ] H)} (hL : ∀ R ∈ L, IsStarProjection R) :
    pinchList L 1 = 1 := by
  induction L with
  | nil => rfl
  | cons R L ih =>
    simp [pinchList, ih fun Q hQ ↦ hL Q (List.mem_cons_of_mem R hQ),
      pinch_one (hL R List.mem_cons_self)]

private noncomputable def pinchDefectSq : List (H →ₗ[ℂ] H) → (H →ₗ[ℂ] H) → ℝ
  | [], _ => 0
  | R :: L, X => hsNorm (pinchPerp R (pinchList L X)) ^ 2 + pinchDefectSq L X

private lemma normTrace_pinch {R : H →ₗ[ℂ] H} (hR : IsStarProjection R) (X : H →ₗ[ℂ] H) :
    normTrace (pinch R X) = normTrace X := by
  dsimp [pinch]
  rw [normTrace_add, normTrace_mul_comm (R * X) R, ← mul_assoc, hR.isIdempotentElem.eq,
    normTrace_mul_comm ((1 - R) * X) (1 - R), ← mul_assoc,
    (isStarProjection_compl hR).isIdempotentElem.eq, ← normTrace_add, ← add_mul,
    add_sub_cancel, one_mul]

private lemma normTrace_pinchList {L : List (H →ₗ[ℂ] H)} (hL : ∀ R ∈ L, IsStarProjection R)
    (X : H →ₗ[ℂ] H) : normTrace (pinchList L X) = normTrace X := by
  induction L with
  | nil => rfl
  | cons R L ih =>
    simp only [pinchList, normTrace_pinch (hL R List.mem_cons_self),
      ih fun Q hQ ↦ hL Q (List.mem_cons_of_mem R hQ)]

/-- Hilbert–Schmidt Pythagoras identity for operators with `star A * B = 0` and
`star B * A = 0`. -/
theorem hsNorm_orth_sum_sq {A B : H →ₗ[ℂ] H} (hAB : star A * B = 0) (hBA : star B * A = 0) :
    hsNorm (A + B) ^ 2 = hsNorm A ^ 2 + hsNorm B ^ 2 ∧
      hsNorm (A - B) ^ 2 = hsNorm A ^ 2 + hsNorm B ^ 2 := by
  have h1 : adjoint (A + B) * (A + B) = adjoint A * A + adjoint B * B := by
    simp only [← star_eq_adjoint, star_add, add_mul, mul_add, hAB, hBA]; abel
  have h2 : adjoint (A - B) * (A - B) = adjoint A * A + adjoint B * B := by
    simp only [← star_eq_adjoint, star_sub, sub_mul, mul_sub, hAB, hBA]; abel
  simp_rw [hsNorm_sq]; rw [h1, h2, normTrace_add, Complex.add_re]; exact ⟨rfl, rfl⟩

private lemma hsNorm_pinchPerp_sq {R : H →ₗ[ℂ] H} (hR : IsStarProjection R) (X : H →ₗ[ℂ] H) :
    hsNorm (pinchPerp R X) ^ 2 =
        hsNorm (R * X * (1 - R)) ^ 2 + hsNorm ((1 - R) * X * R) ^ 2 ∧
      hsNorm (pinchPerp R X) = hsNorm ⁅R, X⁆ := by
  have hRc := (isStarProjection_compl hR).isSelfAdjoint.star_eq
  have hAB : star (R * X * (1 - R)) * ((1 - R) * X * R) = 0 := by
    rw [star_mul, star_mul, hR.isSelfAdjoint.star_eq, hRc, ← mul_assoc (1 - R) (star X) R,
      mul_assoc (1 - R) X R]
    exact mul_orth_sandwich (mul_compl_of_isStarProjection hR) _ _
  have hBA : star ((1 - R) * X * R) * (R * X * (1 - R)) = 0 := by
    rw [star_mul, star_mul, hR.isSelfAdjoint.star_eq, hRc, ← mul_assoc R (star X) (1 - R),
      mul_assoc R X (1 - R)]
    exact mul_orth_sandwich (compl_mul_of_isStarProjection hR) _ _
  obtain ⟨hp, hm⟩ := hsNorm_orth_sum_sq hAB hBA
  have heq : hsNorm (pinchPerp R X) ^ 2 = hsNorm ⁅R, X⁆ ^ 2 := by
    rw [lie_eq_sub_compl]; exact hp.trans hm.symm
  exact ⟨hp, (sq_eq_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _)).mp heq⟩

private lemma hsNorm_mul_sq_add_compl_mul_sq {R : H →ₗ[ℂ] H} (hR : IsStarProjection R)
    (X : H →ₗ[ℂ] H) :
    hsNorm (R * X * R) ^ 2 + hsNorm ((1 - R) * X * (1 - R)) ^ 2 = hsNorm (pinch R X) ^ 2 := by
  have hRc := (isStarProjection_compl hR).isSelfAdjoint.star_eq
  have hAB : star (R * X * R) * ((1 - R) * X * (1 - R)) = 0 := by
    rw [star_mul, star_mul, hR.isSelfAdjoint.star_eq, ← mul_assoc R (star X) R,
      mul_assoc (1 - R) X (1 - R)]
    exact mul_orth_sandwich (mul_compl_of_isStarProjection hR) _ _
  have hBA : star ((1 - R) * X * (1 - R)) * (R * X * R) = 0 := by
    rw [star_mul, star_mul, hRc, ← mul_assoc (1 - R) (star X) (1 - R), mul_assoc R X R]
    exact mul_orth_sandwich (compl_mul_of_isStarProjection hR) _ _
  exact (hsNorm_orth_sum_sq hAB hBA).1.symm

private lemma hsNorm_pinch_sq_add_pinchPerp_sq {R : H →ₗ[ℂ] H} (hR : IsStarProjection R)
    (X : H →ₗ[ℂ] H) : hsNorm (pinch R X) ^ 2 + hsNorm (pinchPerp R X) ^ 2 = hsNorm X ^ 2 := by
  have horth : ((Finset.univ : Finset Bool) : Set Bool).Pairwise fun a b ↦
      projBranch R a * projBranch R b = 0 := fun a _ b _ hne ↦ by
    cases a <;> cases b
    · exact absurd rfl hne
    · exact compl_mul_of_isStarProjection hR
    · exact mul_compl_of_isStarProjection hR
    · exact absurd rfl hne
  have hsum : ∑ b : Bool, projBranch R b = 1 := by rw [Fintype.sum_bool]; dsimp [projBranch]; abel
  have hblock := hsNorm_sq_eq_sum_sum_block Finset.univ Finset.univ
    (fun b _ ↦ isStarProjection_projBranch hR b) horth hsum
    (fun b _ ↦ isStarProjection_projBranch hR b) horth hsum X
  simp only [Fintype.sum_bool, projBranch, ↓reduceIte, Bool.false_eq_true] at hblock
  linarith [hsNorm_mul_sq_add_compl_mul_sq hR X, (hsNorm_pinchPerp_sq hR X).1, hblock]

private lemma hsNorm_pinch_le {R : H →ₗ[ℂ] H} (hR : IsStarProjection R) (X : H →ₗ[ℂ] H) :
    hsNorm (pinch R X) ≤ hsNorm X :=
  le_of_sq_le_sq
    (by linarith [hsNorm_pinch_sq_add_pinchPerp_sq hR X, sq_nonneg (hsNorm (pinchPerp R X))])
    (hsNorm_nonneg X)

private lemma re_normTrace_star_mul_comm (Y Z : H →ₗ[ℂ] H) :
    (normTrace (star Z * Y)).re = (normTrace (star Y * Z)).re := by
  rw [show star Z * Y = adjoint (star Y * Z) by rw [← star_eq_adjoint, star_mul, star_star],
    normTrace_adjoint]; simp

private lemma hsNorm_sq_sub_le_two_mul_re_normTrace (V U : H →ₗ[ℂ] H) :
    hsNorm V ^ 2 - hsNorm U ^ 2 ≤ 2 * (normTrace (star V * (V - U))).re := by
  have hnn : 0 ≤ hsNorm (V - U) ^ 2 := sq_nonneg _
  rw [hsNorm_sq, ← star_eq_adjoint, star_sub, sub_mul, mul_sub, mul_sub, normTrace_sub,
    normTrace_sub, normTrace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re,
    re_normTrace_star_mul_comm V U] at hnn
  simp only [hsNorm_sq, ← star_eq_adjoint, mul_sub, normTrace_sub, Complex.sub_re]; linarith

private lemma two_mul_re_normTrace_star_mul_le (Y Z : H →ₗ[ℂ] H) :
    2 * (normTrace (star Y * Z)).re ≤ 2 * hsNorm Y ^ 2 + (1 / 2) * hsNorm Z ^ 2 := by
  have hnn : 0 ≤ hsNorm ((2 : ℂ) • Y - Z) ^ 2 := sq_nonneg _
  rw [hsNorm_sq, ← star_eq_adjoint, star_sub, star_smul, show star (2 : ℂ) = 2 by norm_num,
    sub_mul, mul_sub, mul_sub] at hnn
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, normTrace_sub, normTrace_smul,
    Complex.sub_re, Complex.mul_re] at hnn
  norm_num [re_normTrace_star_mul_comm Y Z] at hnn
  simp only [hsNorm_sq, ← star_eq_adjoint]; linarith

private lemma two_mul_re_normTrace_star_mul_pinchPerp_le {R : H →ₗ[ℂ] H}
    (hR : IsStarProjection R) (V U : H →ₗ[ℂ] H) :
    2 * (normTrace (star V * pinchPerp R U)).re ≤
      2 * hsNorm ⁅R, V⁆ ^ 2 + (1 / 2) * hsNorm (pinchPerp R U) ^ 2 := by
  have hsand {P Q : H →ₗ[ℂ] H} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
      normTrace (star V * (P * U * Q)) = normTrace (star (P * V * Q) * (P * U * Q)) := by
    rw [star_mul, star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq,
      show Q * (star V * P) * (P * U * Q) = (Q * star V * P * U) * Q by
        rw [← mul_assoc Q (star V) P, mul_assoc P U Q, mul_idem_sandwich hP.isIdempotentElem]
        simp only [mul_assoc],
      normTrace_mul_comm _ Q,
      show Q * (Q * star V * P * U) = (Q * Q) * (star V * (P * U)) by simp only [mul_assoc],
      hQ.isIdempotentElem.eq, normTrace_mul_comm Q _]
    simp only [mul_assoc]
  have hRc := isStarProjection_compl hR
  have hlhs : (normTrace (star V * pinchPerp R U)).re =
      (normTrace (star (R * V * (1 - R)) * (R * U * (1 - R)))).re +
        (normTrace (star ((1 - R) * V * R) * ((1 - R) * U * R))).re := by
    dsimp [pinchPerp]; rw [mul_add, normTrace_add, Complex.add_re, hsand hR hRc, hsand hRc hR]
  obtain ⟨hv1, hv2⟩ := hsNorm_pinchPerp_sq hR V
  rw [hlhs, ← hv2]
  linarith [(hsNorm_pinchPerp_sq hR U).1,
    two_mul_re_normTrace_star_mul_le (R * V * (1 - R)) (R * U * (1 - R)),
    two_mul_re_normTrace_star_mul_le ((1 - R) * V * R) ((1 - R) * U * R)]

/-- Hilbert–Schmidt perturbation bound for iterated pinching:
$\|V - \mathrm{pinchList}\, L\, V\|_{\mathrm{HS}} \le \sum_{R \in L} \|[R, V]\|_{\mathrm{HS}}$. -/
theorem hsNorm_sub_pinchList_le {L : List (H →ₗ[ℂ] H)} (hL : ∀ R ∈ L, IsStarProjection R)
    (V : H →ₗ[ℂ] H) : hsNorm (V - pinchList L V) ≤ (L.map fun R ↦ hsNorm ⁅R, V⁆).sum := by
  induction L with
  | nil => simp [pinchList]
  | cons R L ih =>
    have hR := hL R List.mem_cons_self
    simp only [pinchList, List.map_cons, List.sum_cons]
    rw [show V - pinch R (pinchList L V) = pinchPerp R V + pinch R (V - pinchList L V) by
      rw [← sub_pinch_eq_pinchPerp, pinch_sub]; abel]
    linarith [hsNorm_add_le (pinchPerp R V) (pinch R (V - pinchList L V)),
      (hsNorm_pinchPerp_sq hR V).2, hsNorm_pinch_le hR (V - pinchList L V),
      ih fun Q hQ ↦ hL Q (List.mem_cons_of_mem R hQ)]

private lemma hsNorm_sq_sub_pinchList_sq {L : List (H →ₗ[ℂ] H)}
    (hL : ∀ R ∈ L, IsStarProjection R) (V : H →ₗ[ℂ] H) :
    hsNorm V ^ 2 - hsNorm (pinchList L V) ^ 2 = pinchDefectSq L V := by
  induction L with
  | nil => simp [pinchList, pinchDefectSq]
  | cons R L ih =>
    simp only [pinchList, pinchDefectSq]
    linarith [hsNorm_pinch_sq_add_pinchPerp_sq (hL R List.mem_cons_self) (pinchList L V),
      ih fun Q hQ ↦ hL Q (List.mem_cons_of_mem R hQ)]

private lemma two_mul_re_normTrace_sub_pinchList_le_aux {L : List (H →ₗ[ℂ] H)}
    (hL : ∀ R ∈ L, IsStarProjection R) (V : H →ₗ[ℂ] H) :
    2 * (normTrace (star V * (V - pinchList L V))).re ≤
      2 * (L.map fun R ↦ hsNorm ⁅R, V⁆ ^ 2).sum + (1 / 2) * pinchDefectSq L V := by
  induction L with
  | nil => simp [pinchList, pinchDefectSq]
  | cons R L ih =>
    let U := pinchList L V
    simp only [pinchList, pinchDefectSq, List.map_cons, List.sum_cons]
    change 2 * (normTrace (star V * (V - pinch R U))).re ≤ _
    rw [show V - pinch R U = pinchPerp R U + (V - U) by rw [← sub_pinch_eq_pinchPerp]; abel,
      mul_add, normTrace_add, Complex.add_re]
    linarith [two_mul_re_normTrace_star_mul_pinchPerp_le (hL R List.mem_cons_self) V U,
      ih fun Q hQ ↦ hL Q (List.mem_cons_of_mem R hQ)]

private lemma two_mul_re_normTrace_sub_pinchList_le {L : List (H →ₗ[ℂ] H)}
    (hL : ∀ R ∈ L, IsStarProjection R) (V : H →ₗ[ℂ] H) :
    2 * (normTrace (star V * (V - pinchList L V))).re ≤
      4 * (L.map fun R ↦ hsNorm ⁅R, V⁆ ^ 2).sum := by
  linarith [two_mul_re_normTrace_sub_pinchList_le_aux hL V,
    hsNorm_sq_sub_pinchList_sq hL V, hsNorm_sq_sub_le_two_mul_re_normTrace V (pinchList L V)]

/-- Operator-norm contraction bound for `krausProd`. -/
theorem norm_krausProd_le_one {P : ℕ → (H →ₗ[ℂ] H)} {m : ℕ}
    (hP : ∀ k < m, IsStarProjection (P k)) (s : Fin m → Bool) :
    ‖(krausProd P m s).toContinuousLinearMap‖ ≤ 1 := by
  induction m with
  | zero =>
    have hid : (1 : H →ₗ[ℂ] H).toContinuousLinearMap = ContinuousLinearMap.id ℂ H := by ext; rfl
    simpa [krausProd, hid] using ContinuousLinearMap.norm_id_le
  | succ m ih =>
    simp only [krausProd]
    let A := (projBranch (P m) (s (Fin.last m))).toContinuousLinearMap
    let B := (krausProd P m (Fin.init s)).toContinuousLinearMap
    have hmul : (projBranch (P m) (s (Fin.last m)) *
        krausProd P m (Fin.init s)).toContinuousLinearMap = A.comp B := by ext x; rfl
    have h1 : ‖A‖ ≤ 1 := norm_toContinuousLinearMap_le_one_of_isStarProjection
      (isStarProjection_projBranch (hP m (Nat.lt_succ_self m)) (s (Fin.last m)))
    have h2 : ‖B‖ ≤ 1 := ih (fun k hk ↦ hP k (Nat.lt_succ_of_lt hk)) (Fin.init s)
    rw [hmul]; nlinarith [A.opNorm_comp_le B, norm_nonneg B]

private lemma listOfFn_succ {α : Type*} (f : ℕ → α) (m : ℕ) :
    (List.ofFn fun k : Fin (m + 1) ↦ f k.1) =
      (List.ofFn fun k : Fin m ↦ f k.1) ++ [f m] := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  rw [List.length_ofFn] at hi1; rw [List.getElem_ofFn]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi1) with hlt | rfl
  · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
  · rw [List.getElem_append_right (by simp)]; simp

private lemma sum_star_mul_krausProd {P : ℕ → (H →ₗ[ℂ] H)} {m : ℕ}
    (hP : ∀ k < m, IsStarProjection (P k)) (X : H →ₗ[ℂ] H) :
    ∑ s : Fin m → Bool, star (krausProd P m s) * X * krausProd P m s =
      pinchList (List.ofFn fun k : Fin m ↦ P k.1) X := by
  induction m generalizing X with
  | zero => simp [krausProd, pinchList]
  | succ m ih =>
    have hPm := hP m (Nat.lt_succ_self m)
    rw [← (snocBoolEquiv m).sum_comp, Fintype.sum_prod_type]
    have hinner (s₀ : Fin m → Bool) :
        ∑ b : Bool, star (krausProd P (m + 1) (snocBoolEquiv m (s₀, b))) * X *
          krausProd P (m + 1) (snocBoolEquiv m (s₀, b)) =
          star (krausProd P m s₀) * pinch (P m) X * krausProd P m s₀ := by
      rw [Fintype.sum_bool, snocBoolEquiv_apply, snocBoolEquiv_apply, krausProd_snoc,
        krausProd_snoc]; dsimp [projBranch, pinch]
      rw [star_mul, star_mul, hPm.isSelfAdjoint.star_eq,
        (isStarProjection_compl hPm).isSelfAdjoint.star_eq]; noncomm_ring
    simp_rw [hinner]
    rw [ih (fun k hk ↦ hP k (Nat.lt_succ_of_lt hk)) (pinch (P m) X),
      listOfFn_succ, pinchList_append_singleton]

/-- Kraus completeness identity $\sum_s V_s^* V_s = 1$. -/
theorem sum_star_mul_self_krausProd {P : ℕ → (H →ₗ[ℂ] H)} {m : ℕ}
    (hP : ∀ k < m, IsStarProjection (P k)) :
    ∑ s : Fin m → Bool, star (krausProd P m s) * krausProd P m s = 1 := by
  have h := sum_star_mul_krausProd hP 1; simp only [mul_one] at h; rw [h, pinchList_one]
  intro R hR; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hR; exact hP k.1 k.2

/-- Coordinate marginal Kraus identity relating $\sum_{s : s_i = \mathrm{true}} V_s^* V_s$ to
iterated pinching of $P_i$. -/
theorem sum_if_coord_star_mul_self_krausProd {P : ℕ → (H →ₗ[ℂ] H)} {m : ℕ}
    (hP : ∀ k < m, IsStarProjection (P k)) (i : Fin m) :
    ∑ s : Fin m → Bool, (if s i then star (krausProd P m s) * krausProd P m s else 0) =
      pinchList (List.ofFn fun k : Fin i.1 ↦ P k.1) (P i.1) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    have hPm := hP m (Nat.lt_succ_self m)
    rw [← (snocBoolEquiv m).sum_comp, Fintype.sum_prod_type]
    refine Fin.lastCases ?_ ?_ i
    · have hinner (s₀ : Fin m → Bool) :
          ∑ b : Bool, (if snocBoolEquiv m (s₀, b) (Fin.last m) then
            star (krausProd P (m + 1) (snocBoolEquiv m (s₀, b))) *
              krausProd P (m + 1) (snocBoolEquiv m (s₀, b)) else 0) =
            star (krausProd P m s₀) * P m * krausProd P m s₀ := by
        rw [Fintype.sum_bool, snocBoolEquiv_apply, snocBoolEquiv_apply, Fin.snoc_last,
          Fin.snoc_last]
        simp only [↓reduceIte, Bool.false_eq_true, add_zero, krausProd_snoc, projBranch,
          star_mul, hPm.isSelfAdjoint.star_eq]
        exact mul_idem_sandwich hPm.isIdempotentElem _ _
      simp_rw [hinner]
      simpa using sum_star_mul_krausProd (fun k hk ↦ hP k (Nat.lt_succ_of_lt hk)) (P m)
    · intro j
      have hinner (s₀ : Fin m → Bool) :
          ∑ b : Bool, (if snocBoolEquiv m (s₀, b) j.castSucc then
            star (krausProd P (m + 1) (snocBoolEquiv m (s₀, b))) *
              krausProd P (m + 1) (snocBoolEquiv m (s₀, b)) else 0) =
            if s₀ j then star (krausProd P m s₀) * krausProd P m s₀ else 0 := by
        rw [Fintype.sum_bool, snocBoolEquiv_apply, snocBoolEquiv_apply, Fin.snoc_castSucc,
          Fin.snoc_castSucc]
        split_ifs with hj
        · rw [krausProd_snoc, krausProd_snoc]; dsimp [projBranch]
          rw [star_mul, star_mul, hPm.isSelfAdjoint.star_eq,
            (isStarProjection_compl hPm).isSelfAdjoint.star_eq]
          have hsum : P m * P m + (1 - P m) * (1 - P m) = 1 := by
            rw [hPm.isIdempotentElem.eq, (isStarProjection_compl hPm).isIdempotentElem.eq,
              add_sub_cancel]
          calc star (krausProd P m s₀) * P m * (P m * krausProd P m s₀) +
                star (krausProd P m s₀) * (1 - P m) * ((1 - P m) * krausProd P m s₀)
              = star (krausProd P m s₀) * (P m * P m + (1 - P m) * (1 - P m)) *
                  krausProd P m s₀ := by noncomm_ring
            _ = star (krausProd P m s₀) * krausProd P m s₀ := by rw [hsum, mul_one]
        · simp
      simp_rw [hinner]; simpa using ih (fun k hk ↦ hP k (Nat.lt_succ_of_lt hk)) j

private lemma sum_hsNorm_lie_krausProd_sq_le {P : ℕ → (H →ₗ[ℂ] H)} {m : ℕ}
    (hP : ∀ k < m, IsStarProjection (P k)) {Q : H →ₗ[ℂ] H} (hQ : IsStarProjection Q) :
    ∑ s : Fin m → Bool, hsNorm ⁅Q, krausProd P m s⁆ ^ 2 ≤
      4 * ∑ k : Fin m, hsNorm ⁅P k.1, Q⁆ ^ 2 := by
  let L : List (H →ₗ[ℂ] H) := List.ofFn fun k : Fin m ↦ P k.1
  have hL : ∀ R ∈ L, IsStarProjection R := by
    intro R hR; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hR; exact hP k.1 k.2
  have hterm (V : H →ₗ[ℂ] H) : normTrace (star ⁅Q, V⁆ * ⁅Q, V⁆) =
      normTrace (star V * Q * V) + normTrace (Q * (star V * V)) -
        2 * normTrace (Q * (star V * Q * V)) := by
    rw [Ring.lie_def, star_sub, star_mul, star_mul, hQ.isSelfAdjoint.star_eq,
      sub_mul, mul_sub, mul_sub]
    have t1 := mul_idem_sandwich hQ.isIdempotentElem (star V) V
    have t2 : normTrace (star V * Q * (V * Q)) = normTrace (Q * (star V * Q * V)) := by
      rw [← mul_assoc (star V * Q) V Q, normTrace_mul_comm _ Q]
    have t3 : normTrace (Q * star V * (Q * V)) = normTrace (Q * (star V * Q * V)) := by
      simp only [mul_assoc]
    have t4 : normTrace (Q * star V * (V * Q)) = normTrace (Q * (star V * V)) := by
      rw [← mul_assoc (Q * star V) V Q, normTrace_mul_comm _ Q,
        show Q * (Q * star V * V) = (Q * Q) * (star V * V) by simp only [mul_assoc],
        hQ.isIdempotentElem.eq]
    rw [t1, normTrace_sub, normTrace_sub, normTrace_sub, t2, t3, t4]; ring
  have hsum_tr : ∑ s : Fin m → Bool, normTrace (star ⁅Q, krausProd P m s⁆ * ⁅Q, krausProd P m s⁆) =
      (2 : ℂ) * normTrace (star Q * (Q - pinchList L Q)) := by
    have hmul_sum : ∑ s : Fin m → Bool, Q * (star (krausProd P m s) * Q * krausProd P m s) =
        Q * pinchList L Q := by rw [← Finset.mul_sum, sum_star_mul_krausProd hP Q]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← normTrace_sum]
    rw [hmul_sum, ← Finset.mul_sum, sum_star_mul_self_krausProd hP, sum_star_mul_krausProd hP Q,
      show pinchList (List.ofFn fun k : Fin m ↦ P k.1) Q = pinchList L Q from rfl,
      normTrace_pinchList hL Q, mul_one, hQ.isSelfAdjoint.star_eq, mul_sub,
      hQ.isIdempotentElem.eq, normTrace_sub]
    ring
  have hsum_re : ∑ s : Fin m → Bool, hsNorm ⁅Q, krausProd P m s⁆ ^ 2 =
      2 * (normTrace (star Q * (Q - pinchList L Q))).re := by
    simp_rw [hsNorm_sq, ← star_eq_adjoint]
    rw [← Complex.re_sum, hsum_tr]; norm_num [Complex.mul_re]
  rw [hsum_re]
  refine (two_mul_re_normTrace_sub_pinchList_le hL Q).trans ?_
  simp [L, List.sum_ofFn]

private lemma hsNorm_lie_mul_star_le {Q V : H →ₗ[ℂ] H} (hQ : IsStarProjection Q)
    (hV : ‖V.toContinuousLinearMap‖ ≤ 1) : hsNorm ⁅Q, V * star V⁆ ≤ 2 * hsNorm ⁅Q, V⁆ := by
  have := FiniteDimensional.completeSpace ℂ H
  have hVstar : ‖(star V).toContinuousLinearMap‖ ≤ 1 := by
    rw [star_eq_adjoint, adjoint_toContinuousLinearMap, ContinuousLinearMap.adjoint.norm_map]
    exact hV
  rw [show ⁅Q, V * star V⁆ = ⁅Q, V⁆ * star V - V * star ⁅Q, V⁆ by
    simp only [Ring.lie_def, star_sub, star_mul, hQ.isSelfAdjoint.star_eq]; noncomm_ring]
  nlinarith [hsNorm_sub_le (⁅Q, V⁆ * star V) (V * star ⁅Q, V⁆),
    hsNorm_mul_le_mul_opNorm ⁅Q, V⁆ (star V), hsNorm_mul_le_opNorm_mul V (star ⁅Q, V⁆),
    hsNorm_star ⁅Q, V⁆, hsNorm_nonneg ⁅Q, V⁆]

/-- Quadratic Kraus diagonal defect bound:
$1 - \sum_{s \in \{0,1\}^m} \|V_s V_s^*\|_{\mathrm{HS}}^2 \le 8 m^2 \varepsilon_0^2$. -/
theorem one_sub_sum_hsNorm_krausDiag_sq_le [Nontrivial H] {P : ℕ → (H →ₗ[ℂ] H)} {m : ℕ}
    {ε₀ : ℝ} (hP : ∀ k < m, IsStarProjection (P k))
    (hcomm : ∀ i < m, ∀ j < m, hsNorm ⁅P i, P j⁆ ≤ ε₀) :
    1 - ∑ s : Fin m → Bool, hsNorm (krausProd P m s * star (krausProd P m s)) ^ 2 ≤
      8 * (m : ℝ) ^ 2 * ε₀ ^ 2 := by
  induction m with
  | zero => simp [krausProd]
  | succ m ih =>
    have hPm := hP m (Nat.lt_succ_self m)
    have hP_prev : ∀ k < m, IsStarProjection (P k) := fun k hk ↦ hP k (Nat.lt_succ_of_lt hk)
    have hstep : ∑ s : Fin (m + 1) → Bool,
        hsNorm (krausProd P (m + 1) s * star (krausProd P (m + 1) s)) ^ 2 =
        ∑ s₀ : Fin m → Bool, hsNorm (krausProd P m s₀ * star (krausProd P m s₀)) ^ 2 -
          ∑ s₀ : Fin m → Bool, hsNorm ⁅P m, krausProd P m s₀ * star (krausProd P m s₀)⁆ ^ 2 := by
      rw [← (snocBoolEquiv m).sum_comp, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
      let D := krausProd P m s₀ * star (krausProd P m s₀)
      rw [Fintype.sum_bool, snocBoolEquiv_apply, snocBoolEquiv_apply, krausProd_snoc,
        krausProd_snoc]; dsimp [projBranch]
      rw [star_mul, star_mul, hPm.isSelfAdjoint.star_eq,
        (isStarProjection_compl hPm).isSelfAdjoint.star_eq,
        show P m * krausProd P m s₀ * (star (krausProd P m s₀) * P m) = P m * D * P m by
          dsimp [D]; simp only [mul_assoc],
        show (1 - P m) * krausProd P m s₀ * (star (krausProd P m s₀) * (1 - P m)) =
          (1 - P m) * D * (1 - P m) by dsimp [D]; simp only [mul_assoc],
        hsNorm_mul_sq_add_compl_mul_sq hPm D]
      have hpyth := hsNorm_pinch_sq_add_pinchPerp_sq hPm D
      rw [(hsNorm_pinchPerp_sq hPm D).2] at hpyth; linarith [hpyth]
    have hlie_bound : ∑ s₀ : Fin m → Bool,
        hsNorm ⁅P m, krausProd P m s₀ * star (krausProd P m s₀)⁆ ^ 2 ≤
        16 * (m : ℝ) * ε₀ ^ 2 := by
      calc
        ∑ s₀ : Fin m → Bool, hsNorm ⁅P m, krausProd P m s₀ * star (krausProd P m s₀)⁆ ^ 2
          ≤ ∑ s₀ : Fin m → Bool, (2 * hsNorm ⁅P m, krausProd P m s₀⁆) ^ 2 :=
              Finset.sum_le_sum fun s₀ _ ↦ pow_le_pow_left₀ (hsNorm_nonneg _)
                (hsNorm_lie_mul_star_le hPm (norm_krausProd_le_one hP_prev s₀)) 2
        _ = 4 * ∑ s₀ : Fin m → Bool, hsNorm ⁅P m, krausProd P m s₀⁆ ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 4 * (4 * ∑ k : Fin m, hsNorm ⁅P k.1, P m⁆ ^ 2) :=
              mul_le_mul_of_nonneg_left (sum_hsNorm_lie_krausProd_sq_le hP_prev hPm) (by positivity)
        _ ≤ 4 * (4 * ∑ _ : Fin m, ε₀ ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (hsNorm_nonneg _)
                  (hcomm k.1 (Nat.lt_succ_of_lt k.2) m (Nat.lt_succ_self m)) 2)
                (by positivity)) (by positivity)
        _ = 16 * (m : ℝ) * ε₀ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hprev := ih hP_prev fun i hi j hj ↦ hcomm i (Nat.lt_succ_of_lt hi) j
      (Nat.lt_succ_of_lt hj)
    rw [hstep]; push_cast; nlinarith [sq_nonneg ε₀]

end PinchingAndKraus

end LinearMap

end Papers.arxiv_2607_20135
