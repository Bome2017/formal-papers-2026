module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Jürgen Hemmer, Florian Plaswig,
   Daniel Durstewitz, "A Minimal Interpretable Architecture for Zero-Shot Reconstruction of
   Dynamical Systems", arXiv:2607.14937 (v1), https://arxiv.org/abs/2607.14937. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14937.Defs

/-!
# Uniqueness, Context Parroting, and Closed-Form Least Squares for DynaBase

Formalizes Theorem 1 (uniqueness of recursive affine nearest-neighbor maps under $O(N)$ and
translation equivariance), Theorem 2 (exact equivalence of $\alpha = 0$ DynaBase on delay-embedded
contexts with the context-parroting algorithm, including wrap-around), and the closed-form
ordinary least-squares regression formulas for both $f_{\alpha,\beta}$ and $f_\alpha$.

## Main declarations

- `Papers.«arxiv-2607.14937».IsOrthogonalEquivariant`,
  `Papers.«arxiv-2607.14937».IsTranslationEquivariant`: symmetry predicates for context-dependent
  state-space maps.
- `Papers.«arxiv-2607.14937».scalar_of_commute_orthogonalGroup`: matrices commuting with all
  $Q \in O(N)$ are scalar multiples of the identity.
- `Papers.«arxiv-2607.14937».thm_uniqueness`, `Papers.«arxiv-2607.14937».thm_uniqueness_params`,
  `Papers.«arxiv-2607.14937».dynaBase_orthogonal_and_translation_equivariant`: Theorem 1 and its
  converse.
- `Papers.«arxiv-2607.14937».delayEmbed`, `Papers.«arxiv-2607.14937».contextParrotMotif`,
  `Papers.«arxiv-2607.14937».contextParrotForecast`: delay-coordinate embedding and
  context-parroting forecaster.
- `Papers.«arxiv-2607.14937».thm_parroting_segment`,
  `Papers.«arxiv-2607.14937».thm_parroting_wraparound`: Theorem 2 on the initial motif rollout and
  arbitrary-horizon wrap-around equivalence.
- `Papers.«arxiv-2607.14937».oneStepMSE`, `Papers.«arxiv-2607.14937».thm_ols_normal_equations_iff`,
  `Papers.«arxiv-2607.14937».thm_ols_closed_form`,
  `Papers.«arxiv-2607.14937».thm_selfConsistent_ols_closed_form`: normal equations and closed-form
  one-step least-squares estimators.

## Source correspondence

- `arXiv:2607.14937v1`, Section 3.3 (`thm:uniqueness`), Section 3.4 (`eq:linear-regression`),
  Section 4.1 (`thm:parroting`), Section A.1, Section B.1, and Section B.2.
-/

public section

namespace Papers.arxiv_2607_14937

open scoped BigOperators Matrix

/-! ### Section 1: Uniqueness under $O(N)$ and translation equivariance (Theorem 1) -/

/-- A context-dependent map $F(\bm{C}, \bm{z})$ is $O(N)$-equivariant if
$F(Q\bm{C}, Q\bm{z}) = Q\,F(\bm{C}, \bm{z})$ for every $Q \in O(N)$. -/
def IsOrthogonalEquivariant {N T_C : ℕ}
    (F : (Fin T_C → EuclideanSpace ℝ (Fin N)) →
      EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ (Q : Matrix.orthogonalGroup (Fin N) ℝ)
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (z : EuclideanSpace ℝ (Fin N)),
    F (fun i ↦ orthAction Q (C i)) (orthAction Q z) = orthAction Q (F C z)

/-- A context-dependent map $F(\bm{C}, \bm{z})$ is translation-equivariant if
$F(\bm{C} + \bm{v}, \bm{z} + \bm{v}) = F(\bm{C}, \bm{z}) + \bm{v}$ for every $\bm{v}$. -/
def IsTranslationEquivariant {N T_C : ℕ}
    (F : (Fin T_C → EuclideanSpace ℝ (Fin N)) →
      EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ (v : EuclideanSpace ℝ (Fin N))
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (z : EuclideanSpace ℝ (Fin N)),
    F (fun i ↦ C i + v) (z + v) = F C z + v

private noncomputable def negOrthElem (N : ℕ) : Matrix.orthogonalGroup (Fin N) ℝ :=
  ⟨-1, by
    rw [Unitary.mem_iff]
    simp⟩

private noncomputable def signFlipOrth {N : ℕ} (i : Fin N) : Matrix.orthogonalGroup (Fin N) ℝ :=
  ⟨Matrix.diagonal (fun k ↦ if k = i then (-1 : ℝ) else 1), by
    rw [Unitary.mem_iff]
    constructor <;>
    · ext r s
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
      by_cases hrs : r = s
      · subst hrs
        by_cases hri : r = i <;> simp [hri]
      · simp [hrs]⟩

private noncomputable def swapOrth {N : ℕ} (i j : Fin N) : Matrix.orthogonalGroup (Fin N) ℝ :=
  ⟨Matrix.of (fun r s ↦ if Equiv.swap i j r = s then (1 : ℝ) else 0), by
    rw [Unitary.mem_iff]
    constructor
    · ext r s
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (Equiv.swap i j r)]
      · by_cases hrs : r = s
        · subst hrs; simp [Equiv.swap_apply_self]
        · simp [hrs]
      · intro k _ hk
        have hne : Equiv.swap i j k ≠ r := by
          intro h
          apply hk
          rw [← h, Equiv.swap_apply_self]
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · ext r s
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (Equiv.swap i j r)]
      · by_cases hrs : r = s
        · subst hrs; simp
        · have hne : Equiv.swap i j s ≠ Equiv.swap i j r :=
            (Equiv.swap i j).injective.ne (Ne.symm hrs)
          simp [hrs, hne]
      · intro k _ hk
        simp [Ne.symm hk]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem⟩

/-- Any matrix $M \in \mathbb{R}^{N \times N}$ commuting with every $Q \in O(N)$ is a scalar
multiple $c I_N$ of the identity matrix. -/
theorem scalar_of_commute_orthogonalGroup {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hcomm : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, Q.1 * M = M * Q.1) :
    ∃ c : ℝ, M = c • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  by_cases hN : N = 0
  · subst hN
    refine ⟨0, ?_⟩
    ext i
    exact Fin.elim0 i
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let i₀ : Fin N := ⟨0, hNpos⟩
    refine ⟨M i₀ i₀, ?_⟩
    ext i j
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = i₀
      · subst hi; simp
      · simp only [↓reduceIte]
        have hP := congrFun (congrFun (hcomm (swapOrth i i₀)) i₀) i
        simp only [swapOrth, Matrix.mul_apply, Matrix.of_apply] at hP
        rw [Finset.sum_eq_single (Equiv.swap i i₀ i₀),
          Finset.sum_eq_single (Equiv.swap i i₀ i)] at hP
        · simpa [Equiv.swap_apply_right, Equiv.swap_apply_left] using hP
        · intro k _ hk
          have hne : Equiv.swap i i₀ k ≠ i := by
            intro h
            have h' := congrArg (Equiv.swap i i₀) h
            simp only [Equiv.swap_apply_self] at h'
            exact hk h'
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro k _ hk
          simp only [Equiv.swap_apply_right, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
          exact fun h ↦ absurd h.symm (by simpa [Equiv.swap_apply_right] using hk)
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hij, ↓reduceIte]
      have hD := congrFun (congrFun (hcomm (signFlipOrth i)) i) j
      simp only [signFlipOrth, Matrix.diagonal_mul, Matrix.mul_diagonal, ↓reduceIte,
        Ne.symm hij] at hD
      linarith

/-- The only vector in $\mathbb{R}^N$ fixed by every $Q \in O(N)$ is $\bm{0}$. -/
theorem eq_zero_of_fixed_orthogonalGroup {N : ℕ} (h : EuclideanSpace ℝ (Fin N))
    (hfix : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, orthAction Q h = h) :
    h = 0 := by
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) (hfix (negOrthElem N))
  simp only [negOrthElem, orthAction_apply, Matrix.neg_apply, Matrix.one_apply, neg_ite, neg_zero,
    ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
  have h0 : h.ofLp i = 0 := by linarith
  exact h0

private theorem commute_of_mulVec_comm {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hvec : ∀ (Q : Matrix.orthogonalGroup (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)),
      WithLp.toLp 2 (M.mulVec (WithLp.ofLp (orthAction Q x))) =
        orthAction Q (WithLp.toLp 2 (M.mulVec (WithLp.ofLp x)))) :
    ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, Q.1 * M = M * Q.1 := by
  intro Q
  ext i j
  let e : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) (hvec Q e)
  simp only [orthAction_apply, e, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  exact h.symm

private def twoPointCtx {N T_C : ℕ} (u w : EuclideanSpace ℝ (Fin N)) :
    Fin T_C → EuclideanSpace ℝ (Fin N) :=
  fun i ↦ if i.1 = 1 then w else u

private theorem nnIndex_twoPointCtx_zero {N T_C : ℕ} (hT : 2 ≤ T_C)
    (u w z : EuclideanSpace ℝ (Fin N)) (huw : ‖u - z‖ ≤ ‖w - z‖) :
    nnIndex (twoPointCtx u w) hT z = ⟨0, by omega⟩ := by
  rw [nnIndex_eq_iff]
  refine ⟨fun s ↦ ?_, fun s _ ↦ Fin.le_def.mpr (Nat.zero_le s.1)⟩
  have h01 : (0 : ℕ) ≠ 1 := by decide
  by_cases hs1 : s.1 = 1
  · simp only [twoPointCtx, val_ctxIdx0, hs1, h01, ↓reduceIte]
    exact huw
  · simp only [twoPointCtx, val_ctxIdx0, hs1, h01, ↓reduceIte]
    exact le_rfl

private theorem recursiveAffineNN_twoPointCtx {N T_C : ℕ}
    (A B₁ B₂ : Matrix (Fin N) (Fin N) ℝ) (h : EuclideanSpace ℝ (Fin N))
    (hT : 2 ≤ T_C) (u w z : EuclideanSpace ℝ (Fin N)) (huw : ‖u - z‖ ≤ ‖w - z‖) :
    recursiveAffineNN A B₁ B₂ h (twoPointCtx u w) hT z =
      WithLp.toLp 2 (A.mulVec (WithLp.ofLp z)) +
        WithLp.toLp 2 (B₁.mulVec (WithLp.ofLp u)) +
        WithLp.toLp 2 (B₂.mulVec (WithLp.ofLp w)) + h := by
  have h01 : (0 : ℕ) ≠ 1 := by decide
  rw [recursiveAffineNN_def]
  simp only [nnIndex_twoPointCtx_zero hT u w z huw, twoPointCtx, val_ctxIdx0, val_ctxIdx1,
    h01, ↓reduceIte]

private theorem dynaBase_eq {N T_C : ℕ} (C : Fin T_C → EuclideanSpace ℝ (Fin N))
    (hT : 2 ≤ T_C) (α β : ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    dynaBase C hT α β z =
      α • (z - C (ctxIdx1 hT (nnIndex C hT z))) +
        β • (C (ctxIdx0 hT (nnIndex C hT z)) - C (ctxIdx1 hT (nnIndex C hT z))) +
        C (ctxIdx1 hT (nnIndex C hT z)) :=
  sub_eq_iff_eq_add.mp (dynaBase_reparam C hT α β z)

/-- **Theorem 1** (`thm:uniqueness`): Any recursive affine nearest-neighbor map that is both
$O(N)$-equivariant and translation-equivariant belongs to the two-parameter DynaBase family
$f_{\alpha,\beta}(\bm{z}) = \alpha\bm{z} + \beta\bm{c}_{\tau(\bm{z})}
+ (1 - \alpha - \beta)\bm{c}_{\tau(\bm{z})+1}$. -/
theorem thm_uniqueness {N T_C : ℕ} (hT : 2 ≤ T_C)
    (A B₁ B₂ : Matrix (Fin N) (Fin N) ℝ) (h : EuclideanSpace ℝ (Fin N))
    (horth : IsOrthogonalEquivariant (fun C ↦ recursiveAffineNN A B₁ B₂ h C hT))
    (htrans : IsTranslationEquivariant (fun C ↦ recursiveAffineNN A B₁ B₂ h C hT)) :
    ∃ α β : ℝ, ∀ (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (z : EuclideanSpace ℝ (Fin N)),
      recursiveAffineNN A B₁ B₂ h C hT z = dynaBase C hT α β z := by
  have hctxOrth : ∀ (Q : Matrix.orthogonalGroup (Fin N) ℝ) (u w : EuclideanSpace ℝ (Fin N)),
      (fun i : Fin T_C ↦ orthAction Q (twoPointCtx u w i)) =
        twoPointCtx (orthAction Q u) (orthAction Q w) := by
    intro Q u w
    ext i
    simp only [twoPointCtx]
    split_ifs <;> rfl
  have hh0 : h = 0 := by
    apply eq_zero_of_fixed_orthogonalGroup
    intro Q
    have h0 := horth Q (twoPointCtx 0 0) 0
    dsimp only at h0
    rw [hctxOrth, orthAction_zero,
      recursiveAffineNN_twoPointCtx A B₁ B₂ h hT 0 0 0 le_rfl] at h0
    simpa using h0.symm
  subst hh0
  have hA_comm : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, Q.1 * A = A * Q.1 := by
    apply commute_of_mulVec_comm
    intro Q z
    have hz := horth Q (twoPointCtx 0 0) z
    dsimp only at hz
    rw [hctxOrth, orthAction_zero,
      recursiveAffineNN_twoPointCtx A B₁ B₂ 0 hT 0 0 (orthAction Q z) le_rfl,
      recursiveAffineNN_twoPointCtx A B₁ B₂ 0 hT 0 0 z le_rfl] at hz
    simpa using hz
  have hB₂_comm : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, Q.1 * B₂ = B₂ * Q.1 := by
    apply commute_of_mulVec_comm
    intro Q w
    have hw := horth Q (twoPointCtx 0 w) 0
    dsimp only at hw
    rw [hctxOrth, orthAction_zero,
      recursiveAffineNN_twoPointCtx A B₁ B₂ 0 hT 0 (orthAction Q w) 0 (by simp),
      recursiveAffineNN_twoPointCtx A B₁ B₂ 0 hT 0 w 0 (by simp)] at hw
    simpa using hw
  have hAB₁_comm : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, Q.1 * (A + B₁) = (A + B₁) * Q.1 := by
    apply commute_of_mulVec_comm
    intro Q u
    have hu := horth Q (twoPointCtx u 0) u
    dsimp only at hu
    rw [hctxOrth, orthAction_zero,
      recursiveAffineNN_twoPointCtx A B₁ B₂ 0 hT (orthAction Q u) 0 (orthAction Q u) (by simp),
      recursiveAffineNN_twoPointCtx A B₁ B₂ 0 hT u 0 u (by simp)] at hu
    have hu' : WithLp.toLp 2 ((A + B₁).mulVec (WithLp.ofLp (orthAction Q u))) =
        orthAction Q (WithLp.toLp 2 ((A + B₁).mulVec (WithLp.ofLp u))) := by
      convert hu using 1
      · ext i; simp [Matrix.add_mulVec]
      · congr 1; ext i; simp [Matrix.add_mulVec]
    exact hu'
  obtain ⟨α, hA⟩ := scalar_of_commute_orthogonalGroup A hA_comm
  obtain ⟨γ, hB₂⟩ := scalar_of_commute_orthogonalGroup B₂ hB₂_comm
  obtain ⟨δ, hAB₁⟩ := scalar_of_commute_orthogonalGroup (A + B₁) hAB₁_comm
  have hB₁ : B₁ = (δ - α) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    have h1 : B₁ = (A + B₁) - A := by abel
    rw [h1, hAB₁, hA, sub_smul]
  have heval : ∀ (a b c : ℝ) (C : Fin T_C → EuclideanSpace ℝ (Fin N))
      (z : EuclideanSpace ℝ (Fin N)),
      recursiveAffineNN (a • 1) (b • 1) (c • 1) 0 C hT z =
        a • z + b • C (ctxIdx0 hT (nnIndex C hT z)) +
          c • C (ctxIdx1 hT (nnIndex C hT z)) := by
    intro a b c C z
    rw [recursiveAffineNN_def]
    ext i
    simp [Matrix.smul_mulVec]
  by_cases hN : N = 0
  · subst hN
    refine ⟨0, 0, fun C z ↦ ?_⟩
    exact Subsingleton.elim _ _
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let e₀ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Pi.single ⟨0, hNpos⟩ (1 : ℝ))
    have hshift : (fun i : Fin T_C ↦ twoPointCtx (0 : EuclideanSpace ℝ (Fin N)) 0 i + e₀) =
        twoPointCtx e₀ e₀ := by
      ext i
      simp only [twoPointCtx]
      split_ifs <;> simp
    have htr := htrans e₀ (twoPointCtx 0 0) 0
    dsimp only at htr
    rw [hshift, zero_add, hA, hB₁, hB₂,
      recursiveAffineNN_twoPointCtx (α • 1) ((δ - α) • 1) (γ • 1) 0 hT 0 0 0 le_rfl,
      recursiveAffineNN_twoPointCtx (α • 1) ((δ - α) • 1) (γ • 1) 0 hT e₀ e₀ e₀ le_rfl] at htr
    have htr0 := congrFun (congrArg WithLp.ofLp htr) ⟨0, hNpos⟩
    simp only [e₀, Matrix.smul_mulVec, Matrix.one_mulVec, WithLp.ofLp_add, WithLp.ofLp_zero,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      mul_zero, zero_add] at htr0
    have hγ : γ = 1 - α - (δ - α) := by linarith
    refine ⟨α, δ - α, fun C z ↦ ?_⟩
    rw [hA, hB₁, hB₂, hγ, heval, dynaBase_eq]
    module

/-- Uniqueness of the parameters $(\alpha, \beta)$ in Theorem 1 whenever $N \ge 1$. -/
theorem thm_uniqueness_params {N T_C : ℕ} (hN : 1 ≤ N) (hT : 2 ≤ T_C)
    {α₁ β₁ α₂ β₂ : ℝ}
    (heq : ∀ (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (z : EuclideanSpace ℝ (Fin N)),
      dynaBase C hT α₁ β₁ z = dynaBase C hT α₂ β₂ z) :
    α₁ = α₂ ∧ β₁ = β₂ := by
  let e₀ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ (1 : ℝ))
  have h1 := congrFun (congrArg WithLp.ofLp (heq (twoPointCtx 0 0) e₀)) ⟨0, by omega⟩
  have h2 := congrFun (congrArg WithLp.ofLp (heq (twoPointCtx e₀ 0) e₀)) ⟨0, by omega⟩
  have h01 : (0 : ℕ) ≠ 1 := by decide
  simp only [dynaBase_eq, nnIndex_twoPointCtx_zero hT 0 0 e₀ le_rfl,
    nnIndex_twoPointCtx_zero hT e₀ 0 e₀ (by simp), twoPointCtx, val_ctxIdx0, val_ctxIdx1,
    h01, ↓reduceIte, e₀, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
    WithLp.ofLp_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
    Pi.single_eq_same, smul_eq_mul] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Converse to Theorem 1: every DynaBase map $f_{\alpha,\beta}$ is both $O(N)$-equivariant and
translation-equivariant. -/
theorem dynaBase_orthogonal_and_translation_equivariant {N T_C : ℕ}
    (hT : 2 ≤ T_C) (α β : ℝ) :
    IsOrthogonalEquivariant (fun C : Fin T_C → EuclideanSpace ℝ (Fin N) ↦ dynaBase C hT α β) ∧
      IsTranslationEquivariant
        (fun C : Fin T_C → EuclideanSpace ℝ (Fin N) ↦ dynaBase C hT α β) := by
  refine ⟨fun Q C z ↦ ?_, fun v C z ↦ ?_⟩
  · simp only [dynaBase_eq, nnIndex_orthogonal Q C hT z, orthAction_add, orthAction_sub,
      orthAction_smul]
  · simp only [dynaBase_eq, nnIndex_translate v C hT z, add_sub_add_right_eq_sub]
    module

/-! ### Section 2: Reduction to context parroting (Theorem 2) -/

/-- Delay-coordinate embedding $\overline{\bm{c}}_s = (c_s, c_{s+1}, \dots, c_{s+D-1})
\in \mathbb{R}^D$ of a scalar context time series $c : \mathrm{Fin}\,T_C \to \mathbb{R}$. -/
@[expose] noncomputable def delayEmbed {T_C : ℕ} (c : Fin T_C → ℝ) (D : ℕ)
    (hDT : D ≤ T_C) (s : Fin (T_C - D + 1)) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (fun d : Fin D ↦ c ⟨s.1 + d.1, by omega⟩)

@[simp]
theorem delayEmbed_apply {T_C : ℕ} (c : Fin T_C → ℝ) (D : ℕ)
    (hDT : D ≤ T_C) (s : Fin (T_C - D + 1)) (d : Fin D) :
    delayEmbed c D hDT s d = c ⟨s.1 + d.1, by omega⟩ :=
  rfl

/-- Best-matching motif index $s^\star \in \{0, \dots, T_C - 2D - 1\}$ minimizing Euclidean
distance $\|\overline{\bm{c}}_s - \overline{\bm{c}}_{T_C - D}\|_2$ to the trailing delay vector,
with smallest-index tie-breaking. -/
noncomputable def contextParrotMotif {T_C : ℕ} (c : Fin T_C → ℝ) (D : ℕ)
    (hD : 1 ≤ D) (h2D : 2 * D + 1 ≤ T_C) : Fin (T_C - 2 * D) :=
  let _ : Nonempty (Fin (T_C - 2 * D)) := ⟨⟨0, by omega⟩⟩
  let zTail := delayEmbed c D (by omega) ⟨T_C - D, by omega⟩
  let dist (s : Fin (T_C - 2 * D)) : ℝ :=
    ‖delayEmbed c D (by omega) ⟨s.1, by omega⟩ - zTail‖
  let minDist : ℝ := Finset.univ.inf' Finset.univ_nonempty dist
  let minimizers : Finset (Fin (T_C - 2 * D)) :=
    Finset.univ.filter (fun s ↦ dist s = minDist)
  have hne : minimizers.Nonempty := by
    obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty dist
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs.symm⟩⟩
  minimizers.min' hne

private theorem contextParrotMotif_le {T_C : ℕ} (c : Fin T_C → ℝ) (D : ℕ)
    (hD : 1 ≤ D) (h2D : 2 * D + 1 ≤ T_C) (s : Fin (T_C - 2 * D)) :
    ‖delayEmbed c D (by omega) ⟨(contextParrotMotif c D hD h2D).1, by omega⟩ -
      delayEmbed c D (by omega) ⟨T_C - D, by omega⟩‖ ≤
    ‖delayEmbed c D (by omega) ⟨s.1, by omega⟩ -
      delayEmbed c D (by omega) ⟨T_C - D, by omega⟩‖ := by
  let _ : Nonempty (Fin (T_C - 2 * D)) := ⟨⟨0, by omega⟩⟩
  let zTail := delayEmbed c D (by omega) ⟨T_C - D, by omega⟩
  let dist (r : Fin (T_C - 2 * D)) : ℝ :=
    ‖delayEmbed c D (by omega) ⟨r.1, by omega⟩ - zTail‖
  have hmem : contextParrotMotif c D hD h2D ∈
      Finset.univ.filter (fun r ↦ dist r = Finset.univ.inf' Finset.univ_nonempty dist) :=
    Finset.min'_mem _ _
  change dist (contextParrotMotif c D hD h2D) ≤ dist s
  rw [(Finset.mem_filter.mp hmem).2]
  exact Finset.inf'_le dist (Finset.mem_univ s)

private theorem contextParrotMotif_min_of_eq {T_C : ℕ} (c : Fin T_C → ℝ) (D : ℕ)
    (hD : 1 ≤ D) (h2D : 2 * D + 1 ≤ T_C) (s : Fin (T_C - 2 * D))
    (hs : ‖delayEmbed c D (by omega) ⟨s.1, by omega⟩ -
        delayEmbed c D (by omega) ⟨T_C - D, by omega⟩‖ =
      ‖delayEmbed c D (by omega) ⟨(contextParrotMotif c D hD h2D).1, by omega⟩ -
        delayEmbed c D (by omega) ⟨T_C - D, by omega⟩‖) :
    contextParrotMotif c D hD h2D ≤ s := by
  let _ : Nonempty (Fin (T_C - 2 * D)) := ⟨⟨0, by omega⟩⟩
  let zTail := delayEmbed c D (by omega) ⟨T_C - D, by omega⟩
  let dist (r : Fin (T_C - 2 * D)) : ℝ :=
    ‖delayEmbed c D (by omega) ⟨r.1, by omega⟩ - zTail‖
  have hmem : contextParrotMotif c D hD h2D ∈
      Finset.univ.filter (fun r ↦ dist r = Finset.univ.inf' Finset.univ_nonempty dist) :=
    Finset.min'_mem _ _
  have hmin : dist (contextParrotMotif c D hD h2D) =
      Finset.univ.inf' Finset.univ_nonempty dist := (Finset.mem_filter.mp hmem).2
  exact Finset.min'_le _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs.trans hmin⟩)

/-- Single-step state transition of the context-parroting algorithm (updating the current offset
$k$ past the matched motif $s^\star$, and re-querying the tail once $s^\star + k = T_C - D$). -/
noncomputable def contextParrotStep {T_C : ℕ} (c : Fin T_C → ℝ) (D : ℕ)
    (hD : 1 ≤ D) (h2D : 2 * D + 1 ≤ T_C) (k : ℕ) : ℕ :=
  let sStar := (contextParrotMotif c D hD h2D).1
  if sStar + k < T_C - D then k + 1 else 1

/-- Multi-step scalar forecast $x_t$ ($t \ge 1$) produced by the context-parroting algorithm:
after locating the best-matching motif $s^\star$, it emits $c_{s^\star + t + D - 1}$ for
$1 \le t \le T_C - D - s^\star$ and wraps around by re-querying the tail once
$s^\star + t = T_C - D$. -/
noncomputable def contextParrotForecast {T_C : ℕ} (c : Fin T_C → ℝ) (D : ℕ)
    (hD : 1 ≤ D) (h2D : 2 * D + 1 ≤ T_C) (t : ℕ) : ℝ :=
  let sStar := (contextParrotMotif c D hD h2D).1
  let period := T_C - D - sStar
  let offset := (t - 1) % period + 1
  have hper : 0 < period := by
    have hs := (contextParrotMotif c D hD h2D).2
    omega
  have hoff : offset ≤ period := Nat.succ_le_of_lt (Nat.mod_lt _ hper)
  c ⟨sStar + offset + D - 1, by omega⟩

private theorem dynaBaseOrbit_add {X : Type*} (f : X → X) (z₀ : X) (a b : ℕ) :
    dynaBaseOrbit f z₀ (a + b) = dynaBaseOrbit f (dynaBaseOrbit f z₀ b) a := by
  induction a with
  | zero => simp
  | succ a ih => simp [Nat.succ_add, ih]

/-- **Theorem 2, part (i)–(ii)** (`thm:parroting`, motif match and initial segment):
For $D \ge 1$, $T_C \ge 2D + 1$, injective delay embedding $\overline{\bm{C}}$, and
$\bm{z}_0 = \overline{\bm{c}}_{T_C - D}$, whenever $\tau(\bm{z}_0) \le T_C - 2D - 1$,
$\tau(\bm{z}_0)$ coincides with the context-parroting motif index $s^\star$, and for every
$1 \le t \le T_C - D - s^\star$ the $\alpha = 0$ DynaBase trajectory satisfies
$\bm{z}_t = \overline{\bm{c}}_{s^\star + t}$ with last coordinate
$z_{t, D-1} = c_{s^\star + t + D - 1}$. -/
theorem thm_parroting_segment {T_C : ℕ} (c : Fin T_C → ℝ) (D : ℕ)
    (hD : 1 ≤ D) (h2D : 2 * D + 1 ≤ T_C)
    (hinj : Function.Injective (delayEmbed c D (by omega)))
    (hmatch : (nnIndex (delayEmbed c D (by omega)) (by omega)
      (delayEmbed c D (by omega) ⟨T_C - D, by omega⟩)).1 ≤ T_C - 2 * D - 1) :
    let Cbar := delayEmbed c D (by omega)
    let hM : 2 ≤ T_C - D + 1 := by omega
    let z₀ := Cbar ⟨T_C - D, by omega⟩
    let sStar := (contextParrotMotif c D hD h2D).1
    (nnIndex Cbar hM z₀).1 = sStar ∧
      ∀ (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ T_C - D - sStar),
        dynaBaseOrbit (selfConsistentDynaBase Cbar hM 0) z₀ t =
          Cbar ⟨sStar + t, by omega⟩ ∧
        dynaBaseOrbit (selfConsistentDynaBase Cbar hM 0) z₀ t ⟨D - 1, by omega⟩ =
          c ⟨sStar + t + D - 1, by omega⟩ := by
  intro Cbar hM z₀ sStar
  have hs0 : (nnIndex Cbar hM z₀).1 = sStar := by
    have hm' : (nnIndex Cbar hM z₀).1 ≤ T_C - 2 * D - 1 := hmatch
    let idx0 : Fin (T_C - 2 * D) := ⟨(nnIndex Cbar hM z₀).1, by omega⟩
    have hge : contextParrotMotif c D hD h2D ≤ idx0 := by
      apply contextParrotMotif_min_of_eq
      apply le_antisymm
      · exact nnIndex_le Cbar hM z₀ ⟨sStar, by omega⟩
      · exact contextParrotMotif_le c D hD h2D idx0
    have hle : idx0 ≤ contextParrotMotif c D hD h2D := by
      apply nnIndex_min_of_eq Cbar hM z₀ ⟨sStar, by omega⟩
      apply le_antisymm
      · exact contextParrotMotif_le c D hD h2D idx0
      · exact nnIndex_le Cbar hM z₀ ⟨sStar, by omega⟩
    exact congrArg Fin.val (le_antisymm hle hge)
  refine ⟨hs0, ?_⟩
  have horbit : ∀ (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ T_C - D - sStar),
      dynaBaseOrbit (selfConsistentDynaBase Cbar hM 0) z₀ t = Cbar ⟨sStar + t, by omega⟩ := by
    intro t
    induction t with
    | zero =>
      intro ht1
      omega
    | succ k ih =>
      intro _ ht2
      by_cases hk : k = 0
      · subst hk
        simp only [dynaBaseOrbit_succ, dynaBaseOrbit_zero, selfConsistentDynaBase_zero]
        congr 1
        ext
        simp [val_ctxIdx1, hs0]
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        rw [dynaBaseOrbit_succ, ih hk1 (by omega), selfConsistentDynaBase_zero]
        let idxK : Fin (T_C - D + 1 - 1) := ⟨sStar + k, by omega⟩
        have hnn : nnIndex Cbar hM (Cbar ⟨sStar + k, by omega⟩) = idxK := by
          have hctx : Cbar ⟨sStar + k, by omega⟩ = Cbar (ctxIdx0 hM idxK) := rfl
          rw [hctx]
          refine nnIndex_eq_of_eq Cbar hM idxK (fun r hr hEq ↦ ?_)
          have hval := Fin.ext_iff.mp (hinj hEq)
          simp only [val_ctxIdx0, idxK] at hval
          exact Nat.ne_of_lt hr hval
        rw [hnn]
        congr 1
  intro t ht1 ht2
  refine ⟨horbit t ht1 ht2, ?_⟩
  rw [horbit t ht1 ht2]
  simp only [Cbar, delayEmbed_apply]
  congr 1
  ext
  dsimp
  omega

/-- **Theorem 2, part (iii)** (`thm:parroting`, wrap-around equivalence at all horizons):
Under the hypotheses of `thm_parroting_segment`, the trajectory returns to $\bm{z}_0$ at
$t = T_C - D - s^\star$, and for every forecast horizon $t \ge 1$ the last coordinate of the
$\alpha = 0$ DynaBase rollout equals `contextParrotForecast c D hD h2D t`. -/
theorem thm_parroting_wraparound {T_C : ℕ} (c : Fin T_C → ℝ) (D : ℕ)
    (hD : 1 ≤ D) (h2D : 2 * D + 1 ≤ T_C)
    (hinj : Function.Injective (delayEmbed c D (by omega)))
    (hmatch : (nnIndex (delayEmbed c D (by omega)) (by omega)
      (delayEmbed c D (by omega) ⟨T_C - D, by omega⟩)).1 ≤ T_C - 2 * D - 1) :
    let Cbar := delayEmbed c D (by omega)
    let hM : 2 ≤ T_C - D + 1 := by omega
    let z₀ := Cbar ⟨T_C - D, by omega⟩
    let sStar := (contextParrotMotif c D hD h2D).1
    dynaBaseOrbit (selfConsistentDynaBase Cbar hM 0) z₀ (T_C - D - sStar) = z₀ ∧
      ∀ (t : ℕ), 1 ≤ t →
        dynaBaseOrbit (selfConsistentDynaBase Cbar hM 0) z₀ t ⟨D - 1, by omega⟩ =
          contextParrotForecast c D hD h2D t := by
  intro Cbar hM z₀ sStar
  obtain ⟨_, hseg⟩ := thm_parroting_segment c D hD h2D hinj hmatch
  have hsBound := (contextParrotMotif c D hD h2D).2
  let period := T_C - D - sStar
  have hperPos : 0 < period := by omega
  have hreturn : dynaBaseOrbit (selfConsistentDynaBase Cbar hM 0) z₀ period = z₀ := by
    have hL := (hseg period (by omega) le_rfl).1
    rw [hL]
    congr 1
    ext
    dsimp [period, sStar]
    omega
  refine ⟨hreturn, ?_⟩
  have hmul : ∀ q : ℕ,
      dynaBaseOrbit (selfConsistentDynaBase Cbar hM 0) z₀ (q * period) = z₀ := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hadd : (q + 1) * period = period + q * period := by ring
      rw [hadd, dynaBaseOrbit_add, ih, hreturn]
  intro t ht1
  let q := (t - 1) / period
  let offset := (t - 1) % period + 1
  have hoff1 : 1 ≤ offset := Nat.le_add_left 1 _
  have hoff2 : offset ≤ period := Nat.succ_le_of_lt (Nat.mod_lt _ hperPos)
  have htDecomp : t = offset + q * period := by
    have hdm : q * period + (t - 1) % period = t - 1 := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod (t - 1) period
    dsimp only [offset]
    omega
  have horbPeriodic : dynaBaseOrbit (selfConsistentDynaBase Cbar hM 0) z₀ t =
      dynaBaseOrbit (selfConsistentDynaBase Cbar hM 0) z₀ offset := by
    rw [htDecomp, dynaBaseOrbit_add, hmul q]
  rw [horbPeriodic]
  exact (hseg offset hoff1 hoff2).2

/-! ### Section 3: Closed-form one-step least-squares regression (`eq:linear-regression`) -/

/-- One-step squared prediction error $\sum_{i=1}^M \|f_{\alpha,\beta}(\bm{z}_i) - \bm{z}'_i\|_2^2$
over training pairs $(\bm{z}_i, \bm{z}'_i)$. -/
noncomputable def oneStepMSE {N T_C M : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (z z' : Fin M → EuclideanSpace ℝ (Fin N)) (α β : ℝ) : ℝ :=
  ∑ i : Fin M, ‖dynaBase C hT α β (z i) - z' i‖ ^ 2

private noncomputable def olsFeat1 {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  x - C (ctxIdx1 hT (nnIndex C hT x))

private noncomputable def olsFeat2 {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  C (ctxIdx0 hT (nnIndex C hT x)) - C (ctxIdx1 hT (nnIndex C hT x))

private noncomputable def olsResp {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (x x' : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  x' - C (ctxIdx1 hT (nnIndex C hT x))

/-- $(1, 1)$ entry of the design Gram matrix $\bm{A}^\top \bm{A}$. -/
noncomputable def olsGram11 {N T_C M : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (z : Fin M → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin M, @inner ℝ _ _ (olsFeat1 C hT (z i)) (olsFeat1 C hT (z i))

/-- $(1, 2)$ entry of the design Gram matrix $\bm{A}^\top \bm{A}$. -/
noncomputable def olsGram12 {N T_C M : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (z : Fin M → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin M, @inner ℝ _ _ (olsFeat1 C hT (z i)) (olsFeat2 C hT (z i))

/-- $(2, 2)$ entry of the design Gram matrix $\bm{A}^\top \bm{A}$. -/
noncomputable def olsGram22 {N T_C M : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (z : Fin M → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin M, @inner ℝ _ _ (olsFeat2 C hT (z i)) (olsFeat2 C hT (z i))

/-- First entry of the normal-equation right-hand side $\bm{A}^\top \bm{b}$. -/
noncomputable def olsRhs1 {N T_C M : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (z z' : Fin M → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin M, @inner ℝ _ _ (olsFeat1 C hT (z i)) (olsResp C hT (z i) (z' i))

/-- Second entry of the normal-equation right-hand side $\bm{A}^\top \bm{b}$. -/
noncomputable def olsRhs2 {N T_C M : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (z z' : Fin M → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin M, @inner ℝ _ _ (olsFeat2 C hT (z i)) (olsResp C hT (z i) (z' i))

private theorem inner_add_self_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e δ : E) :
    @inner ℝ E _ (e + δ) (e + δ) =
      @inner ℝ E _ e e + 2 * @inner ℝ E _ δ e + @inner ℝ E _ δ δ := by
  calc
    @inner ℝ E _ (e + δ) (e + δ) =
        @inner ℝ E _ e (e + δ) + @inner ℝ E _ δ (e + δ) := inner_add_left _ _ _
    _ = (@inner ℝ E _ e e + @inner ℝ E _ e δ) + (@inner ℝ E _ δ e + @inner ℝ E _ δ δ) := by
        rw [inner_add_right, inner_add_right]
    _ = @inner ℝ E _ e e + 2 * @inner ℝ E _ δ e + @inner ℝ E _ δ δ := by
        rw [real_inner_comm e δ]
        ring

private theorem oneStepMSE_expand {N T_C M : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (z z' : Fin M → EuclideanSpace ℝ (Fin N)) (α₀ β₀ α β : ℝ) :
    oneStepMSE C hT z z' α β - oneStepMSE C hT z z' α₀ β₀ =
      2 * (α - α₀) * (olsGram11 C hT z * α₀ + olsGram12 C hT z * β₀ - olsRhs1 C hT z z') +
      2 * (β - β₀) * (olsGram12 C hT z * α₀ + olsGram22 C hT z * β₀ - olsRhs2 C hT z z') +
      ∑ i : Fin M, ‖(α - α₀) • olsFeat1 C hT (z i) + (β - β₀) • olsFeat2 C hT (z i)‖ ^ 2 := by
  let dα := α - α₀
  let dβ := β - β₀
  have hpoint : ∀ i : Fin M,
      ‖dynaBase C hT α β (z i) - z' i‖ ^ 2 - ‖dynaBase C hT α₀ β₀ (z i) - z' i‖ ^ 2 =
        2 * dα * @inner ℝ _ _ (olsFeat1 C hT (z i))
          (α₀ • olsFeat1 C hT (z i) + β₀ • olsFeat2 C hT (z i) - olsResp C hT (z i) (z' i)) +
        2 * dβ * @inner ℝ _ _ (olsFeat2 C hT (z i))
          (α₀ • olsFeat1 C hT (z i) + β₀ • olsFeat2 C hT (z i) - olsResp C hT (z i) (z' i)) +
        ‖dα • olsFeat1 C hT (z i) + dβ • olsFeat2 C hT (z i)‖ ^ 2 := by
    intro i
    set u := olsFeat1 C hT (z i)
    set w := olsFeat2 C hT (z i)
    set b := olsResp C hT (z i) (z' i)
    have he0 : dynaBase C hT α₀ β₀ (z i) - z' i = α₀ • u + β₀ • w - b := by
      have hr := dynaBase_reparam C hT α₀ β₀ (z i)
      dsimp [u, w, b, olsFeat1, olsFeat2, olsResp]
      calc
        dynaBase C hT α₀ β₀ (z i) - z' i =
            (dynaBase C hT α₀ β₀ (z i) - C (ctxIdx1 hT (nnIndex C hT (z i)))) -
              (z' i - C (ctxIdx1 hT (nnIndex C hT (z i)))) := by abel
        _ = _ := by rw [hr]
    have he1 : dynaBase C hT α β (z i) - z' i = (α₀ • u + β₀ • w - b) + (dα • u + dβ • w) := by
      have hr := dynaBase_reparam C hT α β (z i)
      dsimp [dα, dβ, u, w, b, olsFeat1, olsFeat2, olsResp]
      calc
        dynaBase C hT α β (z i) - z' i =
            (dynaBase C hT α β (z i) - C (ctxIdx1 hT (nnIndex C hT (z i)))) -
              (z' i - C (ctxIdx1 hT (nnIndex C hT (z i)))) := by abel
        _ = α • (z i - C (ctxIdx1 hT (nnIndex C hT (z i)))) +
              β • (C (ctxIdx0 hT (nnIndex C hT (z i))) - C (ctxIdx1 hT (nnIndex C hT (z i)))) -
              (z' i - C (ctxIdx1 hT (nnIndex C hT (z i)))) := by rw [hr]
        _ = _ := by module
    rw [he0, he1, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    set e := α₀ • u + β₀ • w - b
    set δ := dα • u + dβ • w
    have hδe : @inner ℝ _ _ δ e = dα * @inner ℝ _ _ u e + dβ * @inner ℝ _ _ w e := by
      dsimp [δ]
      rw [inner_add_left, inner_smul_left, inner_smul_left]
      simp
    rw [inner_add_self_real e δ, hδe]
    ring
  simp only [oneStepMSE, ← Finset.sum_sub_distrib, hpoint, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have hsum1 : ∑ i : Fin M, @inner ℝ _ _ (olsFeat1 C hT (z i))
      (α₀ • olsFeat1 C hT (z i) + β₀ • olsFeat2 C hT (z i) - olsResp C hT (z i) (z' i)) =
      olsGram11 C hT z * α₀ + olsGram12 C hT z * β₀ - olsRhs1 C hT z z' := by
    simp only [inner_sub_right, inner_add_right, inner_smul_right, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, olsGram11, olsGram12, olsRhs1]
    ring
  have hsum2 : ∑ i : Fin M, @inner ℝ _ _ (olsFeat2 C hT (z i))
      (α₀ • olsFeat1 C hT (z i) + β₀ • olsFeat2 C hT (z i) - olsResp C hT (z i) (z' i)) =
      olsGram12 C hT z * α₀ + olsGram22 C hT z * β₀ - olsRhs2 C hT z z' := by
    simp only [inner_sub_right, inner_add_right, inner_smul_right, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, olsGram12, olsGram22, olsRhs2, real_inner_comm]
    ring
  rw [hsum1, hsum2]

/-- **Normal-equation characterization** (`eq:linear-regression`): $(\alpha_0, \beta_0)$ is a
global minimizer of the one-step squared error `oneStepMSE` if and only if it satisfies the
$2 \times 2$ normal equations $\bm{A}^\top \bm{A} [\alpha_0, \beta_0]^\top = \bm{A}^\top \bm{b}$. -/
theorem thm_ols_normal_equations_iff {N T_C M : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (z z' : Fin M → EuclideanSpace ℝ (Fin N)) (α₀ β₀ : ℝ) :
    (∀ α β : ℝ, oneStepMSE C hT z z' α₀ β₀ ≤ oneStepMSE C hT z z' α β) ↔
      olsGram11 C hT z * α₀ + olsGram12 C hT z * β₀ = olsRhs1 C hT z z' ∧
      olsGram12 C hT z * α₀ + olsGram22 C hT z * β₀ = olsRhs2 C hT z z' := by
  constructor
  · intro hmin
    let g₁ := olsGram11 C hT z * α₀ + olsGram12 C hT z * β₀ - olsRhs1 C hT z z'
    let g₂ := olsGram12 C hT z * α₀ + olsGram22 C hT z * β₀ - olsRhs2 C hT z z'
    have hg1 : g₁ = 0 := by
      let Q₁ := ∑ i : Fin M, ‖olsFeat1 C hT (z i)‖ ^ 2
      have hQ1 : 0 ≤ Q₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hstep : ∀ t : ℝ, 0 ≤ 2 * t * g₁ + t ^ 2 * Q₁ := by
        intro t
        have h := sub_nonneg.mpr (hmin (α₀ + t) β₀)
        rw [oneStepMSE_expand] at h
        have hsum : ∑ i : Fin M,
            ‖(α₀ + t - α₀) • olsFeat1 C hT (z i) + (β₀ - β₀) • olsFeat2 C hT (z i)‖ ^ 2 =
            t ^ 2 * Q₁ := by
          simp only [add_sub_cancel_left, sub_self, zero_smul, add_zero, norm_smul,
            Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum, Q₁]
        rw [hsum] at h
        simpa [g₁] using h
      have ht := hstep (-g₁ / (Q₁ + 1))
      have hden : 0 < Q₁ + 1 := by linarith
      have hid : 2 * (-g₁ / (Q₁ + 1)) * g₁ + (-g₁ / (Q₁ + 1)) ^ 2 * Q₁ =
          -(g₁ ^ 2 * (Q₁ + 2)) / (Q₁ + 1) ^ 2 := by
        field_simp
        ring
      rw [hid, div_nonneg_iff] at ht
      rcases ht with ⟨hnum, _⟩ | ⟨_, hden'⟩
      · have hpos : 0 < Q₁ + 2 := by linarith
        nlinarith [sq_nonneg g₁]
      · nlinarith [sq_nonneg (Q₁ + 1)]
    have hg2 : g₂ = 0 := by
      let Q₂ := ∑ i : Fin M, ‖olsFeat2 C hT (z i)‖ ^ 2
      have hQ2 : 0 ≤ Q₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hstep : ∀ t : ℝ, 0 ≤ 2 * t * g₂ + t ^ 2 * Q₂ := by
        intro t
        have h := sub_nonneg.mpr (hmin α₀ (β₀ + t))
        rw [oneStepMSE_expand] at h
        have hsum : ∑ i : Fin M,
            ‖(α₀ - α₀) • olsFeat1 C hT (z i) + (β₀ + t - β₀) • olsFeat2 C hT (z i)‖ ^ 2 =
            t ^ 2 * Q₂ := by
          simp only [sub_self, zero_smul, add_sub_cancel_left, zero_add, norm_smul,
            Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum, Q₂]
        rw [hsum] at h
        simpa [g₂] using h
      have ht := hstep (-g₂ / (Q₂ + 1))
      have hden : 0 < Q₂ + 1 := by linarith
      have hid : 2 * (-g₂ / (Q₂ + 1)) * g₂ + (-g₂ / (Q₂ + 1)) ^ 2 * Q₂ =
          -(g₂ ^ 2 * (Q₂ + 2)) / (Q₂ + 1) ^ 2 := by
        field_simp
        ring
      rw [hid, div_nonneg_iff] at ht
      rcases ht with ⟨hnum, _⟩ | ⟨_, hden'⟩
      · have hpos : 0 < Q₂ + 2 := by linarith
        nlinarith [sq_nonneg g₂]
      · nlinarith [sq_nonneg (Q₂ + 1)]
    exact ⟨sub_eq_zero.mp hg1, sub_eq_zero.mp hg2⟩
  · rintro ⟨h1, h2⟩ α β
    rw [← sub_nonneg, oneStepMSE_expand, h1, h2]
    simp only [sub_self, mul_zero, zero_add]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Closed-form one-step least-squares estimator** (`eq:linear-regression`, Section A.1):
When $\det(\bm{A}^\top \bm{A}) = G_{11}G_{22} - G_{12}^2 \ne 0$, the closed-form solution
$[\hat\alpha, \hat\beta]^\top = (\bm{A}^\top \bm{A})^{-1} \bm{A}^\top \bm{b}$ uniquely minimizes
`oneStepMSE`. -/
theorem thm_ols_closed_form {N T_C M : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (z z' : Fin M → EuclideanSpace ℝ (Fin N))
    (hdet : olsGram11 C hT z * olsGram22 C hT z - olsGram12 C hT z ^ 2 ≠ 0) :
    let det := olsGram11 C hT z * olsGram22 C hT z - olsGram12 C hT z ^ 2
    let αHat := (olsGram22 C hT z * olsRhs1 C hT z z' - olsGram12 C hT z * olsRhs2 C hT z z') / det
    let βHat := (-olsGram12 C hT z * olsRhs1 C hT z z' + olsGram11 C hT z * olsRhs2 C hT z z') / det
    (∀ α β : ℝ, oneStepMSE C hT z z' αHat βHat ≤ oneStepMSE C hT z z' α β) ∧
      ∀ α β : ℝ,
        (∀ α' β' : ℝ, oneStepMSE C hT z z' α β ≤ oneStepMSE C hT z z' α' β') →
          α = αHat ∧ β = βHat := by
  intro det αHat βHat
  have hnormHat :
      olsGram11 C hT z * αHat + olsGram12 C hT z * βHat = olsRhs1 C hT z z' ∧
      olsGram12 C hT z * αHat + olsGram22 C hT z * βHat = olsRhs2 C hT z z' := by
    dsimp [αHat, βHat, det]
    constructor
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring
  refine ⟨(thm_ols_normal_equations_iff C hT z z' αHat βHat).mpr hnormHat, ?_⟩
  intro α β hmin
  obtain ⟨h1, h2⟩ := (thm_ols_normal_equations_iff C hT z z' α β).mp hmin
  dsimp [αHat, βHat, det]
  constructor
  · rw [eq_div_iff hdet]
    linear_combination olsGram22 C hT z * h1 - olsGram12 C hT z * h2
  · rw [eq_div_iff hdet]
    linear_combination -olsGram12 C hT z * h1 + olsGram11 C hT z * h2

/-- **Closed-form one-parameter self-consistent estimator** (`eq:self-consistent-one-param`,
Section A.1): Along the self-consistency subspace $\beta = -\alpha$, when
$\sum_i \|\bm{z}_i - \bm{c}_{\tau(\bm{z}_i)}\|_2^2 \ne 0$, the scalar estimator
$\hat\alpha = \bigl(\sum_i \langle \bm{z}_i - \bm{c}_{\tau(\bm{z}_i)},\,
\bm{z}'_i - \bm{c}_{\tau(\bm{z}_i)+1}\rangle\bigr) /
\sum_i \|\bm{z}_i - \bm{c}_{\tau(\bm{z}_i)}\|_2^2$ uniquely minimizes the one-step squared
prediction error of $f_\alpha$. -/
theorem thm_selfConsistent_ols_closed_form {N T_C M : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (z z' : Fin M → EuclideanSpace ℝ (Fin N))
    (hgram : (∑ i : Fin M, ‖z i - C (ctxIdx0 hT (nnIndex C hT (z i)))‖ ^ 2) ≠ 0) :
    let gram := ∑ i : Fin M, ‖z i - C (ctxIdx0 hT (nnIndex C hT (z i)))‖ ^ 2
    let cross := ∑ i : Fin M,
      @inner ℝ _ _ (z i - C (ctxIdx0 hT (nnIndex C hT (z i))))
        (z' i - C (ctxIdx1 hT (nnIndex C hT (z i))))
    let αHat := cross / gram
    (∀ α : ℝ,
      (∑ i : Fin M, ‖selfConsistentDynaBase C hT αHat (z i) - z' i‖ ^ 2) ≤
        (∑ i : Fin M, ‖selfConsistentDynaBase C hT α (z i) - z' i‖ ^ 2)) ∧
      ∀ α : ℝ,
        (∀ α' : ℝ,
          (∑ i : Fin M, ‖selfConsistentDynaBase C hT α (z i) - z' i‖ ^ 2) ≤
            (∑ i : Fin M, ‖selfConsistentDynaBase C hT α' (z i) - z' i‖ ^ 2)) →
          α = αHat := by
  intro gram cross αHat
  have hquad : ∀ α₀ α : ℝ,
      (∑ i : Fin M, ‖selfConsistentDynaBase C hT α (z i) - z' i‖ ^ 2) -
        (∑ i : Fin M, ‖selfConsistentDynaBase C hT α₀ (z i) - z' i‖ ^ 2) =
        2 * (α - α₀) * (gram * α₀ - cross) + (α - α₀) ^ 2 * gram := by
    intro α₀ α
    have hpt : ∀ i : Fin M,
        ‖selfConsistentDynaBase C hT α (z i) - z' i‖ ^ 2 -
          ‖selfConsistentDynaBase C hT α₀ (z i) - z' i‖ ^ 2 =
          2 * (α - α₀) * @inner ℝ _ _ (z i - C (ctxIdx0 hT (nnIndex C hT (z i))))
            (α₀ • (z i - C (ctxIdx0 hT (nnIndex C hT (z i)))) -
              (z' i - C (ctxIdx1 hT (nnIndex C hT (z i))))) +
          (α - α₀) ^ 2 * ‖z i - C (ctxIdx0 hT (nnIndex C hT (z i)))‖ ^ 2 := by
      intro i
      have hsc : ∀ a : ℝ,
          selfConsistentDynaBase C hT a (z i) - z' i =
            a • (z i - C (ctxIdx0 hT (nnIndex C hT (z i)))) -
              (z' i - C (ctxIdx1 hT (nnIndex C hT (z i)))) := by
        intro a
        have h1 : selfConsistentDynaBase C hT a (z i) - z' i =
            (dynaBase C hT a (-a) (z i) - C (ctxIdx1 hT (nnIndex C hT (z i)))) -
              (z' i - C (ctxIdx1 hT (nnIndex C hT (z i)))) := by
          rw [selfConsistentDynaBase_eq_dynaBase]
          abel
        rw [h1, dynaBase_reparam]
        module
      rw [hsc α₀, hsc α]
      set d := z i - C (ctxIdx0 hT (nnIndex C hT (z i)))
      set b := z' i - C (ctxIdx1 hT (nnIndex C hT (z i)))
      have he1 : α • d - b = (α₀ • d - b) + (α - α₀) • d := by module
      rw [he1, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      set e := α₀ • d - b
      simp only [inner_add_self_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    simp only [← Finset.sum_sub_distrib, hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlin : ∑ i : Fin M, @inner ℝ _ _ (z i - C (ctxIdx0 hT (nnIndex C hT (z i))))
        (α₀ • (z i - C (ctxIdx0 hT (nnIndex C hT (z i)))) -
          (z' i - C (ctxIdx1 hT (nnIndex C hT (z i))))) =
        gram * α₀ - cross := by
      have hterm : ∀ i : Fin M, @inner ℝ _ _ (z i - C (ctxIdx0 hT (nnIndex C hT (z i))))
          (α₀ • (z i - C (ctxIdx0 hT (nnIndex C hT (z i)))) -
            (z' i - C (ctxIdx1 hT (nnIndex C hT (z i))))) =
          α₀ * ‖z i - C (ctxIdx0 hT (nnIndex C hT (z i)))‖ ^ 2 -
            @inner ℝ _ _ (z i - C (ctxIdx0 hT (nnIndex C hT (z i))))
              (z' i - C (ctxIdx1 hT (nnIndex C hT (z i)))) := by
        intro i
        set d := z i - C (ctxIdx0 hT (nnIndex C hT (z i)))
        set b := z' i - C (ctxIdx1 hT (nnIndex C hT (z i)))
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      simp_rw [hterm]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, gram, cross]
      ring
    rw [hlin]
  have hiff : ∀ α₀ : ℝ,
      (∀ α : ℝ,
        (∑ i : Fin M, ‖selfConsistentDynaBase C hT α₀ (z i) - z' i‖ ^ 2) ≤
          (∑ i : Fin M, ‖selfConsistentDynaBase C hT α (z i) - z' i‖ ^ 2)) ↔
        gram * α₀ = cross := by
    intro α₀
    constructor
    · intro hmin
      have hgramPos : 0 < gram :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hgram)
      let g := gram * α₀ - cross
      have hstep : ∀ t : ℝ, 0 ≤ 2 * t * g + t ^ 2 * gram := by
        intro t
        have h := sub_nonneg.mpr (hmin (α₀ + t))
        rw [hquad] at h
        simpa [g] using h
      have ht := hstep (-g / gram)
      have hid : 2 * (-g / gram) * g + (-g / gram) ^ 2 * gram = -(g ^ 2) / gram := by
        field_simp
        ring
      rw [hid, div_nonneg_iff] at ht
      rcases ht with ⟨hnum, _⟩ | ⟨_, hden⟩
      · have hg0 : g = 0 := by nlinarith [sq_nonneg g]
        exact sub_eq_zero.mp hg0
      · linarith
    · intro heq α
      rw [← sub_nonneg, hquad, heq, sub_self, mul_zero, zero_add]
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hhat : gram * αHat = cross := by
    dsimp [αHat]
    exact mul_div_cancel₀ _ hgram
  refine ⟨(hiff αHat).mpr hhat, fun α hmin ↦ ?_⟩
  have hα := (hiff α).mp hmin
  dsimp [αHat]
  rw [eq_div_iff hgram]
  linarith

/-! ### Section 4: Concrete Intended-Domain Instantiation Checks -/

/-- Joint intended-domain inhabitation witness:
1. On the 5-step scalar series $\bm{c} = (3, 0, 1, 3, 1)$ with delay dimension $D = 2$, the
   delay embedding is injective, $\tau(\bm{z}_0) = 0 \le T_C - 2D - 1$, and
   `thm_parroting_wraparound` holds with wrap-around period $3$.
2. On a non-degenerate 2-sample 1D training set, the $2 \times 2$ normal-equation determinant
   $G_{11}G_{22} - G_{12}^2 \ne 0$ holds and `thm_ols_closed_form` applies. -/
theorem parroting_and_ols_inhabitation_witness :
    (∃ (c : Fin 5 → ℝ),
      Function.Injective (delayEmbed c 2 (by decide)) ∧
      (nnIndex (delayEmbed c 2 (by decide)) (by decide)
        (delayEmbed c 2 (by decide) ⟨3, by decide⟩)).1 ≤ 0) ∧
    (∃ (C : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (z z' : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      olsGram11 C (by decide) z * olsGram22 C (by decide) z -
        olsGram12 C (by decide) z ^ 2 ≠ 0) := by
  refine ⟨⟨![3, 0, 1, 3, 1], ?_, ?_⟩, ?_⟩
  · intro a b hab
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hab
    simp only [delayEmbed_apply] at h0 h1
    fin_cases a <;> fin_cases b <;> simp at h0 h1 ⊢
  · set c : Fin 5 → ℝ := ![3, 0, 1, 3, 1]
    set Cbar := delayEmbed c 2 (by decide)
    set z₀ := Cbar ⟨3, by decide⟩
    have hnn : nnIndex Cbar (by decide) z₀ = ⟨0, by decide⟩ := by
      rw [nnIndex_eq_iff]
      refine ⟨fun s ↦ ?_, fun s _ ↦ Fin.zero_le s⟩
      have hsq : ∀ r : Fin 3,
          ‖Cbar (ctxIdx0 (by decide) ⟨0, by decide⟩) - z₀‖ ^ 2 ≤
            ‖Cbar (ctxIdx0 (by decide) r) - z₀‖ ^ 2 := by
        intro r
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        fin_cases r <;>
          simp [Cbar, z₀, c, Fin.sum_univ_two, sq] <;>
          norm_num
      have h0 := hsq s
      nlinarith [norm_nonneg (Cbar (ctxIdx0 (by decide) ⟨0, by decide⟩) - z₀),
        norm_nonneg (Cbar (ctxIdx0 (by decide) s) - z₀)]
    rw [hnn]
  · refine ⟨![WithLp.toLp 2 (fun _ ↦ (0 : ℝ)), WithLp.toLp 2 (fun _ ↦ (1 : ℝ))],
      ![WithLp.toLp 2 (fun _ ↦ (2 : ℝ)), WithLp.toLp 2 (fun _ ↦ (3 : ℝ))],
      ![WithLp.toLp 2 (fun _ ↦ (2 : ℝ)), WithLp.toLp 2 (fun _ ↦ (3 : ℝ))], ?_⟩
    set C₂ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 (fun _ ↦ (0 : ℝ)), WithLp.toLp 2 (fun _ ↦ (1 : ℝ))]
    set z : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 (fun _ ↦ (2 : ℝ)), WithLp.toLp 2 (fun _ ↦ (3 : ℝ))]
    have hnn0 : nnIndex C₂ (by decide) (z 0) = ⟨0, by decide⟩ :=
      Fin.ext (by have := (nnIndex C₂ (by decide) (z 0)).2; omega)
    have hnn1 : nnIndex C₂ (by decide) (z 1) = ⟨0, by decide⟩ :=
      Fin.ext (by have := (nnIndex C₂ (by decide) (z 1)).2; omega)
    have hc0 : C₂ (ctxIdx0 (by decide) ⟨0, by decide⟩) = WithLp.toLp 2 (fun _ ↦ (0 : ℝ)) := rfl
    have hc1 : C₂ (ctxIdx1 (by decide) ⟨0, by decide⟩) = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := rfl
    simp only [olsGram11, olsGram12, olsGram22, olsFeat1, olsFeat2, Fin.sum_univ_two,
      hnn0, hnn1, hc0, hc1]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one,
      PiLp.sub_apply]
    norm_num

end Papers.arxiv_2607_14937
