module

/- Source paper attribution (adapted work):
   Adapted from: Lili Wang, Jiewei Zhang, Aifa Wang,
   "A separating identity for matrix semirings over S_7", arXiv:2610.13981 (v1),
   https://arxiv.org/abs/2610.13981. Copyright (c) 2026 Lili Wang, Jiewei Zhang, Aifa Wang;
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 disclaimer of warranties). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2610_13981.Elementary

/-!
# Separating Identity and Strict Variety Inclusion for Matrix Semirings Over `S₇`

This module proves that the five-variable identity `p ≈ p + b x e`, where
`p = e³ b e³ + e x y e + b x + y e + z²`, separates the `2 × 2` matrix semiring
`MatrixSemiring (Fin 2) S7` (`M₂(S₇)`) from `MatrixSemiring (Fin n) S7` (`M_n(S₇)`) for every
`n ≥ 3`:

- **Positive direction in dimension two**: `M₂(S₇)` satisfies `p ≈ p + b x e` (as does `M₁(S₇)`
  via isomorphism with `S₇`). At any entry `(i, j)` where `p(E, B, X, Y, Z)` takes a value
  `c ∈ {1, a}`, the cubic-power dichotomy forces `E = J₂`, the sandwich identity forces
  `B = X Y = [c]₂`, and for `c = a` the profile factorization of `K₂` together with `(Z²)ᵢⱼ = a`
  forces `i ≠ j` and `uᵢ = uⱼ = 1`, exhausting `Fin 2`.
- **Explicit counterexample in dimensions `n ≥ 3`**: choosing `E = J_n`, `B = K_n`, the profile
  `u` with `u_k = a` at the third index `⟨2, _⟩` and `1` elsewhere, and `Z` with `a` off the
  diagonal in the second column `⟨1, _⟩` yields `(p(E, B, X, Y, Z))_{0,1} = a` while
  `B X E = Ω_n`, refuting `p ≈ p + b x e` in `M_n(S₇)`.
- **Strict variety separation and ascending chain**: for `n ≥ 2`, `M_n(S₇)` satisfies
  `p ≈ p + b x e` if and only if `n = 2`; consequently `variety (M₂(S₇)) < variety (M_n(S₇))` for
  every `n ≥ 3`, answering Jiao and Ren's question in the negative and strengthening the variety
  chain to `V(S₇) = V(M₁(S₇)) < V(M₂(S₇)) < V(M₃(S₇)) ≤ V(M₄(S₇)) ≤ ⋯`.

## Main declarations

- `AddIdempSemiring.S7.evalP_eq_add_bxe_dim_two`,
  `AddIdempSemiring.S7.satisfies_s7Sep_dim_two`,
  `AddIdempSemiring.S7.satisfies_s7Sep_dim_one`,
  `AddIdempSemiring.S7.variety_eq_variety_matrixSemiring_one`: satisfaction of `p ≈ p + b x e` in
  dimensions `2` and `1`.
- `AddIdempSemiring.S7.witnessU`, `AddIdempSemiring.S7.witnessX`,
  `AddIdempSemiring.S7.witnessY`, `AddIdempSemiring.S7.witnessZ`,
  `AddIdempSemiring.S7.witnessX_mul_witnessY`, `AddIdempSemiring.S7.witnessZ_sq_zero_one`,
  `AddIdempSemiring.S7.evalP_witness_zero_one`, `AddIdempSemiring.S7.matK_mul_witnessX_mul_matJ`,
  `AddIdempSemiring.S7.not_satisfies_s7Sep_of_three_le`: explicit five-matrix counterexample
  refuting `p ≈ p + b x e` in `M_n(S₇)` for all `3 ≤ n`.
- `AddIdempSemiring.S7.satisfies_s7Sep_iff_eq_two`,
  `AddIdempSemiring.S7.variety_matrixSemiring_two_lt`,
  `AddIdempSemiring.S7.main_separating_identity`,
  `AddIdempSemiring.S7.variety_matrixSemiring_two_lt_three`,
  `AddIdempSemiring.S7.not_forall_variety_matrixSemiring_eq_succ`: exact dimension-two
  characterization, strict subvariety inclusion `V(M₂(S₇)) < V(M_n(S₇))` (`3 ≤ n`), and negative
  resolution of Jiao and Ren's consecutive-equality question.
- `AddIdempSemiring.S7.not_satisfies_mul_comm_dim_two`,
  `AddIdempSemiring.S7.variety_lt_variety_matrixSemiring_two`,
  `AddIdempSemiring.S7.variety_ascending_chain`: failure of commutativity in `M₂(S₇)` and the
  strengthened ascending chain `V(S₇) < V(M₂(S₇)) < V(M₃(S₇)) ≤ ⋯`.

## Source correspondence

- Source file: `s7-matrix-varieties.tex` (`arXiv:2610.13981v1`).
- , , and :
  `AddIdempSemiring.S7.evalP_eq_add_bxe_dim_two`,
  `AddIdempSemiring.S7.satisfies_s7Sep_dim_two`,
  `AddIdempSemiring.S7.satisfies_s7Sep_dim_one`.
-  and :
  `AddIdempSemiring.S7.witnessU`, `AddIdempSemiring.S7.witnessX`,
  `AddIdempSemiring.S7.witnessY`, `AddIdempSemiring.S7.witnessZ`,
  `AddIdempSemiring.S7.witnessX_mul_witnessY`, `AddIdempSemiring.S7.witnessZ_sq_zero_one`,
  `AddIdempSemiring.S7.evalP_witness_zero_one`, `AddIdempSemiring.S7.matK_mul_witnessX_mul_matJ`,
  `AddIdempSemiring.S7.not_satisfies_s7Sep_of_three_le`.
-  and :
  `AddIdempSemiring.S7.satisfies_s7Sep_iff_eq_two`,
  `AddIdempSemiring.S7.variety_matrixSemiring_two_lt`,
  `AddIdempSemiring.S7.main_separating_identity`,
  `AddIdempSemiring.S7.variety_matrixSemiring_two_lt_three`,
  `AddIdempSemiring.S7.not_forall_variety_matrixSemiring_eq_succ`.
-  and Section 4 strengthened variety chain:
  `AddIdempSemiring.S7.variety_eq_variety_matrixSemiring_one`,
  `AddIdempSemiring.S7.not_satisfies_mul_comm_dim_two`,
  `AddIdempSemiring.S7.variety_lt_variety_matrixSemiring_two`,
  `AddIdempSemiring.S7.variety_ascending_chain`.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace AddIdempSemiring

/-! ### Positive Direction in Dimensions Two and One -/

private lemma add5_eq_of_ne_infty {s₁ s₂ s₃ s₄ s₅ c : S7} (hc : c ≠ .infty)
    (h : s₁ + s₂ + s₃ + s₄ + s₅ = c) :
    s₁ = c ∧ s₂ = c ∧ s₃ = c ∧ s₄ = c ∧ s₅ = c := by
  have h₄ := (S7.add_eq_iff_of_ne_infty hc).mp h
  have h₃ := (S7.add_eq_iff_of_ne_infty hc).mp h₄.1
  have h₂ := (S7.add_eq_iff_of_ne_infty hc).mp h₃.1
  have h₁ := (S7.add_eq_iff_of_ne_infty hc).mp h₂.1
  exact ⟨h₁.1, h₁.2, h₂.2, h₃.2, h₄.2⟩

private lemma fin_two_eq_or_eq_of_ne {i j : Fin 2} (hij : i ≠ j) (k : Fin 2) :
    k = i ∨ k = j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- For all `2 × 2` matrices `E, B, X, Y, Z` over `S7`, the polynomial `s7EvalP E B X Y Z`
absorbs the monomial `B * X * E` under addition (`p = p + B * X * E`). -/
theorem S7.evalP_eq_add_bxe_dim_two (E B X Y Z : MatrixSemiring (Fin 2) S7) :
    s7EvalP E B X Y Z = s7EvalP E B X Y Z + B * X * E := by
  ext i j
  rw [MatrixSemiring.add_apply]
  generalize hc_def : s7EvalP E B X Y Z i j = c
  rcases eq_or_ne c .infty with rfl | hc_ne
  · rw [S7.infty_add]
  · have hc_or : c = .one ∨ c = .a := S7.eq_one_or_eq_a_iff_ne_infty.mpr hc_ne
    have hsum :
        ((E * E * E) * B * (E * E * E)) i j + (E * X * Y * E) i j +
          (B * X) i j + (Y * E) i j + (Z * Z) i j = c := by
      have hp := hc_def
      rw [s7EvalP_def] at hp
      simpa only [MatrixSemiring.add_apply] using hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := add5_eq_of_ne_infty hc_ne hsum
    have hE : E = S7.matJ 2 := by
      by_contra hE_ne
      have hcube : E * E * E = S7.matOmega 2 := by
        simpa [hE_ne] using S7.mat_cube_eq (by decide : 2 ≤ 2) E
      rw [hcube, S7.matOmega_mul, S7.matOmega_mul, S7.matOmega_apply] at h1
      exact hc_ne h1.symm
    have hB : B = S7.constMat 2 c := by
      have h1' : (S7.matJ 2 * B * S7.matJ 2) i j = c := by
        rwa [hE, S7.matJ_mul_matJ, S7.matJ_mul_matJ] at h1
      exact S7.eq_constMat_of_matJ_mul_mul_matJ_apply hc_or h1'
    have hXY : X * Y = S7.constMat 2 c := by
      have h2' : (S7.matJ 2 * (X * Y) * S7.matJ 2) i j = c := by
        have hassoc : E * X * Y * E = E * (X * Y) * E := by simp only [mul_assoc]
        rwa [hassoc, hE] at h2
      exact S7.eq_constMat_of_matJ_mul_mul_matJ_apply hc_or h2'
    suffices hbxe : (B * X * E) i j = c by
      rw [hbxe, add_self]
    rcases hc_or with rfl | rfl
    · rw [← S7.matJ_def] at hB hXY
      obtain ⟨hX, _⟩ := S7.eq_matJ_of_mul_eq_matJ (by decide : 2 ≤ 2) hXY
      rw [hB, hX, hE, S7.matJ_mul_matJ, S7.matJ_mul_matJ, S7.matJ_apply]
    · rw [← S7.matK_def] at hB hXY
      obtain ⟨u, hu, hX_entry, hY_entry⟩ :=
        (S7.mul_eq_matK_iff (by decide : 2 ≤ 2)).mp hXY
      have hX_eq : X = S7.colProfile u := MatrixSemiring.ext hX_entry
      have hY_eq : Y = S7.rowCompProfile u := MatrixSemiring.ext hY_entry
      have huj : u j = .one := by
        rw [hB, hX_eq, S7.matK_mul_colProfile, S7.colProfile_apply] at h3
        rcases hu j with hj | hj
        · exact hj
        · rw [hj, S7.a_mul_a] at h3
          cases h3
      have hui : u i = .one := by
        rw [hY_eq, hE, S7.rowCompProfile_mul_matJ, S7.rowCompProfile_apply] at h4
        exact (S7.comp_eq_a_iff (S7.eq_one_or_eq_a_iff_ne_infty.mp (hu i))).mp h4
      have hij : i ≠ j := fun heq ↦ S7.mul_self_diag_ne_a Z i (heq ▸ h5)
      have hu_all : ∀ k : Fin 2, u k = .one := fun k ↦ by
        rcases fin_two_eq_or_eq_of_ne hij k with rfl | rfl
        · exact hui
        · exact huj
      have hX_matJ : X = S7.matJ 2 :=
        MatrixSemiring.ext fun r k ↦ by rw [hX_entry, hu_all k, S7.matJ_apply]
      rw [hB, hX_matJ, hE, S7.matK_mul_matJ, S7.matK_mul_matJ, S7.matK_apply]

/-- The `2 × 2` matrix ai-semiring `MatrixSemiring (Fin 2) S7` satisfies the five-variable
separating identity `p ≈ p + b x e`. -/
theorem S7.satisfies_s7Sep_dim_two :
    FirstOrder.Language.SatisfiesEquation (MatrixSemiring (Fin 2) S7) s7PTerm s7SepRHS :=
  (satisfiesEquation_s7Sep_iff (MatrixSemiring (Fin 2) S7)).mpr S7.evalP_eq_add_bxe_dim_two

/-- The `1 × 1` matrix ai-semiring `MatrixSemiring (Fin 1) S7` satisfies the five-variable
separating identity `p ≈ p + b x e`. -/
theorem S7.satisfies_s7Sep_dim_one :
    FirstOrder.Language.SatisfiesEquation (MatrixSemiring (Fin 1) S7) s7PTerm s7SepRHS :=
  (MatrixSemiring.constEquiv (Fin 1) S7).satisfiesEquation_iff.mp S7.satisfies_s7Sep

/-- The `1 × 1` matrix ai-semiring `MatrixSemiring (Fin 1) S7` generates the same variety as
`S7`. -/
theorem S7.variety_eq_variety_matrixSemiring_one :
    variety S7 = variety (MatrixSemiring (Fin 1) S7) :=
  variety_eq_of_equiv (MatrixSemiring.constEquiv (Fin 1) S7)

/-! ### Explicit Counterexample in Dimensions `3 ≤ n` -/

/-- Witness profile `u : Fin n → S7` (`3 ≤ n`) taking value `a` at the third coordinate `⟨2, _⟩`
and `1` at every other coordinate. -/
def S7.witnessU (n : ℕ) (hn : 3 ≤ n) : Fin n → S7 :=
  fun k ↦ if k = ⟨2, by omega⟩ then .a else .one

/-- Definitional unfolding of `S7.witnessU`. -/
theorem S7.witnessU_def (n : ℕ) (hn : 3 ≤ n) :
    S7.witnessU n hn = fun k ↦ if k = ⟨2, by omega⟩ then .a else .one := rfl

@[simp, grind =] theorem S7.witnessU_apply (n : ℕ) (hn : 3 ≤ n) (k : Fin n) :
    S7.witnessU n hn k = if k = ⟨2, by omega⟩ then .a else .one := rfl

/-- Witness column-profile matrix `X : MatrixSemiring (Fin n) S7` (`3 ≤ n`) with `(r, k)`-entry
`S7.witnessU n hn k`. -/
def S7.witnessX (n : ℕ) (hn : 3 ≤ n) : MatrixSemiring (Fin n) S7 :=
  S7.colProfile (S7.witnessU n hn)

/-- Definitional unfolding of `S7.witnessX`. -/
theorem S7.witnessX_def (n : ℕ) (hn : 3 ≤ n) :
    S7.witnessX n hn = S7.colProfile (S7.witnessU n hn) := rfl

@[simp, grind =] theorem S7.witnessX_apply (n : ℕ) (hn : 3 ≤ n) (r k : Fin n) :
    S7.witnessX n hn r k = S7.witnessU n hn k := rfl

/-- Witness complemented row-profile matrix `Y : MatrixSemiring (Fin n) S7` (`3 ≤ n`) with
`(k, s)`-entry `(S7.witnessU n hn k).comp`. -/
def S7.witnessY (n : ℕ) (hn : 3 ≤ n) : MatrixSemiring (Fin n) S7 :=
  S7.rowCompProfile (S7.witnessU n hn)

/-- Definitional unfolding of `S7.witnessY`. -/
theorem S7.witnessY_def (n : ℕ) (hn : 3 ≤ n) :
    S7.witnessY n hn = S7.rowCompProfile (S7.witnessU n hn) := rfl

@[simp, grind =] theorem S7.witnessY_apply (n : ℕ) (hn : 3 ≤ n) (k s : Fin n) :
    S7.witnessY n hn k s = (S7.witnessU n hn k).comp := rfl

/-- Witness matrix `Z : MatrixSemiring (Fin n) S7` (`3 ≤ n`) taking value `a` off the diagonal in
column `⟨1, _⟩` (`s = ⟨1, _⟩ ∧ r ≠ ⟨1, _⟩`) and `1` elsewhere. -/
def S7.witnessZ (n : ℕ) (hn : 3 ≤ n) : MatrixSemiring (Fin n) S7 :=
  MatrixSemiring.of fun r s ↦ if s = ⟨1, by omega⟩ ∧ r ≠ ⟨1, by omega⟩ then .a else .one

/-- Definitional unfolding of `S7.witnessZ`. -/
theorem S7.witnessZ_def (n : ℕ) (hn : 3 ≤ n) :
    S7.witnessZ n hn =
      MatrixSemiring.of fun r s ↦
        if s = ⟨1, by omega⟩ ∧ r ≠ ⟨1, by omega⟩ then .a else .one := rfl

@[simp, grind =] theorem S7.witnessZ_apply (n : ℕ) (hn : 3 ≤ n) (r s : Fin n) :
    S7.witnessZ n hn r s =
      if s = ⟨1, by omega⟩ ∧ r ≠ ⟨1, by omega⟩ then .a else .one := rfl

/-- For `3 ≤ n`, the product `S7.witnessX n hn * S7.witnessY n hn` equals `K_n`. -/
theorem S7.witnessX_mul_witnessY (n : ℕ) (hn : 3 ≤ n) :
    S7.witnessX n hn * S7.witnessY n hn = S7.matK n := by
  rw [S7.witnessX_def, S7.witnessY_def]
  apply S7.colProfile_mul_rowCompProfile
  intro k
  by_cases hk : k = ⟨2, by omega⟩ <;> simp [hk]

/-- For `3 ≤ n`, the `(0, 1)`-entry of `S7.witnessZ n hn * S7.witnessZ n hn` equals `a`. -/
theorem S7.witnessZ_sq_zero_one (n : ℕ) (hn : 3 ≤ n) :
    (S7.witnessZ n hn * S7.witnessZ n hn) ⟨0, by omega⟩ ⟨1, by omega⟩ = .a := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let hu : (Finset.univ : Finset (Fin n)).Nonempty := @Finset.univ_nonempty (Fin n) _ ⟨i₀⟩
  rw [MatrixSemiring.mul_apply_finsetSum hu]
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      S7.witnessZ n hn i₀ k * S7.witnessZ n hn k i₁ = .a := by
    intro k _
    by_cases hk : k = i₁
    · subst hk
      simp [i₀, i₁, h01]
    · simp [i₁, hk]
  rw [finsetSum_congr hu hu rfl hterm, finsetSum_const]

/-- For `3 ≤ n`, evaluating `s7EvalP` on `(J_n, K_n, witnessX, witnessY, witnessZ)` produces `a` at
coordinate `(0, 1)`. -/
theorem S7.evalP_witness_zero_one (n : ℕ) (hn : 3 ≤ n) :
    s7EvalP (S7.matJ n) (S7.matK n) (S7.witnessX n hn) (S7.witnessY n hn) (S7.witnessZ n hn)
      ⟨0, by omega⟩ ⟨1, by omega⟩ = .a := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hterm1 :
      ((S7.matJ n * S7.matJ n * S7.matJ n) * S7.matK n *
        (S7.matJ n * S7.matJ n * S7.matJ n)) i₀ i₁ = .a := by
    simp
  have hterm2 :
      (S7.matJ n * S7.witnessX n hn * S7.witnessY n hn * S7.matJ n) i₀ i₁ = .a := by
    have hassoc :
        S7.matJ n * S7.witnessX n hn * S7.witnessY n hn * S7.matJ n =
          S7.matJ n * (S7.witnessX n hn * S7.witnessY n hn) * S7.matJ n := by
      simp only [mul_assoc]
    rw [hassoc, S7.witnessX_mul_witnessY, S7.matJ_mul_matK, S7.matK_mul_matJ, S7.matK_apply]
  have hterm3 : (S7.matK n * S7.witnessX n hn) i₀ i₁ = .a := by
    simp [S7.witnessX_def, i₁]
  have hterm4 : (S7.witnessY n hn * S7.matJ n) i₀ i₁ = .a := by
    simp [S7.witnessY_def, i₀]
  have hterm5 : (S7.witnessZ n hn * S7.witnessZ n hn) i₀ i₁ = .a :=
    S7.witnessZ_sq_zero_one n hn
  rw [s7EvalP_def]
  simp only [MatrixSemiring.add_apply]
  change ((S7.matJ n * S7.matJ n * S7.matJ n) * S7.matK n *
        (S7.matJ n * S7.matJ n * S7.matJ n)) i₀ i₁ +
      (S7.matJ n * S7.witnessX n hn * S7.witnessY n hn * S7.matJ n) i₀ i₁ +
      (S7.matK n * S7.witnessX n hn) i₀ i₁ +
      (S7.witnessY n hn * S7.matJ n) i₀ i₁ +
      (S7.witnessZ n hn * S7.witnessZ n hn) i₀ i₁ = .a
  rw [hterm1, hterm2, hterm3, hterm4, hterm5]
  simp

/-- For `3 ≤ n`, the monomial product `K_n * S7.witnessX n hn * J_n` equals `Ω_n`. -/
theorem S7.matK_mul_witnessX_mul_matJ (n : ℕ) (hn : 3 ≤ n) :
    S7.matK n * S7.witnessX n hn * S7.matJ n = S7.matOmega n := by
  let i₂ : Fin n := ⟨2, by omega⟩
  ext i j
  rw [S7.witnessX_def, S7.matK_mul_colProfile, MatrixSemiring.mul_apply, S7.matOmega_apply]
  exact S7.finsetSum_eq_infty_of_mem _ (Finset.mem_univ i₂) (by simp [i₂])

/-- For every `3 ≤ n`, the `n × n` matrix ai-semiring `MatrixSemiring (Fin n) S7` fails to satisfy
the five-variable separating identity `p ≈ p + b x e`. -/
theorem S7.not_satisfies_s7Sep_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ FirstOrder.Language.SatisfiesEquation (MatrixSemiring (Fin n) S7) s7PTerm s7SepRHS := by
  intro h
  have heq := (satisfiesEquation_s7Sep_iff (MatrixSemiring (Fin n) S7)).mp h
    (S7.matJ n) (S7.matK n) (S7.witnessX n hn) (S7.witnessY n hn) (S7.witnessZ n hn)
  have hentry := congrArg (fun M : MatrixSemiring (Fin n) S7 ↦ M ⟨0, by omega⟩ ⟨1, by omega⟩) heq
  rw [MatrixSemiring.add_apply, S7.evalP_witness_zero_one n hn,
    S7.matK_mul_witnessX_mul_matJ n hn, S7.matOmega_apply, S7.add_infty] at hentry
  cases hentry

/-! ### Main Separation Theorem and Resolution of Jiao–Ren's Question -/

/-- For `2 ≤ n`, the matrix ai-semiring `MatrixSemiring (Fin n) S7` satisfies `p ≈ p + b x e` if
and only if `n = 2`. -/
theorem S7.satisfies_s7Sep_iff_eq_two {n : ℕ} (hn : 2 ≤ n) :
    FirstOrder.Language.SatisfiesEquation (MatrixSemiring (Fin n) S7) s7PTerm s7SepRHS ↔
      n = 2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hne
    exact S7.not_satisfies_s7Sep_of_three_le (by omega) h
  · rintro rfl
    exact S7.satisfies_s7Sep_dim_two

/-- For every `3 ≤ n`, the variety generated by `MatrixSemiring (Fin 2) S7` is strictly contained
in the variety generated by `MatrixSemiring (Fin n) S7`. -/
theorem S7.variety_matrixSemiring_two_lt {n : ℕ} (hn : 3 ≤ n) :
    variety (MatrixSemiring (Fin 2) S7) < variety (MatrixSemiring (Fin n) S7) := by
  refine lt_of_le_not_ge (variety_matrixSemiring_fin_mono S7 (by omega) (by omega)) fun hle ↦ ?_
  have hmem : bundled (MatrixSemiring (Fin n) S7) ∈ variety (MatrixSemiring (Fin 2) S7) :=
    hle (mem_variety_iff.mpr fun _ h ↦ h)
  exact S7.not_satisfies_s7Sep_of_three_le hn
    (mem_variety_iff.mp hmem s7SepFinEq S7.satisfies_s7Sep_dim_two)

/-- **Separating identity and strict variety inclusion over `S7`**: among all dimensions `2 ≤ n`,
the five-variable identity `p ≈ p + b x e` holds in `MatrixSemiring (Fin n) S7` if and only if
`n = 2`, and `variety (MatrixSemiring (Fin 2) S7) < variety (MatrixSemiring (Fin n) S7)` for every
`3 ≤ n`. -/
theorem S7.main_separating_identity :
    (∀ n : ℕ, 2 ≤ n →
      (FirstOrder.Language.SatisfiesEquation (MatrixSemiring (Fin n) S7) s7PTerm s7SepRHS ↔
        n = 2)) ∧
    (∀ n : ℕ, 3 ≤ n →
      variety (MatrixSemiring (Fin 2) S7) < variety (MatrixSemiring (Fin n) S7)) :=
  ⟨fun _ hn ↦ S7.satisfies_s7Sep_iff_eq_two hn, fun _ hn ↦ S7.variety_matrixSemiring_two_lt hn⟩

/-- The variety generated by `MatrixSemiring (Fin 2) S7` is a proper subvariety of the variety
generated by `MatrixSemiring (Fin 3) S7`. -/
theorem S7.variety_matrixSemiring_two_lt_three :
    variety (MatrixSemiring (Fin 2) S7) < variety (MatrixSemiring (Fin 3) S7) :=
  S7.variety_matrixSemiring_two_lt (by omega)

/-- Consecutive matrix semiring varieties over `S7` are not all equal for `2 ≤ n`: equality fails
at `n = 2`. -/
theorem S7.not_forall_variety_matrixSemiring_eq_succ :
    ¬ ∀ n : ℕ, 2 ≤ n →
      variety (MatrixSemiring (Fin n) S7) = variety (MatrixSemiring (Fin (n + 1)) S7) :=
  fun h ↦ S7.variety_matrixSemiring_two_lt_three.ne (h 2 (le_refl 2))

/-! ### Strengthened Ascending Chain of Matrix Varieties Over `S₇` -/

/-- The `2 × 2` matrix ai-semiring `MatrixSemiring (Fin 2) S7` is non-commutative: it fails the
multiplicative commutativity identity `x₀ x₁ ≈ x₁ x₀`. -/
theorem S7.not_satisfies_mul_comm_dim_two :
    ¬ FirstOrder.Language.SatisfiesEquation (MatrixSemiring (Fin 2) S7)
        (mulTerm (.var (0 : Fin 2)) (.var 1)) (mulTerm (.var 1) (.var 0)) := by
  intro hcomm
  let M₀ : MatrixSemiring (Fin 2) S7 :=
    MatrixSemiring.of fun i _ ↦ if i = 0 then .one else .infty
  let M₁ : MatrixSemiring (Fin 2) S7 :=
    MatrixSemiring.of fun _ j ↦ if j = 0 then .one else .infty
  let hu : (Finset.univ : Finset (Fin 2)).Nonempty := @Finset.univ_nonempty (Fin 2) _ ⟨0⟩
  have h01 : (M₀ * M₁) 0 0 = .one := by
    rw [MatrixSemiring.mul_apply_finsetSum hu]
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin 2)), M₀ 0 k * M₁ k 0 = .one := by
      intro k _
      simp [M₀, M₁]
    rw [finsetSum_congr hu hu rfl hterm, finsetSum_const]
  have h10 : (M₁ * M₀) 0 0 = .infty := by
    rw [MatrixSemiring.mul_apply]
    exact S7.finsetSum_eq_infty_of_mem _ (Finset.mem_univ (1 : Fin 2)) (by simp [M₀, M₁])
  have heq := congrArg (fun A : MatrixSemiring (Fin 2) S7 ↦ A 0 0) (hcomm ![M₀, M₁])
  simp only [realize_mulTerm, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at heq
  rw [h01, h10] at heq
  cases heq

/-- The variety generated by `S7` is strictly contained in the variety generated by
`MatrixSemiring (Fin 2) S7`. -/
theorem S7.variety_lt_variety_matrixSemiring_two :
    variety S7 < variety (MatrixSemiring (Fin 2) S7) := by
  refine lt_of_le_not_ge (variety_subset_variety_matrixSemiring_fin S7 (by omega)) fun hle ↦ ?_
  have hmem : bundled (MatrixSemiring (Fin 2) S7) ∈ variety S7 :=
    hle (mem_variety_iff.mpr fun _ h ↦ h)
  exact S7.not_satisfies_mul_comm_dim_two
    (mem_variety_iff.mp hmem ⟨2, mulTerm (.var (0 : Fin 2)) (.var 1), mulTerm (.var 1) (.var 0)⟩
      S7.satisfies_mul_comm)

/-- **Strengthened ascending chain of matrix varieties over `S7`**:
`variety S7 < variety (MatrixSemiring (Fin 2) S7) < variety (MatrixSemiring (Fin 3) S7)` and
`variety (MatrixSemiring (Fin m) S7) ≤ variety (MatrixSemiring (Fin n) S7)` for all `1 ≤ m ≤ n`. -/
theorem S7.variety_ascending_chain :
    variety S7 < variety (MatrixSemiring (Fin 2) S7) ∧
      variety (MatrixSemiring (Fin 2) S7) < variety (MatrixSemiring (Fin 3) S7) ∧
      ∀ m n : ℕ, 1 ≤ m → m ≤ n →
        variety (MatrixSemiring (Fin m) S7) ≤ variety (MatrixSemiring (Fin n) S7) :=
  ⟨S7.variety_lt_variety_matrixSemiring_two, S7.variety_matrixSemiring_two_lt_three,
    fun _ _ hm hmn ↦ variety_matrixSemiring_fin_mono S7 hm hmn⟩

end AddIdempSemiring
