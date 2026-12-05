module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj,
   "Distributional Quantum Query Complexity", arXiv:2610.06835,
   https://arxiv.org/abs/2610.06835. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06835.WitnessSets

/-!
# Distributional State Conversion and Catalyst Reuse

This module formalizes Section 3.3 and Appendix B of arXiv:2610.06835:
- `catalyst_reuse_on` (`lem:catalyst-reuse`): geometric-weight clock construction turning a
  single-query rescaled catalyst unitary `U (|a_x⟩ ⊕ O^x |κ_x⟩) = |b_x⟩ ⊕ √r |κ_x⟩` into a
  `T`-query quantum algorithm mapping `|a_x⟩ ⊕ |κ_x⟩ / √s` to `|b_x⟩ ⊕ r^{T/2} |κ_x⟩ / √s`,
  where `s = ∑_{t=0}^{T-1} r^t`.
- `catalyst_state_conversion` (`thm:catalyst-state-conversion`): distributional state conversion
  with both fidelity bounds (against the target `Ψ` and against any PSD `W` with
  `Tr(W ⊙ |μ⟩⟨μ|) = 1`).
-/

public section

namespace Papers.arxiv_2610_06835

open Matrix ComplexOrder Cslib.Quantum
open scoped BigOperators InnerProductSpace MatrixOrder

/-! ### Helper vector/matrix embeddings for direct sums -/

section DirectSumHelpers

/-- Direct-sum vector `u ⊕ v` in `EuclideanSpace ℂ (α ⊕ β)`. -/
@[expose] noncomputable def directSumVec {α β : Type*}
    (u : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) : EuclideanSpace ℂ (α ⊕ β) :=
  (EuclideanSpace.equiv (α ⊕ β) ℂ).symm fun z =>
    match z with
    | Sum.inl a => (u : α → ℂ) a
    | Sum.inr b => (v : β → ℂ) b

lemma inner_directSumVec {α β : Type*} [Fintype α] [Fintype β]
    (u₁ u₂ : EuclideanSpace ℂ α) (v₁ v₂ : EuclideanSpace ℂ β) :
    inner ℂ (directSumVec u₁ v₁) (directSumVec u₂ v₂) =
      inner ℂ u₁ u₂ + inner ℂ v₁ v₂ := by
  rw [inner_eq_star_dotProduct_left, inner_eq_star_dotProduct_left, inner_eq_star_dotProduct_left]
  simp [dotProduct, Fintype.sum_sum_type, directSumVec]

lemma geom_sum_pos {r : ℝ} (hr : 0 < r) {T : ℕ} (hT : 1 ≤ T) :
    0 < ∑ j ∈ Finset.range T, r ^ j := by
  have h0mem : 0 ∈ Finset.range T := Finset.mem_range.mpr hT
  have hle : r ^ 0 ≤ ∑ j ∈ Finset.range T, r ^ j :=
    Finset.single_le_sum (f := fun j => r ^ j) (fun j _ => pow_nonneg (le_of_lt hr) j) h0mem
  simp only [pow_zero] at hle
  linarith

lemma geom_sum_identity (r : ℝ) (T : ℕ) :
    (r - 1) * (∑ j ∈ Finset.range T, r ^ j) = r ^ T - 1 := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Embed `(Fin T × V) ⊕ (Option ι × Z)` into `Option ι × Option ((Fin T × V) ⊕ Z)` so that
`Fin T × V` sits on the dummy query index `none` (where `O^x` acts as `+1`) and `Option ι × Z`
sits on the true query-index register `Option ι` (where `O^x` acts faithfully). -/
@[expose] noncomputable def catalystEmbed {ι V Z : Type*}
    {T : ℕ} (hT : 1 ≤ T)
    (v : EuclideanSpace ℂ V) (k : EuclideanSpace ℂ (Option ι × Z)) :
    EuclideanSpace ℂ (Option ι × Option ((Fin T × V) ⊕ Z)) :=
  (EuclideanSpace.equiv (Option ι × Option ((Fin T × V) ⊕ Z)) ℂ).symm fun p =>
    match p with
    | (none, some (Sum.inl (j, x))) => if j = ⟨0, hT⟩ then (v : V → ℂ) x else 0
    | (i, some (Sum.inr z)) => (k : Option ι × Z → ℂ) (i, z)
    | _ => 0

lemma inner_catalystEmbed {ι V Z : Type*} [Fintype ι] [Fintype V] [Fintype Z]
    {T : ℕ} (hT : 1 ≤ T)
    (v₁ v₂ : EuclideanSpace ℂ V) (k₁ k₂ : EuclideanSpace ℂ (Option ι × Z)) :
    inner ℂ (catalystEmbed (ι := ι) hT v₁ k₁) (catalystEmbed (ι := ι) hT v₂ k₂) =
      inner ℂ v₁ v₂ + inner ℂ k₁ k₂ := by
  rw [inner_eq_star_dotProduct_left, inner_eq_star_dotProduct_left, inner_eq_star_dotProduct_left]
  change ∑ p : Option ι × Option ((Fin T × V) ⊕ Z),
      star ((catalystEmbed (ι := ι) hT v₁ k₁).ofLp p) *
        (catalystEmbed (ι := ι) hT v₂ k₂).ofLp p = _
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (star (0 : ℂ) * 0 +
      ((∑ j : Fin T, ∑ x : V,
        star (if j = ⟨0, hT⟩ then (v₁ : V → ℂ) x else 0) *
          (if j = ⟨0, hT⟩ then (v₂ : V → ℂ) x else 0)) +
       ∑ z : Z, star ((k₁ : Option ι × Z → ℂ) (none, z)) *
          (k₂ : Option ι × Z → ℂ) (none, z))) +
    ∑ i : ι, (star (0 : ℂ) * 0 +
      ((∑ _ : Fin T, ∑ _ : V, star (0 : ℂ) * 0) +
       ∑ z : Z, star ((k₁ : Option ι × Z → ℂ) (some i, z)) *
          (k₂ : Option ι × Z → ℂ) (some i, z))) = _
  have hnone_v : (∑ j : Fin T, ∑ x : V,
      star (if j = ⟨0, hT⟩ then (v₁ : V → ℂ) x else 0) *
        (if j = ⟨0, hT⟩ then (v₂ : V → ℂ) x else 0)) =
      ∑ x : V, star ((v₁ : V → ℂ) x) * (v₂ : V → ℂ) x := by
    rw [Finset.sum_eq_single ⟨0, hT⟩]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [star_zero, zero_mul, Finset.sum_const_zero, zero_add, hnone_v]
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fintype.sum_option]
  ring

end DirectSumHelpers

/-! ### Catalyst-reuse lemma (`lem:catalyst-reuse`, Appendix B) -/

section CatalystReuse

variable {Dom ι V Z : Type*}

private lemma applyMat_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix α α ℂ) (u : EuclideanSpace ℂ β) (p : β) :
    (applyMat (M.submatrix e.symm e.symm) u).ofLp p =
      ∑ a : α, M (e.symm p) a * u.ofLp (e a) := by
  change ∑ q : β, M (e.symm p) (e.symm q) * u.ofLp q = _
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]

/-- Equivalence splitting `Option ι × Option ((Fin T × V) ⊕ Z)` into the clock-target block
`Fin T × V` (at query index `none`) and its complement. -/
private def clockSliceEquiv {T : ℕ} :
    (Fin T × V) ⊕ (Option ι ⊕ (Option ι × Z) ⊕ (ι × (Fin T × V))) ≃
      Option ι × Option ((Fin T × V) ⊕ Z) where
  toFun
    | Sum.inl tv => (none, some (Sum.inl tv))
    | Sum.inr (Sum.inl k) => (k, none)
    | Sum.inr (Sum.inr (Sum.inl (k, z))) => (k, some (Sum.inr z))
    | Sum.inr (Sum.inr (Sum.inr (i, tv))) => (some i, some (Sum.inl tv))
  invFun
    | (k, none) => Sum.inr (Sum.inl k)
    | (k, some (Sum.inr z)) => Sum.inr (Sum.inr (Sum.inl (k, z)))
    | (none, some (Sum.inl tv)) => Sum.inl tv
    | (some i, some (Sum.inl tv)) => Sum.inr (Sum.inr (Sum.inr (i, tv)))
  left_inv := fun x => by rcases x with tv | (k | (⟨k, z⟩ | ⟨i, tv⟩)) <;> rfl
  right_inv := fun p => by
    rcases p with ⟨k, a⟩
    cases a with
    | none => rfl
    | some b =>
      cases b with
      | inl tv => cases k <;> rfl
      | inr z => rfl

/-- Lift a clock unitary `H` on `Fin T` to `Option ι × Option ((Fin T × V) ⊕ Z)`, acting as
`H ⊗ I_V` on `(none, some (Sum.inl (·, ·)))` and as the identity elsewhere. -/
private def liftClockMat [DecidableEq ι] [DecidableEq V] [DecidableEq Z] {T : ℕ}
    (H : Matrix (Fin T) (Fin T) ℂ) :
    Matrix (Option ι × Option ((Fin T × V) ⊕ Z)) (Option ι × Option ((Fin T × V) ⊕ Z)) ℂ :=
  (Matrix.fromBlocks (Matrix.of fun (p q : Fin T × V) => if p.2 = q.2 then H p.1 q.1 else 0)
    0 0 1).submatrix clockSliceEquiv.symm clockSliceEquiv.symm

private lemma liftClockMat_mem_unitaryGroup [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [Fintype Z] [DecidableEq Z] {T : ℕ} {H : Matrix (Fin T) (Fin T) ℂ}
    (hH : H ∈ Matrix.unitaryGroup (Fin T) ℂ) :
    liftClockMat (ι := ι) (V := V) (Z := Z) H ∈
      Matrix.unitaryGroup (Option ι × Option ((Fin T × V) ⊕ Z)) ℂ := by
  let B : Matrix (Fin T × V) (Fin T × V) ℂ :=
    Matrix.of fun p q => if p.2 = q.2 then H p.1 q.1 else 0
  have hB_unit : Bᴴ * B = 1 := by
    have hH' : Hᴴ * H = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hH
    ext ⟨j₁, v₁⟩ ⟨j₂, v₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner : ∀ l : Fin T, (∑ w : V, Bᴴ (j₁, v₁) (l, w) * B (l, w) (j₂, v₂)) =
        if v₁ = v₂ then Hᴴ j₁ l * H l j₂ else 0 := fun l => by
      rw [Finset.sum_eq_single v₁]
      · simp only [B, conjTranspose_apply, Matrix.of_apply, ↓reduceIte]
        by_cases hv : v₁ = v₂ <;> simp [hv]
      · intro w _ hw
        simp [B, conjTranspose_apply, hw]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner]
    by_cases hv : v₁ = v₂
    · subst hv
      have h1 := congrFun (congrFun hH' j₁) j₂
      rw [Matrix.mul_apply] at h1
      simp only [↓reduceIte, h1, Matrix.one_apply, Prod.mk.injEq, and_true]
    · simp [hv]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, liftClockMat,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.conjTranspose_one, Matrix.one_mul]
  change (Matrix.fromBlocks (Bᴴ * B) 0 0 1).submatrix
    (clockSliceEquiv (ι := ι) (V := V) (Z := Z) (T := T)).symm
    (clockSliceEquiv (ι := ι) (V := V) (Z := Z) (T := T)).symm = 1
  simp [hB_unit, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

private lemma applyMat_liftClockMat [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [Fintype Z] [DecidableEq Z] {T : ℕ}
    (H : Matrix (Fin T) (Fin T) ℂ)
    (u : EuclideanSpace ℂ (Option ι × Option ((Fin T × V) ⊕ Z)))
    (p : Option ι × Option ((Fin T × V) ⊕ Z)) :
    (applyMat (liftClockMat (ι := ι) (V := V) (Z := Z) H) u :
      Option ι × Option ((Fin T × V) ⊕ Z) → ℂ) p =
      match p with
      | (none, some (Sum.inl (j, v))) =>
          ∑ l : Fin T, H j l * (u : Option ι × Option ((Fin T × V) ⊕ Z) → ℂ)
            (none, some (Sum.inl (l, v)))
      | p => (u : Option ι × Option ((Fin T × V) ⊕ Z) → ℂ) p := by
  rw [liftClockMat, applyMat_submatrix_equiv, Fintype.sum_sum_type]
  rcases p with ⟨k, a⟩
  cases a with
  | none =>
    have hsymm : (clockSliceEquiv (ι := ι) (V := V) (Z := Z) (T := T)).symm (k, none) =
        Sum.inr (Sum.inl k) := rfl
    rw [hsymm]
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      zero_add, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    rw [Finset.sum_eq_single (Sum.inl k)]
    · simp [clockSliceEquiv]
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | some b =>
    cases b with
    | inl tv =>
      rcases tv with ⟨j, v⟩
      cases k with
      | none =>
        have hsymm : (clockSliceEquiv (ι := ι) (V := V) (Z := Z) (T := T)).symm
            (none, some (Sum.inl (j, v))) = Sum.inl (j, v) := rfl
        rw [hsymm]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
          zero_mul, Finset.sum_const_zero, add_zero, Matrix.of_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_eq_single v]
        · simp [clockSliceEquiv]
        · intro w _ hw; simp [Ne.symm hw]
        · intro h; exact (h (Finset.mem_univ _)).elim
      | some i =>
        have hsymm : (clockSliceEquiv (ι := ι) (V := V) (Z := Z) (T := T)).symm
            (some i, some (Sum.inl (j, v))) = Sum.inr (Sum.inr (Sum.inr (i, (j, v)))) := rfl
        rw [hsymm]
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
          zero_add, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        rw [Finset.sum_eq_single (Sum.inr (Sum.inr (i, (j, v))))]
        · simp [clockSliceEquiv]
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
    | inr z =>
      have hsymm : (clockSliceEquiv (ι := ι) (V := V) (Z := Z) (T := T)).symm
          (k, some (Sum.inr z)) = Sum.inr (Sum.inr (Sum.inl (k, z))) := rfl
      rw [hsymm]
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
        zero_add, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      rw [Finset.sum_eq_single (Sum.inr (Sum.inl (k, z)))]
      · simp [clockSliceEquiv]
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact (h (Finset.mem_univ _)).elim

/-- Equivalence splitting `Option ι × Option ((Fin T × V) ⊕ Z)` into the active subspace
`V ⊕ (Option ι × Z)` (at clock slice `t`) and the inert complement. -/
private def stepSliceEquiv {T : ℕ} (t : Fin T) :
    (V ⊕ (Option ι × Z)) ⊕
      (Option ι ⊕ ({j : Fin T // j ≠ t} × V) ⊕ (ι × (Fin T × V))) ≃
      Option ι × Option ((Fin T × V) ⊕ Z) where
  toFun
    | Sum.inl (Sum.inl v) => (none, some (Sum.inl (t, v)))
    | Sum.inl (Sum.inr (k, z)) => (k, some (Sum.inr z))
    | Sum.inr (Sum.inl k) => (k, none)
    | Sum.inr (Sum.inr (Sum.inl (j, v))) => (none, some (Sum.inl (j.1, v)))
    | Sum.inr (Sum.inr (Sum.inr (i, tv))) => (some i, some (Sum.inl tv))
  invFun
    | (k, none) => Sum.inr (Sum.inl k)
    | (k, some (Sum.inr z)) => Sum.inl (Sum.inr (k, z))
    | (none, some (Sum.inl (j, v))) =>
        if h : j = t then Sum.inl (Sum.inl v)
        else Sum.inr (Sum.inr (Sum.inl (⟨j, h⟩, v)))
    | (some i, some (Sum.inl tv)) => Sum.inr (Sum.inr (Sum.inr (i, tv)))
  left_inv := fun x => by
    rcases x with (v | ⟨k, z⟩) | (k | (⟨⟨j, hj⟩, v⟩ | ⟨i, tv⟩))
    · simp
    · simp
    · simp
    · simp [hj]
    · simp
  right_inv := fun p => by
    rcases p with ⟨k, a⟩
    cases a with
    | none => rfl
    | some b =>
      cases b with
      | inl tv =>
        rcases tv with ⟨j, v⟩
        cases k with
        | none =>
          by_cases h : j = t
          · subst h; simp
          · simp [h]
        | some i => rfl
      | inr z => rfl

/-- Lift a unitary `U` on `V ⊕ (Option ι × Z)` to `Option ι × Option ((Fin T × V) ⊕ Z)`, acting
on clock slice `t : Fin T` and the catalyst space `Option ι × Z`, and as the identity elsewhere. -/
private def liftStepMat [DecidableEq ι] [DecidableEq V] {T : ℕ}
    (t : Fin T) (U : Matrix (V ⊕ (Option ι × Z)) (V ⊕ (Option ι × Z)) ℂ) :
    Matrix (Option ι × Option ((Fin T × V) ⊕ Z)) (Option ι × Option ((Fin T × V) ⊕ Z)) ℂ :=
  (Matrix.fromBlocks U 0 0 1).submatrix (stepSliceEquiv t).symm (stepSliceEquiv t).symm

private lemma liftStepMat_mem_unitaryGroup [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [Fintype Z] [DecidableEq Z] {T : ℕ} (t : Fin T)
    {U : Matrix (V ⊕ (Option ι × Z)) (V ⊕ (Option ι × Z)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (V ⊕ (Option ι × Z)) ℂ) :
    liftStepMat (ι := ι) (V := V) (Z := Z) t U ∈
      Matrix.unitaryGroup (Option ι × Option ((Fin T × V) ⊕ Z)) ℂ := by
  have hU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, liftStepMat,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply]
  simp [hU', Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

private lemma applyMat_liftStepMat [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [Fintype Z] {T : ℕ} (t : Fin T)
    (U : Matrix (V ⊕ (Option ι × Z)) (V ⊕ (Option ι × Z)) ℂ)
    (u : EuclideanSpace ℂ (Option ι × Option ((Fin T × V) ⊕ Z)))
    (p : Option ι × Option ((Fin T × V) ⊕ Z)) :
    (applyMat (liftStepMat (ι := ι) (V := V) (Z := Z) t U) u :
      Option ι × Option ((Fin T × V) ⊕ Z) → ℂ) p =
      match p with
      | (none, some (Sum.inl (j, v))) =>
          if j = t then
            (∑ w : V, U (Sum.inl v) (Sum.inl w) *
              (u : Option ι × Option ((Fin T × V) ⊕ Z) → ℂ) (none, some (Sum.inl (t, w)))) +
            (∑ kz : Option ι × Z, U (Sum.inl v) (Sum.inr kz) *
              (u : Option ι × Option ((Fin T × V) ⊕ Z) → ℂ) (kz.1, some (Sum.inr kz.2)))
          else (u : Option ι × Option ((Fin T × V) ⊕ Z) → ℂ) (none, some (Sum.inl (j, v)))
      | (k, some (Sum.inr z)) =>
          (∑ w : V, U (Sum.inr (k, z)) (Sum.inl w) *
            (u : Option ι × Option ((Fin T × V) ⊕ Z) → ℂ) (none, some (Sum.inl (t, w)))) +
          (∑ kz : Option ι × Z, U (Sum.inr (k, z)) (Sum.inr kz) *
            (u : Option ι × Option ((Fin T × V) ⊕ Z) → ℂ) (kz.1, some (Sum.inr kz.2)))
      | p => (u : Option ι × Option ((Fin T × V) ⊕ Z) → ℂ) p := by
  rw [liftStepMat, applyMat_submatrix_equiv, Fintype.sum_sum_type]
  rcases p with ⟨k, a⟩
  cases a with
  | none =>
    have hsymm : (stepSliceEquiv (ι := ι) (V := V) (Z := Z) t).symm (k, none) =
        Sum.inr (Sum.inl k) := rfl
    rw [hsymm]
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      zero_add, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    rw [Finset.sum_eq_single (Sum.inl k)]
    · simp [stepSliceEquiv]
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | some b =>
    cases b with
    | inl tv =>
      rcases tv with ⟨j, v⟩
      cases k with
      | none =>
        by_cases hj : j = t
        · subst hj
          have hsymm : (stepSliceEquiv (ι := ι) (V := V) (Z := Z) j).symm
              (none, some (Sum.inl (j, v))) = Sum.inl (Sum.inl v) := by
            simp [stepSliceEquiv]
          rw [hsymm]
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
            zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_sum_type, stepSliceEquiv,
            ↓reduceIte]
          rfl
        · have hsymm : (stepSliceEquiv (ι := ι) (V := V) (Z := Z) t).symm
              (none, some (Sum.inl (j, v))) = Sum.inr (Sum.inr (Sum.inl (⟨j, hj⟩, v))) := by
            simp [stepSliceEquiv, hj]
          rw [hsymm]
          simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
            zero_add, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, hj, ↓reduceIte]
          rw [Finset.sum_eq_single (Sum.inr (Sum.inl (⟨j, hj⟩, v)))]
          · simp [stepSliceEquiv]
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
      | some i =>
        have hsymm : (stepSliceEquiv (ι := ι) (V := V) (Z := Z) t).symm
            (some i, some (Sum.inl (j, v))) = Sum.inr (Sum.inr (Sum.inr (i, (j, v)))) := rfl
        rw [hsymm]
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
          zero_add, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        rw [Finset.sum_eq_single (Sum.inr (Sum.inr (i, (j, v))))]
        · simp [stepSliceEquiv]
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
    | inr z =>
      have hsymm : (stepSliceEquiv (ι := ι) (V := V) (Z := Z) t).symm (k, some (Sum.inr z)) =
          Sum.inl (Sum.inr (k, z)) := rfl
      rw [hsymm]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_sum_type, stepSliceEquiv]
      rfl

/-- Lemma 3.9 (`lem:catalyst-reuse`): given a single-query catalyst unitary `U` on
`V ⊕ (Option ι × Z)` satisfying `U (|a_x⟩ ⊕ O^x |κ_x⟩) = |b_x⟩ ⊕ √r |κ_x⟩` for `r > 0`, for every
`T ≥ 1` there is a `T`-query sequence of unitaries on `Option ι × Option ((Fin T × V) ⊕ Z)` mapping
`|a_x⟩ ⊕ |κ_x⟩ / √s` to `|b_x⟩ ⊕ r^{T/2} |κ_x⟩ / √s`, where `s = ∑_{j=0}^{T-1} r^j`. -/
theorem catalyst_reuse_on [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq Z]
    {inp : Dom → ι → Bool} {r : ℝ} (hr : 0 < r)
    (a b : Dom → EuclideanSpace ℂ V)
    (κ : Dom → EuclideanSpace ℂ (Option ι × Z))
    (U : Matrix (V ⊕ (Option ι × Z)) (V ⊕ (Option ι × Z)) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (V ⊕ (Option ι × Z)) ℂ)
    (hstep : ∀ x : Dom,
      applyMat U (directSumVec (a x) (applyMat (coherentOracleOn inp x) (κ x))) =
        directSumVec (b x) (((Real.sqrt r : ℝ) : ℂ) • κ x))
    (T : ℕ) (hT : 1 ≤ T) :
    let α := Option ((Fin T × V) ⊕ Z)
    let s : ℝ := ∑ j ∈ Finset.range T, r ^ j
    ∃ (W : Fin (T + 1) → Matrix (Option ι × α) (Option ι × α) ℂ),
      (∀ t, W t ∈ Matrix.unitaryGroup (Option ι × α) ℂ) ∧
      ∀ x : Dom,
        applyMat (QueryAlgorithm.execOn inp W x T le_rfl)
          (catalystEmbed (ι := ι) hT (a x) (((Real.sqrt s)⁻¹ : ℝ) • κ x)) =
          catalystEmbed (ι := ι) hT (b x)
            (((Real.sqrt (r ^ T) / Real.sqrt s : ℝ) : ℂ) • κ x) := by
  intro α s
  have hs_pos : 0 < s := geom_sum_pos hr hT
  -- Clock preparation unitary H : e_0 ↦ g where g_j = √(r^j / s)
  let e0 : EuclideanSpace ℂ (Fin T) := EuclideanSpace.single ⟨0, hT⟩ (1 : ℂ)
  let g : EuclideanSpace ℂ (Fin T) :=
    (EuclideanSpace.equiv (Fin T) ℂ).symm fun j => ((Real.sqrt (r ^ (j : ℕ) / s) : ℝ) : ℂ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hg_norm : ‖g‖ = 1 := by
    have hsq : ‖g‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_eq_star_dotProduct_left]
      have hsum : (star (g : Fin T → ℂ) ⬝ᵥ (g : Fin T → ℂ)) = 1 := by
        change ∑ j : Fin T, star ((Real.sqrt (r ^ (j : ℕ) / s) : ℝ) : ℂ) *
          ((Real.sqrt (r ^ (j : ℕ) / s) : ℝ) : ℂ) = 1
        have hterm : ∀ j : Fin T,
            star ((Real.sqrt (r ^ (j : ℕ) / s) : ℝ) : ℂ) *
              ((Real.sqrt (r ^ (j : ℕ) / s) : ℝ) : ℂ) = ((r ^ (j : ℕ) / s : ℝ) : ℂ) := fun j => by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (div_nonneg (pow_nonneg (le_of_lt hr) _) (le_of_lt hs_pos))]
        simp_rw [hterm]
        rw [← Complex.ofReal_sum]
        have hfin : (∑ j : Fin T, r ^ (j : ℕ) / s) = 1 := by
          rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun j => r ^ j) T]
          exact div_self (ne_of_gt hs_pos)
        rw [hfin, Complex.ofReal_one]
      rw [hsum]; simp
    nlinarith [norm_nonneg g]
  obtain ⟨H, hH, hHmap⟩ := exists_unitary_mapping_unit_vec he0_norm hg_norm
  have hH_col0 : ∀ j : Fin T, H j ⟨0, hT⟩ = ((Real.sqrt (r ^ (j : ℕ) / s) : ℝ) : ℂ) := fun j => by
    have h := congrFun (congrArg (fun v : EuclideanSpace ℂ (Fin T) => (v : Fin T → ℂ)) hHmap) j
    simpa [applyMat_apply, Matrix.mulVec, dotProduct, e0, g, EuclideanSpace.single,
      PiLp.single_apply] using h
  have hHadj_g : applyMat Hᴴ g = e0 := by
    rw [← hHmap, ← applyMat_mul]
    have hHH : Hᴴ * H = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hH
    rw [hHH, applyMat_one]
  have hHadj_sum : ∀ j : Fin T,
      (∑ l : Fin T, Hᴴ j l * ((Real.sqrt (r ^ (l : ℕ) / s) : ℝ) : ℂ)) =
        if j = ⟨0, hT⟩ then 1 else 0 := fun j => by
    have h := congrFun (congrArg (fun v : EuclideanSpace ℂ (Fin T) => (v : Fin T → ℂ)) hHadj_g) j
    simpa [applyMat_apply, Matrix.mulVec, dotProduct, e0, g, EuclideanSpace.single,
      PiLp.single_apply, eq_comm] using h
  -- Unitary sequence W' before final Hᴴ
  let W' : Fin (T + 1) → Matrix (Option ι × α) (Option ι × α) ℂ := fun k =>
    if h : k.1 = 0 then liftClockMat H
    else liftStepMat ⟨k.1 - 1, by omega⟩ U
  have hW'_unit : ∀ k, W' k ∈ Matrix.unitaryGroup (Option ι × α) ℂ := fun k => by
    dsimp [W']
    split_ifs
    · exact liftClockMat_mem_unitaryGroup hH
    · exact liftStepMat_mem_unitaryGroup _ hU
  -- Final unitary sequence W with Hᴴ composed into the last unitary
  let HextAdj : Matrix (Option ι × α) (Option ι × α) ℂ := liftClockMat Hᴴ
  have hHextAdj_unit : HextAdj ∈ Matrix.unitaryGroup (Option ι × α) ℂ := by
    have hHadj : Hᴴ ∈ Matrix.unitaryGroup (Fin T) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact (Matrix.mem_unitaryGroup_iff).mp hH
    exact liftClockMat_mem_unitaryGroup hHadj
  let W : Fin (T + 1) → Matrix (Option ι × α) (Option ι × α) ℂ := fun k =>
    if k.1 = T then HextAdj * W' k else W' k
  have hW_unit : ∀ k, W k ∈ Matrix.unitaryGroup (Option ι × α) ℂ := fun k => by
    dsimp [W]
    split_ifs
    · exact Submonoid.mul_mem _ hHextAdj_unit (hW'_unit k)
    · exact hW'_unit k
  refine ⟨W, hW_unit, fun x => ?_⟩
  -- Intermediate state σ_t after t queries (before final Hᴴ)
  let σ : ℕ → EuclideanSpace ℂ (Option ι × α) := fun t =>
    (EuclideanSpace.equiv (Option ι × α) ℂ).symm fun p =>
      match p with
      | (none, some (Sum.inl (j, v))) =>
          ((Real.sqrt (r ^ (j : ℕ) / s) : ℝ) : ℂ) *
            (if j.1 < t then (b x : V → ℂ) v else (a x : V → ℂ) v)
      | (k, some (Sum.inr z)) =>
          ((Real.sqrt (r ^ t / s) : ℝ) : ℂ) * (κ x : Option ι × Z → ℂ) (k, z)
      | _ => 0
  have hexec_W' : ∀ (t : ℕ) (ht : t ≤ T),
      applyMat (QueryAlgorithm.execOn inp W' x t ht)
        (catalystEmbed (ι := ι) hT (a x) (((Real.sqrt s)⁻¹ : ℝ) • κ x)) = σ t := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [QueryAlgorithm.execOn_zero, W']
      apply (EuclideanSpace.equiv (Option ι × α) ℂ).injective
      ext p
      change (applyMat (liftClockMat H)
        (catalystEmbed (ι := ι) hT (a x) (((Real.sqrt s)⁻¹ : ℝ) • κ x)) : Option ι × α → ℂ) p =
        (σ 0 : Option ι × α → ℂ) p
      rw [applyMat_liftClockMat]
      rcases p with ⟨k, a₁⟩
      cases a₁ with
      | none => cases k <;> rfl
      | some b₁ =>
        cases b₁ with
        | inl tv₁ =>
          rcases tv₁ with ⟨j₁, v₁⟩
          cases k with
          | none =>
            dsimp only
            rw [Finset.sum_eq_single ⟨0, hT⟩]
            · simp [catalystEmbed, σ, hH_col0]
            · intro l _ hl; simp [catalystEmbed, hl]
            · intro h; exact (h (Finset.mem_univ _)).elim
          | some _ => rfl
        | inr z₁ =>
          cases k <;>
            simp [catalystEmbed, σ, PiLp.smul_apply, Complex.real_smul, pow_zero, one_div,
              Real.sqrt_inv]
    | succ t ih =>
      intro ht
      simp only [QueryAlgorithm.execOn_succ]
      rw [applyMat_mul, applyMat_mul, ih (Nat.le_of_succ_le ht)]
      have hWt : W' ⟨t + 1, Nat.lt_succ_of_le ht⟩ = liftStepMat ⟨t, ht⟩ U := by
        simp [W']
      rw [hWt]
      let σO : EuclideanSpace ℂ (Option ι × α) := applyMat (coherentOracleOn inp x) (σ t)
      have hσO_val : ∀ p : Option ι × α, (σO : Option ι × α → ℂ) p =
          match p with
          | (none, some (Sum.inl (j, v))) =>
              ((Real.sqrt (r ^ (j : ℕ) / s) : ℝ) : ℂ) *
                (if j.1 < t then (b x : V → ℂ) v else (a x : V → ℂ) v)
          | (k, some (Sum.inr z)) =>
              ((Real.sqrt (r ^ t / s) : ℝ) : ℂ) *
                (applyMat (coherentOracleOn inp x) (κ x) : Option ι × Z → ℂ) (k, z)
          | _ => 0 := fun p => by
        change (coherentOracleOn inp x *ᵥ (σ t : Option ι × α → ℂ)) p = _
        simp only [coherentOracleOn_def, Matrix.mulVec_diagonal]
        rcases p with ⟨i₁, a₁⟩
        cases a₁ with
        | none => cases i₁ <;> simp [σ]
        | some b₁ =>
          cases b₁ with
          | inl _ => cases i₁ <;> simp [σ, oraclePhase_none]
          | inr z₁ =>
            cases i₁ <;>
              (dsimp only
               change oraclePhase inp x _ * (((Real.sqrt (r ^ t / s) : ℝ) : ℂ) *
                 (κ x).ofLp (_, z₁)) = ((Real.sqrt (r ^ t / s) : ℝ) : ℂ) *
                 ((Matrix.diagonal fun p : Option ι × Z => oraclePhase inp x p.1) *ᵥ
                   (κ x).ofLp) (_, z₁)
               rw [Matrix.mulVec_diagonal]; ring)
      let ct : ℂ := ((Real.sqrt (r ^ t / s) : ℝ) : ℂ)
      have hct_r : ct * ((Real.sqrt r : ℝ) : ℂ) = ((Real.sqrt (r ^ (t + 1) / s) : ℝ) : ℂ) := by
        simp only [ct, ← Complex.ofReal_mul, ← Real.sqrt_mul
          (div_nonneg (pow_nonneg (le_of_lt hr) t) (le_of_lt hs_pos))]
        congr 2; rw [pow_succ]; ring
      have hU_inl : ∀ v : V,
          (∑ w : V, U (Sum.inl v) (Sum.inl w) * (a x : V → ℂ) w) +
          (∑ kz : Option ι × Z, U (Sum.inl v) (Sum.inr kz) *
            (applyMat (coherentOracleOn inp x) (κ x) : Option ι × Z → ℂ) kz) =
          (b x : V → ℂ) v := fun v => by
        have h := congrFun (congrArg (fun u : EuclideanSpace ℂ (V ⊕ (Option ι × Z)) =>
          (u : V ⊕ (Option ι × Z) → ℂ)) (hstep x)) (Sum.inl v)
        simpa [applyMat_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          directSumVec] using h
      have hU_inr : ∀ kz : Option ι × Z,
          (∑ w : V, U (Sum.inr kz) (Sum.inl w) * (a x : V → ℂ) w) +
          (∑ kz' : Option ι × Z, U (Sum.inr kz) (Sum.inr kz') *
            (applyMat (coherentOracleOn inp x) (κ x) : Option ι × Z → ℂ) kz') =
          ((Real.sqrt r : ℝ) : ℂ) * (κ x : Option ι × Z → ℂ) kz := fun kz => by
        have h := congrFun (congrArg (fun u : EuclideanSpace ℂ (V ⊕ (Option ι × Z)) =>
          (u : V ⊕ (Option ι × Z) → ℂ)) (hstep x)) (Sum.inr kz)
        simpa [applyMat_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, directSumVec,
          PiLp.smul_apply, smul_eq_mul] using h
      apply (EuclideanSpace.equiv (Option ι × α) ℂ).injective
      ext p
      change (applyMat (liftStepMat ⟨t, ht⟩ U) σO : Option ι × α → ℂ) p =
        (σ (t + 1) : Option ι × α → ℂ) p
      rw [applyMat_liftStepMat]
      rcases p with ⟨i₁, a₁⟩
      cases a₁ with
      | none => cases i₁ <;> simp [hσO_val, σ]
      | some b₁ =>
        cases b₁ with
        | inl tv₁ =>
          rcases tv₁ with ⟨j₁, v₁⟩
          cases i₁ with
          | none =>
            by_cases hj : j₁ = ⟨t, ht⟩
            · subst hj
              simp only [↓reduceIte, hσO_val, lt_self_iff_false]
              have h1 : (∑ w : V, U (Sum.inl v₁) (Sum.inl w) * (ct * (a x : V → ℂ) w)) =
                  ct * ∑ w : V, U (Sum.inl v₁) (Sum.inl w) * (a x : V → ℂ) w := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
              have h2 : (∑ kz : Option ι × Z, U (Sum.inl v₁) (Sum.inr kz) *
                  (ct * (applyMat (coherentOracleOn inp x) (κ x) : Option ι × Z → ℂ) kz)) =
                  ct * ∑ kz : Option ι × Z, U (Sum.inl v₁) (Sum.inr kz) *
                    (applyMat (coherentOracleOn inp x) (κ x) : Option ι × Z → ℂ) kz := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun kz _ => by ring
              change (∑ w : V, U (Sum.inl v₁) (Sum.inl w) * (ct * (a x : V → ℂ) w)) +
                (∑ kz : Option ι × Z, U (Sum.inl v₁) (Sum.inr kz) *
                  (ct * (applyMat (coherentOracleOn inp x) (κ x) : Option ι × Z → ℂ) kz)) = _
              rw [h1, h2, ← mul_add, hU_inl v₁]
              simp [σ, ct]
            · simp only [hj, ↓reduceIte, hσO_val]
              have hjne : j₁.1 ≠ t := fun h => hj (Fin.ext h)
              have hlt_iff : j₁.1 < t + 1 ↔ j₁.1 < t := by omega
              change ((Real.sqrt (r ^ (j₁ : ℕ) / s) : ℝ) : ℂ) *
                  (if j₁.1 < t then (b x : V → ℂ) v₁ else (a x : V → ℂ) v₁) =
                ((Real.sqrt (r ^ (j₁ : ℕ) / s) : ℝ) : ℂ) *
                  (if j₁.1 < t + 1 then (b x : V → ℂ) v₁ else (a x : V → ℂ) v₁)
              simp only [hlt_iff]
          | some _ => simp [hσO_val, σ]
        | inr z₁ =>
          simp only [hσO_val, lt_self_iff_false, ↓reduceIte]
          have h1 : (∑ w : V, U (Sum.inr (i₁, z₁)) (Sum.inl w) * (ct * (a x : V → ℂ) w)) =
              ct * ∑ w : V, U (Sum.inr (i₁, z₁)) (Sum.inl w) * (a x : V → ℂ) w := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
          have h2 : (∑ kz : Option ι × Z, U (Sum.inr (i₁, z₁)) (Sum.inr kz) *
              (ct * (applyMat (coherentOracleOn inp x) (κ x) : Option ι × Z → ℂ) kz)) =
              ct * ∑ kz : Option ι × Z, U (Sum.inr (i₁, z₁)) (Sum.inr kz) *
                (applyMat (coherentOracleOn inp x) (κ x) : Option ι × Z → ℂ) kz := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun kz _ => by ring
          change (∑ w : V, U (Sum.inr (i₁, z₁)) (Sum.inl w) * (ct * (a x : V → ℂ) w)) +
            (∑ kz : Option ι × Z, U (Sum.inr (i₁, z₁)) (Sum.inr kz) *
              (ct * (applyMat (coherentOracleOn inp x) (κ x) : Option ι × Z → ℂ) kz)) = _
          rw [h1, h2, ← mul_add, hU_inr (i₁, z₁), ← mul_assoc, hct_r]
          simp [σ]
  -- Relate execOn W to HextAdj * execOn W'
  have hexec_lt : ∀ (t : ℕ) (ht : t < T),
      QueryAlgorithm.execOn inp W x t (le_of_lt ht) =
        QueryAlgorithm.execOn inp W' x t (le_of_lt ht) := by
    intro t
    induction t with
    | zero => intro ht; simp [QueryAlgorithm.execOn_zero, W,
      Nat.ne_of_lt ht]
    | succ k ih =>
      intro ht
      simp only [QueryAlgorithm.execOn_succ, W, Nat.ne_of_lt ht,
        ↓reduceIte]
      rw [ih (Nat.lt_of_succ_lt ht)]
  have hexec_T : QueryAlgorithm.execOn inp W x T le_rfl =
      HextAdj * QueryAlgorithm.execOn inp W' x T le_rfl := by
    cases T with
    | zero => omega
    | succ T' =>
      simp only [QueryAlgorithm.execOn_succ, W, ↓reduceIte]
      rw [hexec_lt T' (Nat.lt_succ_self T'), Matrix.mul_assoc, Matrix.mul_assoc]
      simp only [Matrix.mul_assoc]
  rw [hexec_T, applyMat_mul, hexec_W' T le_rfl]
  -- Apply HextAdj = liftClockMat Hᴴ to σ T
  apply (EuclideanSpace.equiv (Option ι × α) ℂ).injective
  ext p
  change (applyMat (liftClockMat Hᴴ) (σ T) : Option ι × α → ℂ) p =
    (catalystEmbed (ι := ι) hT (b x)
      (((Real.sqrt (r ^ T) / Real.sqrt s : ℝ) : ℂ) • κ x) : Option ι × α → ℂ) p
  rw [applyMat_liftClockMat]
  rcases p with ⟨i₁, a₁⟩
  cases a₁ with
  | none => cases i₁ <;> rfl
  | some b₁ =>
    cases b₁ with
    | inl tv₁ =>
      rcases tv₁ with ⟨j₁, v₁⟩
      cases i₁ with
      | none =>
        dsimp only
        have hsum : (∑ l : Fin T, Hᴴ j₁ l * (σ T : Option ι × α → ℂ)
            (none, some (Sum.inl (l, v₁)))) =
            (∑ l : Fin T, Hᴴ j₁ l * ((Real.sqrt (r ^ (l : ℕ) / s) : ℝ) : ℂ)) *
              (b x : V → ℂ) v₁ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          change Hᴴ j₁ l * (((Real.sqrt (r ^ (l : ℕ) / s) : ℝ) : ℂ) *
            (if l.1 < T then (b x : V → ℂ) v₁ else (a x : V → ℂ) v₁)) = _
          simp only [l.isLt, ↓reduceIte, mul_assoc]
        rw [hsum, hHadj_sum j₁]
        by_cases hj : j₁ = ⟨0, hT⟩ <;> simp [catalystEmbed, hj]
      | some _ => rfl
    | inr z₁ =>
      cases i₁ <;>
        (dsimp only
         change ((Real.sqrt (r ^ T / s) : ℝ) : ℂ) * (κ x : Option ι × Z → ℂ) (_, z₁) =
           (((Real.sqrt (r ^ T) / Real.sqrt s : ℝ) : ℂ) * (κ x : Option ι × Z → ℂ) (_, z₁))
         rw [Real.sqrt_div (pow_nonneg (le_of_lt hr) T)])

end CatalystReuse

/-! ### Distributional state conversion (`thm:catalyst-state-conversion`) -/

section StateConversion

variable {Dom ι : Type*}

private lemma distProj_diag_of_nonneg' {μ : Dom → ℝ} {x : Dom} (hx : 0 ≤ μ x) :
    distProj μ x x = ((μ x : ℝ) : ℂ) := by
  simp only [distProj_apply, ← Complex.ofReal_mul, Real.mul_self_sqrt hx]

private lemma catalyst_fidelity_bound [Fintype Dom] [DecidableEq Dom] [Fintype ι] [DecidableEq ι]
    {T : ℕ} (hT : 1 ≤ T) {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {Ψ Ψ' : Matrix Dom Dom ℂ} (hΨ : IsGramMatrix Ψ) (hΨ' : IsGramMatrix Ψ')
    (ψ : Dom → EuclideanSpace ℂ Dom) (hψ : ∀ x y, inner ℂ (ψ x) (ψ y) = Ψ x y)
    (ψ' : Dom → EuclideanSpace ℂ (Option ι × Option ((Fin T × Dom) ⊕ Dom)))
    (hψ' : ∀ x y, inner ℂ (ψ' x) (ψ' y) = Ψ' x y)
    (UQ : Dom → Matrix (Option ι × Option ((Fin T × Dom) ⊕ Dom))
      (Option ι × Option ((Fin T × Dom) ⊕ Dom)) ℂ)
    (hUQ : ∀ x, UQ x ∈ Matrix.unitaryGroup _ ℂ)
    (κs : Dom → EuclideanSpace ℂ (Option ι × Dom))
    (hdiff : ∀ x, ψ' x - catalystEmbed (ι := ι) hT (ψ x) 0 =
      catalystEmbed (ι := ι) hT 0 (κs x) -
        applyMat (UQ x) (catalystEmbed (ι := ι) hT 0 (κs x)))
    {εT : ℝ} (hεT_eq : εT = 2 * ∑ x : Dom, μ x * ‖κs x‖ ^ 2)
    (W : Matrix Dom Dom ℂ) (hWpsd : W.PosSemidef) (hWtr : (W ⊙ distProj μ).trace = 1) :
    let αw := rootFidelity (Ψ ⊙ distProj μ) (W ⊙ distProj μ)
    (1 - εT) * αw - Real.sqrt (εT * (1 - αw)) ≤
      rootFidelity (Ψ' ⊙ distProj μ) (W ⊙ distProj μ) := by
  intro αw
  let α := Option ((Fin T × Dom) ⊕ Dom)
  let ψ0 : Dom → EuclideanSpace ℂ (Option ι × α) := fun x => catalystEmbed (ι := ι) hT (ψ x) 0
  let κ0 : Dom → EuclideanSpace ℂ (Option ι × α) := fun x => catalystEmbed (ι := ι) hT 0 (κs x)
  have hεT_nn : 0 ≤ εT := by
    rw [hεT_eq]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (sq_nonneg _))
  have hnorm_κ0 : ∀ x : Dom, ‖κ0 x‖ ^ 2 = ‖κs x‖ ^ 2 := fun x => by
    dsimp [κ0]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      inner_catalystEmbed, inner_zero_left, zero_add]
  obtain ⟨w, hw⟩ := exists_gram_vectors hWpsd
  let ψμ_v : Dom → EuclideanSpace ℂ Dom := fun x => ((Real.sqrt (μ x) : ℝ) : ℂ) • ψ x
  let wμ_v : Dom → EuclideanSpace ℂ Dom := fun x => ((Real.sqrt (μ x) : ℝ) : ℂ) • w x
  have hA_v : ampMat ψμ_v * (ampMat ψμ_v)ᴴ = (Ψ ⊙ distProj μ)ᵀ := by
    ext x y
    rw [ampMat_mul_conjTranspose_apply]
    simp only [ψμ_v, inner_smul_left, inner_smul_right, hψ, transpose_apply,
      Matrix.hadamard_apply, distProj_apply, Complex.conj_ofReal]
    ring
  have hB_v : ampMat wμ_v * (ampMat wμ_v)ᴴ = (W ⊙ distProj μ)ᵀ := by
    ext x y
    rw [ampMat_mul_conjTranspose_apply]
    simp only [wμ_v, inner_smul_left, inner_smul_right, hw, transpose_apply,
      Matrix.hadamard_apply, distProj_apply, Complex.conj_ofReal]
    ring
  obtain ⟨Uw, hUw, hUhl_w⟩ := uhlmann_exists_unitary wμ_v ψμ_v
  have hμpsd : (distProj μ).PosSemidef := distProj_posSemidef μ
  have hF_vw : rootFidelity (ampMat wμ_v * (ampMat wμ_v)ᴴ)
      (ampMat ψμ_v * (ampMat ψμ_v)ᴴ) = αw := by
    rw [hA_v, hB_v, rootFidelity_transpose (hWpsd.hadamard hμpsd) (hΨ.1.hadamard hμpsd),
      rootFidelity_symm]
  rw [hF_vw] at hUhl_w
  let z0 : ℂ := ∑ x : Dom, inner ℂ (ψμ_v x) (applyMat Uw (wμ_v x))
  let c : ℂ := if z0 = 0 then 1 else star z0 / ((‖z0‖ : ℝ) : ℂ)
  have hc_norm : ‖c‖ = 1 := by
    dsimp [c]
    split_ifs with hz
    · simp
    · have hpos : 0 < ‖z0‖ := norm_pos_iff.mpr hz
      rw [norm_div, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hpos), div_self (ne_of_gt hpos)]
  have hc_z0 : c * z0 = (αw : ℂ) := by
    have hnorm_z0 : ‖z0‖ = αw := hUhl_w
    dsimp [c]
    split_ifs with hz
    · rw [hz, norm_zero] at hnorm_z0
      rw [hz, mul_zero, ← hnorm_z0, Complex.ofReal_zero]
    · have hpos : 0 < ‖z0‖ := norm_pos_iff.mpr hz
      rw [div_mul_eq_mul_div, ← hnorm_z0]
      have hmul : (starRingEnd ℂ) z0 * z0 = ((‖z0‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul, sq, Complex.ofReal_mul, mul_div_cancel_right₀ _
        (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos))]
  let ω_v : Dom → EuclideanSpace ℂ Dom := fun x => c • applyMat Uw (wμ_v x)
  let ψμ : Dom → EuclideanSpace ℂ (Option ι × α) := fun x =>
    ((Real.sqrt (μ x) : ℝ) : ℂ) • ψ0 x
  let ψ'μ : Dom → EuclideanSpace ℂ (Option ι × α) := fun x =>
    ((Real.sqrt (μ x) : ℝ) : ℂ) • ψ' x
  let ωμ : Dom → EuclideanSpace ℂ (Option ι × α) := fun x =>
    catalystEmbed (ι := ι) hT (ω_v x) 0
  have hψ_ω : ∑ x : Dom, inner ℂ (ψμ x) (ωμ x) = (αw : ℂ) := by
    have hterm : ∀ x : Dom, inner ℂ (ψμ x) (ωμ x) =
        c * inner ℂ (ψμ_v x) (applyMat Uw (wμ_v x)) := fun x => by
      have h1 : ψμ x = catalystEmbed (ι := ι) hT (ψμ_v x) 0 := by
        apply (EuclideanSpace.equiv _ ℂ).injective; ext p
        rcases p with ⟨i₁, a₁⟩
        cases a₁ with
        | none => cases i₁ <;> simp [ψμ, ψ0, catalystEmbed]
        | some b₁ =>
          cases b₁ with
          | inl tv₁ =>
            rcases tv₁ with ⟨j₁, v₁⟩
            cases i₁ with
            | none =>
              simp only [ψμ, ψ0, ψμ_v, catalystEmbed, PiLp.smul_apply, smul_eq_mul]
              change ((Real.sqrt (μ x) : ℝ) : ℂ) *
                (if j₁ = ⟨0, hT⟩ then (ψ x).ofLp v₁ else 0) =
                if j₁ = ⟨0, hT⟩ then ((Real.sqrt (μ x) : ℝ) : ℂ) * (ψ x).ofLp v₁ else 0
              split_ifs <;> simp
            | some _ => simp [ψμ, ψ0, catalystEmbed]
          | inr _ => cases i₁ <;> simp [ψμ, ψ0, catalystEmbed]
      rw [h1, inner_catalystEmbed, inner_zero_right, add_zero, inner_smul_right]
    simp_rw [hterm, ← Finset.mul_sum]
    exact hc_z0
  have hA_ψ' : ampMat ψ'μ * (ampMat ψ'μ)ᴴ = (Ψ' ⊙ distProj μ)ᵀ := by
    ext x y
    rw [ampMat_mul_conjTranspose_apply]
    simp only [ψ'μ, inner_smul_left, inner_smul_right, hψ', transpose_apply,
      Matrix.hadamard_apply, distProj_apply, Complex.conj_ofReal]
    ring
  have hB_ω : ampMat ωμ * (ampMat ωμ)ᴴ = (W ⊙ distProj μ)ᵀ := by
    ext x y
    rw [ampMat_mul_conjTranspose_apply]
    dsimp only [ωμ]
    rw [inner_catalystEmbed, inner_zero_right, add_zero]
    dsimp only [ω_v]
    rw [inner_smul_left, inner_smul_right, inner_applyMat_unitary hUw]
    have hcc : (starRingEnd ℂ) c * c = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
      simp
    have h1 := congrFun (congrFun hB_v x) y
    rw [ampMat_mul_conjTranspose_apply] at h1
    rw [← h1]
    calc (starRingEnd ℂ) c * (c * inner ℂ (wμ_v y) (wμ_v x))
        = ((starRingEnd ℂ) c * c) * inner ℂ (wμ_v y) (wμ_v x) := by ring
      _ = inner ℂ (wμ_v y) (wμ_v x) := by rw [hcc, one_mul]
  let e : Dom → EuclideanSpace ℂ (Option ι × α) := fun x => ωμ x - (αw : ℂ) • ψμ x
  have hψ_norm : ∑ x : Dom, ‖ψμ x‖ ^ 2 = 1 := by
    have hterm : ∀ x : Dom, ‖ψμ x‖ ^ 2 = μ x := fun x => by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (hμ.1 x)]
      have h1 : ‖ψ0 x‖ ^ 2 = 1 := by
        dsimp [ψ0]
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_catalystEmbed, inner_zero_right, add_zero,
          hψ, hΨ.2 x]
        simp
      rw [h1, mul_one]
    simp_rw [hterm]
    exact hμ.2
  have hψ'_norm : ∑ x : Dom, ‖ψ'μ x‖ ^ 2 = 1 := by
    have hterm : ∀ x : Dom, ‖ψ'μ x‖ ^ 2 = μ x := fun x => by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (hμ.1 x)]
      have h1 : ‖ψ' x‖ ^ 2 = 1 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hψ', hΨ'.2 x]
        simp
      rw [h1, mul_one]
    simp_rw [hterm]
    exact hμ.2
  have hω_norm : ∑ x : Dom, ‖ωμ x‖ ^ 2 = 1 := by
    have hterm : ∀ x : Dom, ‖ωμ x‖ ^ 2 = ((ampMat ωμ * (ampMat ωμ)ᴴ) x x).re := fun x => by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ampMat_mul_conjTranspose_apply]; rfl
    simp_rw [hterm, hB_ω]
    have h := congrArg Complex.re hWtr
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using h
  have he_ortho_ψ : ∑ x : Dom, inner ℂ (e x) (ψμ x) = 0 := by
    have hterm : ∀ x : Dom, inner ℂ (e x) (ψμ x) =
        inner ℂ (ωμ x) (ψμ x) - (αw : ℂ) * inner ℂ (ψμ x) (ψμ x) := fun x => by
      dsimp only [e]
      rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ x : Dom, inner ℂ (ωμ x) (ψμ x) = (αw : ℂ) := by
      have hconj := congrArg (starRingEnd ℂ) hψ_ω
      simp only [map_sum, inner_conj_symm, Complex.conj_ofReal] at hconj
      exact hconj
    have h2 : ∑ x : Dom, inner ℂ (ψμ x) (ψμ x) = 1 := by
      have hterm2 : ∀ x : Dom, inner ℂ (ψμ x) (ψμ x) = ((‖ψμ x‖ ^ 2 : ℝ) : ℂ) := fun x => by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        exact (Complex.ofReal_pow ‖ψμ x‖ 2).symm
      simp_rw [hterm2, ← Complex.ofReal_sum, hψ_norm, Complex.ofReal_one]
    rw [h1, h2, mul_one, sub_self]
  have he_norm : ∑ x : Dom, ‖e x‖ ^ 2 = 1 - αw ^ 2 := by
    have hterm : ∀ x : Dom, ‖e x‖ ^ 2 =
        ‖ωμ x‖ ^ 2 - 2 * αw * (inner ℂ (ψμ x) (ωμ x)).re + αw ^ 2 * ‖ψμ x‖ ^ 2 := fun x => by
      have h1 := norm_sub_sq (𝕜 := ℂ) (ωμ x) ((αw : ℂ) • ψμ x)
      simp only [norm_smul, Complex.norm_real, inner_smul_right, mul_pow,
        Real.norm_eq_abs, sq_abs] at h1
      have hre : RCLike.re ((αw : ℂ) * inner ℂ (ωμ x) (ψμ x)) =
          αw * (inner ℂ (ψμ x) (ωμ x)).re := by
        change ((αw : ℂ) * inner ℂ (ωμ x) (ψμ x)).re = _
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          ← inner_conj_symm (ωμ x) (ψμ x), Complex.conj_re]
      dsimp only [e]
      rw [h1, hre]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hω_norm, hψ_norm, ← Complex.re_sum, hψ_ω, Complex.ofReal_re]
    ring
  have hF_ge_re : (∑ x : Dom, inner ℂ (ωμ x) (ψ'μ x)).re ≤
      rootFidelity (Ψ' ⊙ distProj μ) (W ⊙ distProj μ) := by
    have hUhl := uhlmann_inner_le ψ'μ ωμ
    rw [hB_ω, hA_ψ', rootFidelity_transpose (hΨ'.1.hadamard hμpsd) (hWpsd.hadamard hμpsd)] at hUhl
    exact (Complex.re_le_norm _).trans hUhl
  have hsplit : (∑ x : Dom, inner ℂ (ωμ x) (ψ'μ x)).re =
      αw * (∑ x : Dom, inner ℂ (ψμ x) (ψ'μ x)).re +
        (∑ x : Dom, inner ℂ (e x) (ψ'μ x)).re := by
    have h1 : ∀ x : Dom, inner ℂ (ωμ x) (ψ'μ x) =
        (αw : ℂ) * inner ℂ (ψμ x) (ψ'μ x) + inner ℂ (e x) (ψ'μ x) := fun x => by
      have hω : ωμ x = (αw : ℂ) • ψμ x + e x := by simp [e]
      conv_lhs => rw [hω]
      rw [inner_add_left, inner_smul_left, Complex.conj_ofReal]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hterm1 : 1 - εT ≤ (∑ x : Dom, inner ℂ (ψμ x) (ψ'μ x)).re := by
    have hdiff_norm : ∑ x : Dom, ‖ψ'μ x - ψμ x‖ ^ 2 =
        2 - 2 * (∑ x : Dom, inner ℂ (ψμ x) (ψ'μ x)).re := by
      have hterm : ∀ x : Dom, ‖ψ'μ x - ψμ x‖ ^ 2 =
          ‖ψ'μ x‖ ^ 2 - 2 * (inner ℂ (ψμ x) (ψ'μ x)).re + ‖ψμ x‖ ^ 2 := fun x => by
        have h1 := norm_sub_sq (𝕜 := ℂ) (ψ'μ x) (ψμ x)
        have hre : RCLike.re (inner ℂ (ψ'μ x) (ψμ x)) = (inner ℂ (ψμ x) (ψ'μ x)).re := by
          change (inner ℂ (ψ'μ x) (ψμ x)).re = _
          rw [← inner_conj_symm (ψ'μ x) (ψμ x), Complex.conj_re]
        rw [hre] at h1
        linarith
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Complex.re_sum]
      rw [hψ'_norm, hψ_norm]
      ring
    have hdiff_le : ∑ x : Dom, ‖ψ'μ x - ψμ x‖ ^ 2 ≤ 2 * εT := by
      rw [hεT_eq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hsub_eq : ψ'μ x - ψμ x =
          ((Real.sqrt (μ x) : ℝ) : ℂ) • (κ0 x - applyMat (UQ x) (κ0 x)) := by
        rw [← smul_sub, hdiff x]
      rw [hsub_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (hμ.1 x)]
      have htri : ‖κ0 x - applyMat (UQ x) (κ0 x)‖ ≤ 2 * ‖κ0 x‖ := by
        calc ‖κ0 x - applyMat (UQ x) (κ0 x)‖
            ≤ ‖κ0 x‖ + ‖applyMat (UQ x) (κ0 x)‖ := norm_sub_le _ _
          _ = ‖κ0 x‖ + ‖κ0 x‖ := by rw [norm_applyMat_unitary (hUQ x)]
          _ = 2 * ‖κ0 x‖ := by ring
      have hsq : ‖κ0 x - applyMat (UQ x) (κ0 x)‖ ^ 2 ≤ 4 * ‖κ0 x‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) htri 2
        linarith
      rw [hnorm_κ0 x] at hsq
      nlinarith [hμ.1 x]
    linarith
  have hterm2 : -Real.sqrt ((1 - αw ^ 2) * εT / 2) ≤
      (∑ x : Dom, inner ℂ (e x) (ψ'μ x)).re := by
    have he_cat0 : ∀ x : Dom, inner ℂ (e x) (κ0 x) = 0 := fun x => by
      have he_emb : e x = catalystEmbed (ι := ι) hT (ω_v x - (αw : ℂ) • ψμ_v x) 0 := by
        apply (EuclideanSpace.equiv _ ℂ).injective; ext p
        rcases p with ⟨i₁, a₁⟩
        cases a₁ with
        | none => cases i₁ <;> simp [e, ωμ, ψμ, ψ0, catalystEmbed]
        | some b₁ =>
          cases b₁ with
          | inl tv₁ =>
            rcases tv₁ with ⟨j₁, v₁⟩
            cases i₁ with
            | none =>
              change (if j₁ = ⟨0, hT⟩ then (ω_v x).ofLp v₁ else 0) -
                (αw : ℂ) * (((Real.sqrt (μ x) : ℝ) : ℂ) *
                  (if j₁ = ⟨0, hT⟩ then (ψ x).ofLp v₁ else 0)) =
                if j₁ = ⟨0, hT⟩ then
                  (ω_v x).ofLp v₁ - (αw : ℂ) * (((Real.sqrt (μ x) : ℝ) : ℂ) * (ψ x).ofLp v₁)
                else 0
              split_ifs <;> simp
            | some _ => simp [e, ωμ, ψμ, ψ0, catalystEmbed]
          | inr _ => cases i₁ <;> simp [e, ωμ, ψμ, ψ0, catalystEmbed]
      rw [he_emb, inner_catalystEmbed, inner_zero_right, inner_zero_left, add_zero]
    have hrew_e : ∑ x : Dom, inner ℂ (e x) (ψ'μ x) =
        -∑ x : Dom, inner ℂ (e x) (((Real.sqrt (μ x) : ℝ) : ℂ) • applyMat (UQ x) (κ0 x)) := by
      have h1 : ∑ x : Dom, inner ℂ (e x) (ψ'μ x) =
          ∑ x : Dom, inner ℂ (e x) (ψ'μ x - ψμ x) := by
        simp_rw [inner_sub_right, Finset.sum_sub_distrib, he_ortho_ψ, sub_zero]
      rw [h1, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsub : ψ'μ x - ψμ x =
          ((Real.sqrt (μ x) : ℝ) : ℂ) • κ0 x -
            ((Real.sqrt (μ x) : ℝ) : ℂ) • applyMat (UQ x) (κ0 x) := by
        dsimp only [ψ'μ, ψμ]
        rw [← smul_sub, hdiff x, smul_sub]
      rw [hsub, inner_sub_right, inner_smul_right, he_cat0 x, mul_zero, zero_sub]
    rw [hrew_e, Complex.neg_re]
    have hcs : |(∑ x : Dom, inner ℂ (e x)
        (((Real.sqrt (μ x) : ℝ) : ℂ) • applyMat (UQ x) (κ0 x))).re| ≤
        Real.sqrt ((1 - αw ^ 2) * εT / 2) := by
      have hnorm_le : ‖∑ x : Dom, inner ℂ (e x)
          (((Real.sqrt (μ x) : ℝ) : ℂ) • applyMat (UQ x) (κ0 x))‖ ^ 2 ≤
          (1 - αw ^ 2) * εT / 2 := by
        have h1 : ‖∑ x : Dom, inner ℂ (e x)
            (((Real.sqrt (μ x) : ℝ) : ℂ) • applyMat (UQ x) (κ0 x))‖ ^ 2 ≤
            (∑ x : Dom, ‖e x‖ ^ 2) *
              (∑ x : Dom, ‖((Real.sqrt (μ x) : ℝ) : ℂ) • applyMat (UQ x) (κ0 x)‖ ^ 2) := by
          calc ‖∑ x : Dom, inner ℂ (e x)
                  (((Real.sqrt (μ x) : ℝ) : ℂ) • applyMat (UQ x) (κ0 x))‖ ^ 2
              ≤ (∑ x : Dom, ‖inner ℂ (e x)
                  (((Real.sqrt (μ x) : ℝ) : ℂ) • applyMat (UQ x) (κ0 x))‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
            _ ≤ (∑ x : Dom, ‖e x‖ *
                  ‖((Real.sqrt (μ x) : ℝ) : ℂ) • applyMat (UQ x) (κ0 x)‖) ^ 2 :=
                pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
                  (Finset.sum_le_sum fun x _ => norm_inner_le_norm (𝕜 := ℂ) _ _) 2
            _ ≤ (∑ x : Dom, ‖e x‖ ^ 2) *
                  (∑ x : Dom, ‖((Real.sqrt (μ x) : ℝ) : ℂ) • applyMat (UQ x) (κ0 x)‖ ^ 2) :=
                Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        have h2 : ∑ x : Dom, ‖((Real.sqrt (μ x) : ℝ) : ℂ) • applyMat (UQ x) (κ0 x)‖ ^ 2 =
            εT / 2 := by
          have hterm : ∀ x : Dom,
              ‖((Real.sqrt (μ x) : ℝ) : ℂ) • applyMat (UQ x) (κ0 x)‖ ^ 2 =
                μ x * ‖κs x‖ ^ 2 := fun x => by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
              Real.sq_sqrt (hμ.1 x), norm_applyMat_unitary (hUQ x), hnorm_κ0 x]
          simp_rw [hterm]
          rw [hεT_eq]; ring
        rw [he_norm, h2] at h1
        linarith
      have habs_le : |(∑ x : Dom, inner ℂ (e x)
          (((Real.sqrt (μ x) : ℝ) : ℂ) • applyMat (UQ x) (κ0 x))).re| ≤
          ‖∑ x : Dom, inner ℂ (e x)
            (((Real.sqrt (μ x) : ℝ) : ℂ) • applyMat (UQ x) (κ0 x))‖ :=
        Complex.abs_re_le_norm _
      have hsq : ‖∑ x : Dom, inner ℂ (e x)
          (((Real.sqrt (μ x) : ℝ) : ℂ) • applyMat (UQ x) (κ0 x))‖ ≤
          Real.sqrt ((1 - αw ^ 2) * εT / 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hnorm_le
      exact habs_le.trans hsq
    linarith [(abs_le.mp hcs).2]
  have hα_nn : 0 ≤ αw := rootFidelity_nonneg _ _
  have hΨtr : (Ψ ⊙ distProj μ).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, hΨ.2, one_mul]
    have hsum : (∑ x : Dom, distProj μ x x) = ((∑ x : Dom, μ x : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun x _ => distProj_diag_of_nonneg' (hμ.1 x)
    rw [hsum, hμ.2, Complex.ofReal_one]
  have hα_le1 : αw ≤ 1 :=
    rootFidelity_le_one ⟨hΨ.1.hadamard hμpsd, hΨtr⟩ ⟨hWpsd.hadamard hμpsd, hWtr⟩
  have hsqrt_le : Real.sqrt ((1 - αw ^ 2) * εT / 2) ≤ Real.sqrt (εT * (1 - αw)) := by
    apply Real.sqrt_le_sqrt
    have hfac : (1 - αw ^ 2) * εT / 2 = ((1 + αw) / 2) * (εT * (1 - αw)) := by ring
    rw [hfac]
    nlinarith [mul_nonneg hεT_nn (sub_nonneg.mpr hα_le1)]
  have hmul : (1 - εT) * αw ≤ αw * (∑ x : Dom, inner ℂ (ψμ x) (ψ'μ x)).re := by
    nlinarith
  linarith

/-- Theorem 3.8 (`thm:catalyst-state-conversion`): distributional state conversion with geometric
catalyst rescaling. Given Gram matrices `Φ, Ψ` and PSD matrices `X_i` with `Φ - Ψ = ∑_i Δ_i ⊙ X_i`
and `Ψ ⪰ ((r - 1)/2) ∑_i X_i` (`r ≥ 1`), for every `T ≥ 1` there exists a Gram matrix `Ψ'`
convertible from `Φ` in `T` queries satisfying both fidelity lower bounds against `Ψ` and against
every PSD `W` with `Tr(W ⊙ |μ⟩⟨μ|) = 1`. -/
theorem catalyst_state_conversion [Fintype Dom] [DecidableEq Dom] [Fintype ι] [DecidableEq ι]
    {inp : Dom → ι → Bool} {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {Φ Ψ : Matrix Dom Dom ℂ} (hΦ : IsGramMatrix Φ) (hΨ : IsGramMatrix Ψ)
    {X : ι → Matrix Dom Dom ℂ} (hXpsd : ∀ i : ι, (X i).PosSemidef)
    {r : ℝ} (hr : 1 ≤ r)
    (hdecomp : Φ - Ψ = ∑ i : ι, disagreeMat inp i ⊙ X i)
    (hdom : (((r - 1) / 2 : ℝ) : ℂ) • (∑ i : ι, X i) ≤ Ψ)
    (T : ℕ) (hT : 1 ≤ T) :
    let s : ℝ := ∑ j ∈ Finset.range T, r ^ j
    let εT : ℝ := (∑ i : ι, ((X i ⊙ distProj μ).trace).re) / s
    ∃ Ψ' : Matrix Dom Dom ℂ,
      IsGramMatrix Ψ' ∧ CanConvert inp Φ Ψ' T ∧
      1 - εT ≤ rootFidelity (Ψ' ⊙ distProj μ) (Ψ ⊙ distProj μ) ∧
      ∀ W : Matrix Dom Dom ℂ, W.PosSemidef → (W ⊙ distProj μ).trace = 1 →
        let α := rootFidelity (Ψ ⊙ distProj μ) (W ⊙ distProj μ)
        (1 - εT) * α - Real.sqrt (εT * (1 - α)) ≤
          rootFidelity (Ψ' ⊙ distProj μ) (W ⊙ distProj μ) := by
  intro s εT
  have hr_pos : 0 < r := by linarith
  have hs_pos : 0 < s := geom_sum_pos hr_pos hT
  -- Step 1: Realize Φ, Ψ, A := Ψ - ((r-1)/2) ∑ X_i, and X_i / 2 as Gram vectors in ℂ^Dom
  obtain ⟨φ, hφ⟩ := exists_gram_vectors hΦ.1
  obtain ⟨ψ, hψ⟩ := exists_gram_vectors hΨ.1
  let A : Matrix Dom Dom ℂ := Ψ - (((r - 1) / 2 : ℝ) : ℂ) • (∑ i : ι, X i)
  have hApsd : A.PosSemidef := Matrix.le_iff.mp hdom
  obtain ⟨a, ha⟩ := exists_gram_vectors hApsd
  have hXhalf_psd : ∀ i : ι, (((1 / 2 : ℝ) : ℂ) • X i).PosSemidef := fun i => by
    have hc : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) :=
      Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
    exact (hXpsd i).smul hc
  choose κi hκi using fun i => exists_gram_vectors (hXhalf_psd i)
  let κ : Dom → EuclideanSpace ℂ (Option ι × Dom) := fun x =>
    (EuclideanSpace.equiv (Option ι × Dom) ℂ).symm fun p =>
      match p with
      | (none, _) => 0
      | (some i, k) => (κi i x : Dom → ℂ) k
  have hκ_inner : ∀ x y : Dom, inner ℂ (κ x) (κ y) =
      ((1 / 2 : ℝ) : ℂ) * ∑ i : ι, X i x y := fun x y => by
    rw [inner_eq_star_dotProduct_left]
    change ∑ p : Option ι × Dom, star ((κ x).ofLp p) * (κ y).ofLp p = _
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    change (∑ _ : Dom, star (0 : ℂ) * 0) +
        ∑ i : ι, ∑ k : Dom, star ((κi i x).ofLp k) * (κi i y).ofLp k = _
    simp only [star_zero, zero_mul, Finset.sum_const_zero, zero_add]
    have hterm : ∀ i : ι, (∑ k : Dom, star ((κi i x : Dom → ℂ) k) * (κi i y : Dom → ℂ) k) =
        ((1 / 2 : ℝ) : ℂ) * X i x y := fun i => by
      have h := hκi i x y
      rw [inner_eq_star_dotProduct_left] at h
      simpa [dotProduct, Pi.star_apply] using h
    simp_rw [hterm, ← Finset.mul_sum]
  have hκO_inner : ∀ x y : Dom,
      inner ℂ (applyMat (coherentOracleOn inp x) (κ x))
        (applyMat (coherentOracleOn inp y) (κ y)) =
        ((1 / 2 : ℝ) : ℂ) * ∑ i : ι, signMat inp i x y * X i x y := fun x y => by
    rw [inner_eq_star_dotProduct_left]
    change star (coherentOracleOn inp x *ᵥ (κ x : Option ι × Dom → ℂ)) ⬝ᵥ
      (coherentOracleOn inp y *ᵥ (κ y : Option ι × Dom → ℂ)) = _
    simp only [coherentOracleOn_def, Matrix.mulVec_diagonal, dotProduct, Pi.star_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    change (∑ _ : Dom, star (oraclePhase inp x none * 0) * (oraclePhase inp y none * 0)) +
        ∑ i : ι, ∑ k : Dom,
          star (oraclePhase inp x (some i) * (κi i x).ofLp k) *
            (oraclePhase inp y (some i) * (κi i y).ofLp k) = _
    simp only [mul_zero, star_zero, Finset.sum_const_zero, zero_add]
    have hterm : ∀ i : ι, (∑ k : Dom,
        star (oraclePhase inp x (some i) * (κi i x : Dom → ℂ) k) *
          (oraclePhase inp y (some i) * (κi i y : Dom → ℂ) k)) =
        signMat inp i x y * (((1 / 2 : ℝ) : ℂ) * X i x y) := fun i => by
      have hphase : star (oraclePhase inp x (some i)) * oraclePhase inp y (some i) =
          signMat inp i x y := by
        cases hx : inp x i <;> cases hy : inp y i <;> simp [oraclePhase_some,
          signMat_apply, hx, hy]
      have h1 : (∑ k : Dom,
          star (oraclePhase inp x (some i) * (κi i x : Dom → ℂ) k) *
            (oraclePhase inp y (some i) * (κi i y : Dom → ℂ) k)) =
          (star (oraclePhase inp x (some i)) * oraclePhase inp y (some i)) *
            (∑ k : Dom, star ((κi i x : Dom → ℂ) k) * (κi i y : Dom → ℂ) k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by simp only [star_mul']; ring
      have h2 : (∑ k : Dom, star ((κi i x : Dom → ℂ) k) * (κi i y : Dom → ℂ) k) =
          ((1 / 2 : ℝ) : ℂ) * X i x y := by
        have h := hκi i x y
        rw [inner_eq_star_dotProduct_left] at h
        simpa [dotProduct, Pi.star_apply] using h
      rw [h1, hphase, h2]
    simp_rw [hterm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- Step 2: Single-query catalyst unitary U : φ_x ⊕ O^x κ_x ↦ a_x ⊕ √r κ_x
  have hgram_U : ∀ x y : Dom,
      inner ℂ (directSumVec (φ x) (applyMat (coherentOracleOn inp x) (κ x)))
        (directSumVec (φ y) (applyMat (coherentOracleOn inp y) (κ y))) =
      inner ℂ (directSumVec (a x) (((Real.sqrt r : ℝ) : ℂ) • κ x))
        (directSumVec (a y) (((Real.sqrt r : ℝ) : ℂ) • κ y)) := fun x y => by
    rw [inner_directSumVec, inner_directSumVec, hφ, ha, hκO_inner,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, hκ_inner]
    have hsq : ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hr_pos)]
    have hdec := congrFun (congrFun hdecomp x) y
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.hadamard_apply] at hdec
    have hsign_dis : ∀ i : ι, (1 : ℂ) - signMat inp i x y = 2 * disagreeMat inp i x y := fun i => by
      cases hx : inp x i <;> cases hy : inp y i <;> simp [signMat_apply, disagreeMat_apply, hx, hy]
      all_goals norm_num
    have hdiff_k : (r : ℂ) * (((1 / 2 : ℝ) : ℂ) * ∑ i : ι, X i x y) -
        ((1 / 2 : ℝ) : ℂ) * ∑ i : ι, signMat inp i x y * X i x y =
        (((r - 1) / 2 : ℝ) : ℂ) * (∑ i : ι, X i x y) +
          ∑ i : ι, disagreeMat inp i x y * X i x y := by
      have hsum_id : (∑ i : ι, ((1 : ℂ) - signMat inp i x y) * X i x y) =
          2 * ∑ i : ι, disagreeMat inp i x y * X i x y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [hsign_dis i]; ring
      have h1 : (∑ i : ι, X i x y) - ∑ i : ι, signMat inp i x y * X i x y =
          ∑ i : ι, ((1 : ℂ) - signMat inp i x y) * X i x y := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      push_cast
      linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * hsum_id
    simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [← mul_assoc, hsq]
    push_cast at hdiff_k ⊢
    linear_combination hdec - hdiff_k
  obtain ⟨U, hU, hUmap⟩ := exists_unitary_of_same_gram
    (fun x => directSumVec (φ x) (applyMat (coherentOracleOn inp x) (κ x)))
    (fun x => directSumVec (a x) (((Real.sqrt r : ℝ) : ℂ) • κ x))
    hgram_U
  -- Step 3: Apply catalyst_reuse_on to obtain T-query unitaries W on Option ι × α
  let α := Option ((Fin T × Dom) ⊕ Dom)
  obtain ⟨W, hW_unit, hW_map⟩ := catalyst_reuse_on hr_pos φ a κ U hU hUmap T hT
  -- Step 4: Restore Ψ from A using another unitary V on Option ι × α
  have hgram_V : ∀ x y : Dom,
      inner ℂ (catalystEmbed (ι := ι) hT (a x) (((Real.sqrt (r ^ T) / Real.sqrt s : ℝ) : ℂ) • κ x))
        (catalystEmbed (ι := ι) hT (a y) (((Real.sqrt (r ^ T) / Real.sqrt s : ℝ) : ℂ) • κ y)) =
      inner ℂ (catalystEmbed (ι := ι) hT (ψ x) (((Real.sqrt s)⁻¹ : ℝ) • κ x))
        (catalystEmbed (ι := ι) hT (ψ y) (((Real.sqrt s)⁻¹ : ℝ) • κ y)) := fun x y => by
    rw [inner_catalystEmbed, inner_catalystEmbed, ha, hψ,
      ← Complex.coe_smul ((Real.sqrt s)⁻¹ : ℝ) (κ x),
      ← Complex.coe_smul ((Real.sqrt s)⁻¹ : ℝ) (κ y),
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.conj_ofReal, hκ_inner]
    have hsq1 : ((Real.sqrt (r ^ T) / Real.sqrt s : ℝ) : ℂ) *
        ((Real.sqrt (r ^ T) / Real.sqrt s : ℝ) : ℂ) = ((r ^ T / s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [div_mul_div_comm, Real.mul_self_sqrt (pow_nonneg (le_of_lt hr_pos) T),
        Real.mul_self_sqrt (le_of_lt hs_pos)]
    have hsq2 : ((Real.sqrt s)⁻¹ : ℝ) * ((Real.sqrt s)⁻¹ : ℝ) = s⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hs_pos)]
    have hgeom : r ^ T / s - (r - 1) = s⁻¹ := by
      have hg := geom_sum_identity r T
      change (r - 1) * s = r ^ T - 1 at hg
      have hs0 : s ≠ 0 := ne_of_gt hs_pos
      field_simp [hs0]
      linarith
    simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      ← mul_assoc, hsq1]
    have hgeom_c : ((r ^ T / s : ℝ) : ℂ) - ((r - 1 : ℝ) : ℂ) = ((s⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, hgeom]
    have hsq2_c : (((Real.sqrt s)⁻¹ : ℝ) : ℂ) * (((Real.sqrt s)⁻¹ : ℝ) : ℂ) =
        ((s⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hsq2]
    rw [hsq2_c]
    push_cast at hgeom_c ⊢
    linear_combination ((1 / 2 : ℂ) * ∑ i : ι, X i x y) * hgeom_c
  obtain ⟨V, hV, hVmap⟩ := exists_unitary_of_same_gram
    (fun x => catalystEmbed (ι := ι) hT (a x) (((Real.sqrt (r ^ T) / Real.sqrt s : ℝ) : ℂ) • κ x))
    (fun x => catalystEmbed (ι := ι) hT (ψ x) (((Real.sqrt s)⁻¹ : ℝ) • κ x))
    hgram_V
  let WQ : Fin (T + 1) → Matrix (Option ι × α) (Option ι × α) ℂ := fun k =>
    if k.1 = T then V * W k else W k
  have hWQ_unit : ∀ k, WQ k ∈ Matrix.unitaryGroup (Option ι × α) ℂ := fun k => by
    dsimp [WQ]
    split_ifs
    · exact Submonoid.mul_mem _ hV (hW_unit k)
    · exact hW_unit k
  have hexec_WQ_lt : ∀ (x : Dom) (t : ℕ) (ht : t < T),
      QueryAlgorithm.execOn inp WQ x t (le_of_lt ht) =
        QueryAlgorithm.execOn inp W x t (le_of_lt ht) := fun x => by
    intro t
    induction t with
    | zero => intro ht; simp [QueryAlgorithm.execOn_zero, WQ,
      Nat.ne_of_lt ht]
    | succ k ih =>
      intro ht
      simp only [QueryAlgorithm.execOn_succ, WQ, Nat.ne_of_lt ht,
        ↓reduceIte]
      rw [ih (Nat.lt_of_succ_lt ht)]
  have hexec_WQ_T : ∀ x : Dom, QueryAlgorithm.execOn inp WQ x T le_rfl =
      V * QueryAlgorithm.execOn inp W x T le_rfl := fun x => by
    cases T with
    | zero => omega
    | succ T' =>
      simp only [QueryAlgorithm.execOn_succ, WQ, ↓reduceIte]
      rw [hexec_WQ_lt x T' (Nat.lt_succ_self T')]
      simp only [Matrix.mul_assoc]
  let UQ : Dom → Matrix (Option ι × α) (Option ι × α) ℂ := fun x =>
    QueryAlgorithm.execOn inp WQ x T le_rfl
  have hUQ_unit : ∀ x : Dom, UQ x ∈ Matrix.unitaryGroup (Option ι × α) ℂ := fun x => by
    have hrec : ∀ (t : ℕ) (ht : t ≤ T),
        QueryAlgorithm.execOn inp WQ x t ht ∈ Matrix.unitaryGroup (Option ι × α) ℂ := by
      intro t
      induction t with
      | zero => intro _; exact hWQ_unit 0
      | succ k ih =>
        intro ht
        simp only [QueryAlgorithm.execOn_succ]
        exact Submonoid.mul_mem _
          (Submonoid.mul_mem _ (hWQ_unit _) (coherentOracleOn_mem_unitaryGroup inp x))
          (ih (Nat.le_of_succ_le ht))
    exact hrec T le_rfl
  have hUQ_cat : ∀ x : Dom,
      applyMat (UQ x) (catalystEmbed (ι := ι) hT (φ x) (((Real.sqrt s)⁻¹ : ℝ) • κ x)) =
        catalystEmbed (ι := ι) hT (ψ x) (((Real.sqrt s)⁻¹ : ℝ) • κ x) := fun x => by
    simp only [UQ, hexec_WQ_T x, applyMat_mul]
    exact (congrArg (applyMat V) (hW_map x)).trans (hVmap x)
  -- Step 5: Forget the catalyst and run UQ on φ_x ⊕ 0
  let φ0 : Dom → EuclideanSpace ℂ (Option ι × α) := fun x =>
    catalystEmbed (ι := ι) hT (φ x) 0
  let ψ0 : Dom → EuclideanSpace ℂ (Option ι × α) := fun x =>
    catalystEmbed (ι := ι) hT (ψ x) 0
  let ψ' : Dom → EuclideanSpace ℂ (Option ι × α) := fun x =>
    applyMat (UQ x) (φ0 x)
  let Ψ' : Matrix Dom Dom ℂ := Matrix.of fun x y => inner ℂ (ψ' x) (ψ' y)
  have hΨ'_gram : IsGramMatrix Ψ' := by
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext x y; simp [Ψ', conjTranspose_apply, inner_conj_symm], fun z => ?_⟩
      have hsum : star z ⬝ᵥ (Ψ' *ᵥ z) =
          inner ℂ (∑ x : Dom, z x • ψ' x) (∑ y : Dom, z y • ψ' y) := by
        simp only [dotProduct, Matrix.mulVec, Ψ', Matrix.of_apply, Pi.star_apply,
          sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        simp only [starRingEnd_apply]; ring
      rw [hsum, Complex.nonneg_iff]
      refine ⟨?_, (inner_self_im (𝕜 := ℂ) _).symm⟩
      have hre := inner_self_eq_norm_sq (𝕜 := ℂ) (∑ x : Dom, z x • ψ' x)
      change 0 ≤ RCLike.re (inner ℂ _ _); rw [hre]; positivity
    · simp only [Ψ', Matrix.of_apply, ψ', inner_applyMat_unitary (hUQ_unit x), φ0]
      rw [inner_catalystEmbed, inner_zero_right, add_zero, hφ, hΦ.2 x]
  -- Show CanConvert inp Φ Ψ' T via QueryAlgorithm.ofEquiv
  have hcard_pos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨none⟩
  let d : ℕ := Fintype.card α - 1
  have hd_eq : Fintype.card α = d + 1 := (Nat.sub_add_cancel hcard_pos).symm
  let eα : α ≃ Fin (d + 1) := Fintype.equivFinOfCardEq hd_eq
  let alg : QueryAlgorithm inp T d := QueryAlgorithm.ofEquiv eα WQ hWQ_unit
  let σe : Option ι × Fin (d + 1) ≃ Option ι × α := Equiv.prodCongr (Equiv.refl _) eα.symm
  let φ_alg : Dom → EuclideanSpace ℂ (Option ι × Fin (d + 1)) := fun x =>
    (EuclideanSpace.equiv _ ℂ).symm fun p => (φ0 x : Option ι × α → ℂ) (σe p)
  have hConv : CanConvert inp Φ Ψ' T := by
    refine ⟨d, alg, φ_alg, fun x y => ?_, fun x y => ?_⟩
    · rw [inner_eq_star_dotProduct_left]
      have h1 : inner ℂ (φ0 x) (φ0 y) = Φ x y := by
        dsimp [φ0]
        rw [inner_catalystEmbed, inner_zero_right, add_zero, hφ]
      rw [← h1, inner_eq_star_dotProduct_left]
      simpa [dotProduct, Pi.star_apply, φ_alg] using
        Equiv.sum_comp σe (fun q => star ((φ0 x : Option ι × α → ℂ) q) *
          (φ0 y : Option ι × α → ℂ) q)
    · have hact : ∀ z : Dom, ∀ p : Option ι × Fin (d + 1),
          (applyMat (alg.totalUnitary z) (φ_alg z) : Option ι × Fin (d + 1) → ℂ) p =
            (ψ' z : Option ι × α → ℂ) (σe p) := fun z p => by
        change (alg.totalUnitary z *ᵥ (φ_alg z : Option ι × Fin (d + 1) → ℂ)) p =
          (UQ z *ᵥ (φ0 z : Option ι × α → ℂ)) (σe p)
        have htot : alg.totalUnitary z = (UQ z).submatrix σe σe :=
          QueryAlgorithm.execUpTo_ofEquiv eα WQ hWQ_unit z T le_rfl
        rw [htot, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
        simpa [Matrix.submatrix_apply, φ_alg] using
          Equiv.sum_comp σe (fun q => UQ z (σe p) q * (φ0 z : Option ι × α → ℂ) q)
      simp only [Ψ', Matrix.of_apply]
      rw [inner_eq_star_dotProduct_left, inner_eq_star_dotProduct_left]
      simp only [dotProduct, Pi.star_apply, hact]
      exact Equiv.sum_comp σe (fun q => star ((ψ' x : Option ι × α → ℂ) q) *
        (ψ' y : Option ι × α → ℂ) q)
  -- Step 6: Fidelity lower bound for arbitrary W ⪰ 0 with Tr(W ⊙ |μ⟩⟨μ|) = 1
  have hεT_eq : εT = 2 * ∑ x : Dom, μ x * ‖(((Real.sqrt s)⁻¹ : ℝ) • κ x)‖ ^ 2 := by
    have hnorm_k : ∀ x : Dom, ‖(((Real.sqrt s)⁻¹ : ℝ) • κ x)‖ ^ 2 =
        (1 / (2 * s)) * ∑ i : ι, (X i x x).re := fun x => by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
        Real.sq_sqrt (le_of_lt hs_pos)]
      have hkn : ‖κ x‖ ^ 2 = (1 / 2) * ∑ i : ι, (X i x x).re := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hκ_inner x x]
        change (((1 / 2 : ℝ) : ℂ) * ∑ i : ι, X i x x).re = _
        simp [Complex.re_sum]
      rw [hkn]; ring
    simp_rw [hnorm_k]
    have htr : (∑ i : ι, ((X i ⊙ distProj μ).trace).re) =
        ∑ x : Dom, μ x * ∑ i : ι, (X i x x).re := by
      simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [distProj_diag_of_nonneg' (hμ.1 x)]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    simp only [εT, htr]
    have hs0 : s ≠ 0 := ne_of_gt hs_pos
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    field_simp [hs0]
  let κ0 : Dom → EuclideanSpace ℂ (Option ι × α) := fun x =>
    catalystEmbed (ι := ι) hT 0 (((Real.sqrt s)⁻¹ : ℝ) • κ x)
  have hcat_add : ∀ x : Dom,
      catalystEmbed (ι := ι) hT (φ x) (((Real.sqrt s)⁻¹ : ℝ) • κ x) = φ0 x + κ0 x := fun x => by
    apply (EuclideanSpace.equiv (Option ι × α) ℂ).injective
    ext p
    rcases p with ⟨i₁, a₁⟩
    cases a₁ with
    | none => cases i₁ <;> simp [catalystEmbed, φ0, κ0]
    | some b₁ =>
      cases b₁ with
      | inl _ => cases i₁ <;> simp [catalystEmbed, φ0, κ0]
      | inr _ => cases i₁ <;> simp [catalystEmbed, φ0, κ0]
  have hcat_add_ψ : ∀ x : Dom,
      catalystEmbed (ι := ι) hT (ψ x) (((Real.sqrt s)⁻¹ : ℝ) • κ x) = ψ0 x + κ0 x := fun x => by
    apply (EuclideanSpace.equiv (Option ι × α) ℂ).injective
    ext p
    rcases p with ⟨i₁, a₁⟩
    cases a₁ with
    | none => cases i₁ <;> simp [catalystEmbed, ψ0, κ0]
    | some b₁ =>
      cases b₁ with
      | inl _ => cases i₁ <;> simp [catalystEmbed, ψ0, κ0]
      | inr _ => cases i₁ <;> simp [catalystEmbed, ψ0, κ0]
  have hdiff_x : ∀ x : Dom, ψ' x - ψ0 x = κ0 x - applyMat (UQ x) (κ0 x) := fun x => by
    have h1 : applyMat (UQ x) (φ0 x) + applyMat (UQ x) (κ0 x) = ψ0 x + κ0 x := by
      have hlin : applyMat (UQ x) (φ0 x + κ0 x) =
          applyMat (UQ x) (φ0 x) + applyMat (UQ x) (κ0 x) := by
        apply (EuclideanSpace.equiv _ ℂ).injective; ext p
        change (UQ x *ᵥ ((φ0 x : Option ι × α → ℂ) + (κ0 x : Option ι × α → ℂ))) p = _
        simp [Matrix.mulVec_add, applyMat_apply]
      rw [← hlin, ← hcat_add x, hUQ_cat x, hcat_add_ψ x]
    change applyMat (UQ x) (φ0 x) - ψ0 x = κ0 x - applyMat (UQ x) (κ0 x)
    calc applyMat (UQ x) (φ0 x) - ψ0 x
        = (applyMat (UQ x) (φ0 x) + applyMat (UQ x) (κ0 x)) - ψ0 x -
            applyMat (UQ x) (κ0 x) := by abel
      _ = (ψ0 x + κ0 x) - ψ0 x - applyMat (UQ x) (κ0 x) := by rw [h1]
      _ = κ0 x - applyMat (UQ x) (κ0 x) := by abel
  have hmain_W : ∀ W : Matrix Dom Dom ℂ, W.PosSemidef → (W ⊙ distProj μ).trace = 1 →
      let αw := rootFidelity (Ψ ⊙ distProj μ) (W ⊙ distProj μ)
      (1 - εT) * αw - Real.sqrt (εT * (1 - αw)) ≤
        rootFidelity (Ψ' ⊙ distProj μ) (W ⊙ distProj μ) := fun W hWpsd hWtr =>
    catalyst_fidelity_bound hT hμ hΨ hΨ'_gram ψ hψ ψ' (fun x y => rfl) UQ hUQ_unit
      (fun x => (((Real.sqrt s)⁻¹ : ℝ) • κ x)) hdiff_x hεT_eq W hWpsd hWtr
  have hΨtr : (Ψ ⊙ distProj μ).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, hΨ.2, one_mul]
    have hsum : (∑ x : Dom, distProj μ x x) = ((∑ x : Dom, μ x : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun x _ => distProj_diag_of_nonneg' (hμ.1 x)
    rw [hsum, hμ.2, Complex.ofReal_one]
  have hA_psd : (Ψ ⊙ distProj μ).PosSemidef := hΨ.1.hadamard (distProj_posSemidef μ)
  have hF_self : rootFidelity (Ψ ⊙ distProj μ) (Ψ ⊙ distProj μ) = 1 := by
    change (CFC.sqrt (Ψ ⊙ distProj μ) * CFC.sqrt (Ψ ⊙ distProj μ)).traceNorm = 1
    rw [CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr hA_psd),
      PosSemidef.traceNorm_eq_trace_re hA_psd, hΨtr, Complex.one_re]
  have hfirst : 1 - εT ≤ rootFidelity (Ψ' ⊙ distProj μ) (Ψ ⊙ distProj μ) := by
    have h := hmain_W Ψ hΨ.1 hΨtr
    simp only [hF_self, mul_one, sub_self, mul_zero, Real.sqrt_zero, sub_zero] at h
    exact h
  exact ⟨Ψ', hΨ'_gram, hConv, hfirst, hmain_W⟩

end StateConversion

end Papers.arxiv_2610_06835
