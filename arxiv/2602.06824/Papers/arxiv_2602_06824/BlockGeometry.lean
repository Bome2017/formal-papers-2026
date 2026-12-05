/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Mohamad Fakhouri, "RanSOM:
   Second-Order Momentum with Randomized Scaling for Constrained and Unconstrained
   Optimization", arXiv:2602.06824 (v3), https://arxiv.org/abs/2602.06824v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06824.Smoothness

/-!
# Per-Block Product Geometry, Block-by-Block LMOs, and Norm Compatibility

Formalizes per-block parameter geometry on the $L^2$ product Hilbert space `PiLp 2 B` equipped
with the block maximum seminorm `‖u‖ = max_l ‖u_l‖_{(l)}`, block-by-block linear minimization
oracles (LMOs) over the product ball `{v : ∀ l, N l (v l) ≤ ρ}`, the additive dual norm
`‖g‖_* = ∑ l, dualNorm (N l) (g l)`, and the norm compatibility constant
`κ = Real.sqrt (Fintype.card ι) * sup_l κ_l`. Also proves a concrete non-vacuous mixed-geometry
instance combining Euclidean $\ell_2$ (`normSeminorm`, `l2BallLmo`) and $\ell_\infty$
(`linfSeminorm`, `linfBallLmo`) blocks.

All results are proved under standard Lean axioms.

## Main declarations

- `blockMaxSeminorm`, `blockMaxSeminorm_apply`, `apply_le_blockMaxSeminorm`,
  `blockMaxSeminorm_le_iff`, `blockMaxSeminorm_eq_zero_iff`
- `blockBallLmo`, `blockBallLmo_def`, `blockBallLmo_apply`
- `bddAbove_blockMaxDualSet`, `dualNorm_blockMaxSeminorm`
- `isBallLmo_blockBallLmo`, `isBallLmo_blockBallLmo_of_normCompatibility`,
  `hasNormCompatibility_blockMaxSeminorm`
- `mixedBlock_hasNormCompatibility_and_lmo`

## Source correspondence

Formalizes the per-block parameter norm, product ball, and block-by-block LMO discussion in
Section 3.3 (`preprint.tex`, line 196) and the per-block norm-compatibility constant
`κ = √L max_l κ_l` in Section 4.1 (`preprint.tex`, line 287) of
`preprint.tex` (`arXiv:2602.06824v3`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_06824

open scoped BigOperators RealInnerProductSpace

/-! ### Per-block maximum seminorm and block-by-block LMO -/

section BlockGeometry

variable {ι : Type*} [Fintype ι] [Nonempty ι] {B : ι → Type*}
  [∀ l, NormedAddCommGroup (B l)] [∀ l, InnerProductSpace ℝ (B l)]

/-- Per-block maximum seminorm `x ↦ max_l N l (x l)` on the `L²` product Hilbert space
`PiLp 2 B`. -/
def blockMaxSeminorm (N : ∀ l, Seminorm ℝ (B l)) : Seminorm ℝ (PiLp 2 B) where
  toFun x := Finset.univ.sup' Finset.univ_nonempty fun l ↦ N l (x l)
  map_zero' := by
    simp only [PiLp.zero_apply, map_zero, Finset.sup'_const]
  add_le' x y := Finset.sup'_le _ _ fun l hl ↦
    (map_add_le_add (N l) (x l) (y l)).trans
      (add_le_add (Finset.le_sup' (fun j ↦ N j (x j)) hl)
        (Finset.le_sup' (fun j ↦ N j (y j)) hl))
  neg' x := by
    simp only [PiLp.neg_apply, map_neg_eq_map]
  smul' c x := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun l hl ↦ ?_
      rw [PiLp.smul_apply, map_smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ N j (x j)) hl) (norm_nonneg c)
    · obtain ⟨l, hl, hl_eq⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ N j (x j))
      rw [hl_eq]
      calc
        ‖c‖ * N l (x l) = N l ((c • x) l) := by
          simp only [PiLp.smul_apply, map_smul_eq_mul]
        _ ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ N j ((c • x) j) :=
          Finset.le_sup' (fun j ↦ N j ((c • x) j)) hl

/-- Evaluation of `blockMaxSeminorm N` as `Finset.univ.sup'`. -/
@[simp]
theorem blockMaxSeminorm_apply (N : ∀ l, Seminorm ℝ (B l)) (x : PiLp 2 B) :
    blockMaxSeminorm N x = Finset.univ.sup' Finset.univ_nonempty fun l ↦ N l (x l) := by
  rfl

/-- Each block seminorm is bounded above by `blockMaxSeminorm`. -/
theorem apply_le_blockMaxSeminorm (N : ∀ l, Seminorm ℝ (B l)) (x : PiLp 2 B) (l : ι) :
    N l (x l) ≤ blockMaxSeminorm N x :=
  Finset.le_sup' (fun j ↦ N j (x j)) (Finset.mem_univ l)

/-- Product-ball characterization of `blockMaxSeminorm`: `‖x‖ ≤ r ↔ ∀ l, ‖x_l‖_{(l)} ≤ r`. -/
theorem blockMaxSeminorm_le_iff (N : ∀ l, Seminorm ℝ (B l)) (x : PiLp 2 B) (r : ℝ) :
    blockMaxSeminorm N x ≤ r ↔ ∀ l : ι, N l (x l) ≤ r := by
  rw [blockMaxSeminorm_apply, Finset.sup'_le_iff]
  simp

/-- Non-degeneracy of `blockMaxSeminorm` when every block seminorm is non-degenerate. -/
theorem blockMaxSeminorm_eq_zero_iff (N : ∀ l, Seminorm ℝ (B l))
    (hN : ∀ l z, N l z = 0 → z = 0) (x : PiLp 2 B) :
    blockMaxSeminorm N x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hle : ∀ l : ι, N l (x l) ≤ 0 := (blockMaxSeminorm_le_iff N x 0).mp hx.le
    ext l
    rw [PiLp.zero_apply]
    exact hN l (x l) (le_antisymm (hle l) (apply_nonneg (N l) (x l)))
  · intro hx
    subst hx
    exact map_zero (blockMaxSeminorm N)

end BlockGeometry

section BlockLmo

/-- Block-by-block LMO on `PiLp 2 B` applying each block's oracle `lmo l ρ (m l)`. -/
def blockBallLmo {ι : Type*} {B : ι → Type*} (lmo : ∀ l, ℝ → B l → B l)
    (ρ : ℝ) (m : PiLp 2 B) : PiLp 2 B :=
  WithLp.toLp 2 fun l ↦ lmo l ρ (m l)

/-- Definitional unfolding of `blockBallLmo`. -/
theorem blockBallLmo_def {ι : Type*} {B : ι → Type*} (lmo : ∀ l, ℝ → B l → B l)
    (ρ : ℝ) (m : PiLp 2 B) :
    blockBallLmo lmo ρ m = WithLp.toLp 2 fun l ↦ lmo l ρ (m l) := by
  rfl

/-- Blockwise evaluation of `blockBallLmo`. -/
@[simp]
theorem blockBallLmo_apply {ι : Type*} {B : ι → Type*} (lmo : ∀ l, ℝ → B l → B l)
    (ρ : ℝ) (m : PiLp 2 B) (l : ι) :
    (blockBallLmo lmo ρ m) l = lmo l ρ (m l) := by
  rfl

end BlockLmo

/-! ### Dual norm, block LMO optimality, and norm compatibility -/

section DualAndCompatibility

variable {ι : Type*} [Fintype ι] [Nonempty ι] {B : ι → Type*}
  [∀ l, NormedAddCommGroup (B l)] [∀ l, InnerProductSpace ℝ (B l)]

/-- Boundedness above of the dual-norm defining set for `blockMaxSeminorm N` from per-block
boundedness. -/
theorem bddAbove_blockMaxDualSet (N : ∀ l, Seminorm ℝ (B l)) (g : PiLp 2 B)
    (hbdd : ∀ l : ι, BddAbove {r : ℝ | ∃ x : B l, N l x ≤ 1 ∧ r = inner ℝ (g l) x}) :
    BddAbove {r : ℝ | ∃ x : PiLp 2 B, blockMaxSeminorm N x ≤ 1 ∧ r = inner ℝ g x} := by
  refine ⟨∑ l : ι, dualNorm (N l) (g l), ?_⟩
  rintro r ⟨x, hx, rfl⟩
  rw [PiLp.inner_apply]
  have hx' : ∀ l : ι, N l (x l) ≤ 1 := (blockMaxSeminorm_le_iff N x 1).mp hx
  exact Finset.sum_le_sum fun l _ ↦ le_csSup (hbdd l) ⟨x l, hx' l, rfl⟩

/-- The dual norm of `blockMaxSeminorm N` on `PiLp 2 B` is the sum `∑ l, dualNorm (N l) (g l)`
of the block dual norms. -/
theorem dualNorm_blockMaxSeminorm (N : ∀ l, Seminorm ℝ (B l)) (g : PiLp 2 B)
    (hbdd : ∀ l : ι, BddAbove {r : ℝ | ∃ x : B l, N l x ≤ 1 ∧ r = inner ℝ (g l) x}) :
    dualNorm (blockMaxSeminorm N) g = ∑ l : ι, dualNorm (N l) (g l) := by
  refine le_antisymm (dualNorm_le_of_forall fun x hx ↦ ?_) ?_
  · rw [PiLp.inner_apply]
    have hx' : ∀ l : ι, N l (x l) ≤ 1 := (blockMaxSeminorm_le_iff N x 1).mp hx
    exact Finset.sum_le_sum fun l _ ↦ le_csSup (hbdd l) ⟨x l, hx' l, rfl⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    let δ : ℝ := ε / Fintype.card ι
    have hδ : 0 < δ := div_pos hε hcard_pos
    have h_ex : ∀ l : ι,
        ∃ y : B l, N l y ≤ 1 ∧ dualNorm (N l) (g l) - δ < inner ℝ (g l) y := by
      intro l
      obtain ⟨r, ⟨y, hy, rfl⟩, hr⟩ :=
        exists_lt_of_lt_csSup (nonempty_dualNormSet (N l) (g l)) (sub_lt_self _ hδ)
      exact ⟨y, hy, hr⟩
    choose x_fn hx_norm hx_inner using h_ex
    let x : PiLp 2 B := WithLp.toLp 2 x_fn
    have hx_block : blockMaxSeminorm N x ≤ 1 :=
      (blockMaxSeminorm_le_iff N x 1).mpr fun l ↦ hx_norm l
    have hsup : inner ℝ g x ≤ dualNorm (blockMaxSeminorm N) g :=
      le_csSup (bddAbove_blockMaxDualSet N g hbdd) ⟨x, hx_block, rfl⟩
    have hsum_lt : (∑ l : ι, (dualNorm (N l) (g l) - δ)) < inner ℝ g x := by
      rw [PiLp.inner_apply]
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun l _ ↦ hx_inner l
    have hsum_eq : (∑ l : ι, (dualNorm (N l) (g l) - δ)) =
        (∑ l : ι, dualNorm (N l) (g l)) - ε := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [δ]
      rw [mul_div_cancel₀ ε hcard_pos.ne']
    linarith

/-- Block-by-block LMO optimality: if `lmo l ρ (m l)` solves the `N l`-ball LMO for every
block `l`, then `blockBallLmo lmo ρ m` solves the `blockMaxSeminorm N`-ball LMO. -/
theorem isBallLmo_blockBallLmo (N : ∀ l, Seminorm ℝ (B l)) (lmo : ∀ l, ℝ → B l → B l)
    {ρ : ℝ} (m : PiLp 2 B)
    (hbdd : ∀ l : ι, BddAbove {r : ℝ | ∃ x : B l, N l x ≤ 1 ∧ r = inner ℝ (m l) x})
    (hlmo : ∀ l : ι, IsBallLmo (N l) ρ (m l) (lmo l ρ (m l))) :
    IsBallLmo (blockMaxSeminorm N) ρ m (blockBallLmo lmo ρ m) := by
  refine ⟨?_, ?_⟩
  · exact (blockMaxSeminorm_le_iff N (blockBallLmo lmo ρ m) ρ).mpr fun l ↦ (hlmo l).1
  · rw [PiLp.inner_apply, dualNorm_blockMaxSeminorm N m hbdd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [blockBallLmo_apply]
    exact (hlmo l).2

/-- Block-by-block LMO optimality assuming per-block norm compatibility. -/
theorem isBallLmo_blockBallLmo_of_normCompatibility (N : ∀ l, Seminorm ℝ (B l)) {κ : ι → ℝ}
    (hκ : ∀ l : ι, HasNormCompatibility (N l) (κ l)) (lmo : ∀ l, ℝ → B l → B l)
    {ρ : ℝ} (m : PiLp 2 B) (hlmo : ∀ l : ι, IsBallLmo (N l) ρ (m l) (lmo l ρ (m l))) :
    IsBallLmo (blockMaxSeminorm N) ρ m (blockBallLmo lmo ρ m) :=
  isBallLmo_blockBallLmo N lmo m (fun l ↦ (hκ l).bddAbove (m l)) hlmo

/-- Norm compatibility for `blockMaxSeminorm N` on `PiLp 2 B` with constant
`κ = Real.sqrt (Fintype.card ι) * Finset.univ.sup' Finset.univ_nonempty κ_l`. -/
theorem hasNormCompatibility_blockMaxSeminorm (N : ∀ l, Seminorm ℝ (B l)) {κ : ι → ℝ}
    (hκ : ∀ l : ι, HasNormCompatibility (N l) (κ l)) :
    HasNormCompatibility (blockMaxSeminorm N)
      (Real.sqrt (Fintype.card ι) * Finset.univ.sup' Finset.univ_nonempty κ) := by
  let κMax : ℝ := Finset.univ.sup' Finset.univ_nonempty κ
  have hκMax_ge : ∀ l : ι, κ l ≤ κMax := fun l ↦ Finset.le_sup' κ (Finset.mem_univ l)
  have hκMax_one : 1 ≤ κMax :=
    (hκ (Classical.arbitrary ι)).one_le.trans (hκMax_ge (Classical.arbitrary ι))
  have hκMax_nonneg : 0 ≤ κMax := zero_le_one.trans hκMax_one
  have hsqrt_one : 1 ≤ Real.sqrt (Fintype.card ι) := by
    have hcard : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
    simpa using Real.sqrt_le_sqrt hcard
  refine ⟨?_, fun g ↦ bddAbove_blockMaxDualSet N g fun l ↦ (hκ l).bddAbove (g l),
    fun u ↦ ?_, fun x ↦ ?_⟩
  · simpa using mul_le_mul hsqrt_one hκMax_one zero_le_one (Real.sqrt_nonneg _)
  · rw [dualNorm_blockMaxSeminorm N u fun l ↦ (hκ l).bddAbove (u l)]
    have hsum1 : ∑ l : ι, dualNorm (N l) (u l) ≤ κMax * ∑ l : ι, ‖u l‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      exact ((hκ l).dualNorm_le (u l)).trans
        (mul_le_mul_of_nonneg_right (hκMax_ge l) (norm_nonneg (u l)))
    let ones : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ : ι ↦ (1 : ℝ)
    let norms : EuclideanSpace ℝ ι := WithLp.toLp 2 fun l : ι ↦ ‖u l‖
    have hinner : ∑ l : ι, ‖u l‖ = inner ℝ ones norms := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [ones, norms]
    have hones : ‖ones‖ = Real.sqrt (Fintype.card ι) := by
      rw [EuclideanSpace.norm_eq]
      simp [ones]
    have hnorms : ‖norms‖ = ‖u‖ := by
      rw [EuclideanSpace.norm_eq, PiLp.norm_eq_of_L2]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun l _ ↦ ?_)
      simp [norms]
    have hcs : ∑ l : ι, ‖u l‖ ≤ Real.sqrt (Fintype.card ι) * ‖u‖ := by
      rw [hinner, ← hones, ← hnorms]
      exact real_inner_le_norm ones norms
    calc
      ∑ l : ι, dualNorm (N l) (u l) ≤ κMax * ∑ l : ι, ‖u l‖ := hsum1
      _ ≤ κMax * (Real.sqrt (Fintype.card ι) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hcs hκMax_nonneg
      _ = Real.sqrt (Fintype.card ι) * κMax * ‖u‖ := by ring
  · rw [blockMaxSeminorm_le_iff]
    intro l
    calc
      N l (x l) ≤ κ l * ‖x l‖ := (hκ l).apply_le_mul (x l)
      _ ≤ κMax * ‖x l‖ := mul_le_mul_of_nonneg_right (hκMax_ge l) (norm_nonneg (x l))
      _ ≤ κMax * ‖x‖ := mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x l) hκMax_nonneg
      _ = 1 * κMax * ‖x‖ := by ring
      _ ≤ Real.sqrt (Fintype.card ι) * κMax * ‖x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsqrt_one hκMax_nonneg) (norm_nonneg x)

end DualAndCompatibility

/-! ### Concrete 2-block mixed-geometry instance -/

section MixedBlockInstance

private lemma finTwo_sup' (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))

/-- Non-vacuous 2-block mixed-geometry witness combining a `2`-dimensional $\ell_2$ block
(`normSeminorm`, `l2BallLmo`) and a `3`-dimensional $\ell_\infty$ block (`linfSeminorm 3`,
`linfBallLmo`): establishes non-degeneracy, norm compatibility with `κ = √2 * √3`, blockwise
LMO optimality for every `0 ≤ ρ`, and explicit evaluation at a nonzero product vector. -/
theorem mixedBlock_hasNormCompatibility_and_lmo :
    let B : Fin 2 → Type := fun i ↦ EuclideanSpace ℝ (Fin (if i = 0 then 2 else 3))
    let N : ∀ i : Fin 2, Seminorm ℝ (B i) :=
      Fin.cases (motive := fun i : Fin 2 ↦ Seminorm ℝ (B i))
        (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ linfSeminorm 3)
    let lmo : ∀ i : Fin 2, ℝ → B i → B i :=
      Fin.cases (motive := fun i : Fin 2 ↦ ℝ → B i → B i)
        (fun ρ x ↦ l2BallLmo ρ x) (fun _ ρ x ↦ linfBallLmo ρ x)
    let m₀ : PiLp 2 B :=
      WithLp.toLp 2 (Fin.cases (motive := B)
        (WithLp.toLp 2 ![1, 0]) (fun _ ↦ WithLp.toLp 2 ![1, -2, 3]))
    m₀ ≠ 0 ∧
      (∀ x : PiLp 2 B, blockMaxSeminorm N x = 0 ↔ x = 0) ∧
      HasNormCompatibility (blockMaxSeminorm N) (Real.sqrt 2 * Real.sqrt 3) ∧
      (∀ {ρ : ℝ}, 0 ≤ ρ → ∀ m : PiLp 2 B,
        IsBallLmo (blockMaxSeminorm N) ρ m (blockBallLmo lmo ρ m)) ∧
      blockMaxSeminorm N m₀ = 3 ∧
      dualNorm (blockMaxSeminorm N) m₀ = 7 := by
  intro B N lmo m₀
  have hm₀_ne : m₀ ≠ 0 := by
    intro hzero
    have h0 : (m₀ 0).ofLp 0 = ((0 : PiLp 2 B) 0).ofLp 0 :=
      congr_arg (fun z : PiLp 2 B ↦ (z 0).ofLp 0) hzero
    change (1 : ℝ) = 0 at h0
    exact one_ne_zero h0
  have hN_zero : ∀ i (z : B i), N i z = 0 → z = 0 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · intro z hz
      exact norm_eq_zero.mp hz
    · intro z hz
      exact (linfSeminorm_eq_zero_iff 3 z).mp hz
  let κ : Fin 2 → ℝ := Fin.cases 1 (fun _ ↦ Real.sqrt 3)
  have hκ : ∀ i : Fin 2, HasNormCompatibility (N i) (κ i) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact hasNormCompatibility_normSeminorm
    · exact hasNormCompatibility_linfSeminorm (by omega : 1 ≤ 3)
  have hκ_sup : Finset.univ.sup' Finset.univ_nonempty κ = Real.sqrt 3 := by
    have h13 : (1 : ℝ) ≤ Real.sqrt 3 := by simp
    rw [finTwo_sup']
    change max (1 : ℝ) (Real.sqrt 3) = Real.sqrt 3
    exact max_eq_right h13
  have hcompat : HasNormCompatibility (blockMaxSeminorm N) (Real.sqrt 2 * Real.sqrt 3) := by
    have h := hasNormCompatibility_blockMaxSeminorm N hκ
    simpa [Fintype.card_fin, hκ_sup] using h
  have hlmo : ∀ {ρ : ℝ}, 0 ≤ ρ → ∀ m : PiLp 2 B,
      IsBallLmo (blockMaxSeminorm N) ρ m (blockBallLmo lmo ρ m) := by
    intro ρ hρ m
    refine isBallLmo_blockBallLmo N lmo m (fun l ↦ (hκ l).bddAbove (m l)) ?_
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact isBallLmo_l2BallLmo hρ (m 0)
    · exact isBallLmo_linfBallLmo hρ (m 1)
  have hmax : blockMaxSeminorm N m₀ = 3 := by
    rw [blockMaxSeminorm_apply, finTwo_sup']
    have h0 : N 0 (m₀ 0) = 1 := by
      change ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      norm_num
    have h1 : N 1 (m₀ 1) = 3 := by
      change linfSeminorm 3 (WithLp.toLp 2 ![1, -2, 3]) = 3
      rw [linfSeminorm_apply]
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i
        fin_cases i <;> norm_num
      · have h2 := norm_le_pi_norm (![1, -2, 3] : Fin 3 → ℝ) 2
        norm_num at h2
        exact h2
    rw [h0, h1]
    norm_num
  have hdual : dualNorm (blockMaxSeminorm N) m₀ = 7 := by
    rw [dualNorm_blockMaxSeminorm N m₀ fun l ↦ (hκ l).bddAbove (m₀ l), Fin.sum_univ_two]
    have h0 : dualNorm (N 0) (m₀ 0) = 1 := by
      change dualNorm (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) (WithLp.toLp 2 ![1, 0]) = 1
      rw [dualNorm_normSeminorm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      norm_num
    have h1 : dualNorm (N 1) (m₀ 1) = 6 := by
      change dualNorm (linfSeminorm 3) (WithLp.toLp 2 ![1, -2, 3]) = 6
      rw [dualNorm_linfSeminorm, Fin.sum_univ_three]
      norm_num
    rw [h0, h1]
    norm_num
  exact ⟨hm₀_ne, fun x ↦ blockMaxSeminorm_eq_zero_iff N hN_zero x, hcompat, hlmo, hmax, hdual⟩

end MixedBlockInstance

end Papers.arxiv_2602_06824
