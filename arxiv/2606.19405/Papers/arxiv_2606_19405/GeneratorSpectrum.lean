module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augustine Okolie, Johannes Müller, Eno
   Akarawakc, Isaac Ajiboye, "Multi-type branching inference on contact trees with application
   to COVID-19", arXiv:2606.19405 (v1), https://arxiv.org/abs/2606.19405v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MetzlerPerron
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Papers.arxiv_2606_19405.Model

/-!
# Generator Matrix, Irreducibility, and Exact Spectral Gap

This module formalizes the joint-type linear ODE generator `A` and its exact spectral gap from
Proposition `prop:spectral-gap-random` and `eq:stationary_distribution_ode_random` of
`arXiv:2606.19405v1` under standard Lean axioms:

1. `SupportedType W`, `ActiveType W`, `SatType W`: finite subtypes partitioning supported augmented
   character types `(i, k)` with `0 ≤ i ≤ k ≤ W.maxDeg` and `0 < W.w k`.
2. `generatorMatrix W θ`: the Metzler generator matrix `A` on `SupportedType W`, verified against
   both `Matrix.MetzlerPerron.hasDerivAt_exp_smul_mulVec` and the componentwise ODE system.
3. `activeGeneratorMatrix W θ`: restriction of `A` to `ActiveType W`, shown to be irreducible
   Metzler whenever `0 < θ.β`, with closed-form Frobenius eigenvalue
   `dominantGrowthRate W θ = (W.meanDeg - 1) * θ.β - θ.γ > -θ.γ` whenever `1 < W.meanDeg`.
4. Exact spectral gap `spectralGap W θ = θ.γ + dominantGrowthRate W θ = (W.meanDeg - 1) * θ.β > 0`,
   closed-form left Frobenius eigenvector `activeGeneratorMatrix_transpose_mulVec_susceptible`,
   real-part upper bound `μ.re ≤ r - spectralGap W θ` on non-dominant eigenvalues, and attainment
   at `μ = -θ.γ` (`exists_nondom_eigenvalue_re_eq_sub_spectralGap`).
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2606_19405

/-! ### 1. Supported, active, and saturated joint type spaces -/

/-- Supported joint augmented character types `(i, k)` with `0 ≤ i ≤ k ≤ W.maxDeg` and
`0 < W.w k`. -/
abbrev SupportedType (W : DegreeDist) : Type :=
  {c : ContactType // c.k ≤ W.maxDeg ∧ 0 < W.w c.k}

/-- Active (non-saturated) supported types `(i, k)` with `i < k`. -/
abbrev ActiveType (W : DegreeDist) : Type :=
  {c : ContactType // c.k ≤ W.maxDeg ∧ 0 < W.w c.k ∧ c.i < c.k}

/-- Saturated supported types `(k, k)` with `i = k`. -/
abbrev SatType (W : DegreeDist) : Type :=
  {c : ContactType // c.k ≤ W.maxDeg ∧ 0 < W.w c.k ∧ c.i = c.k}

/-- Coordinate projection `SupportedType W → Fin (W.maxDeg + 1) × Fin (W.maxDeg + 1)`. -/
def supportedToFinPair (W : DegreeDist) (c : SupportedType W) :
    Fin (W.maxDeg + 1) × Fin (W.maxDeg + 1) :=
  (⟨c.1.i, Nat.lt_succ_of_le (c.1.hi.trans c.2.1)⟩, ⟨c.1.k, Nat.lt_succ_of_le c.2.1⟩)

theorem supportedToFinPair_def (W : DegreeDist) (c : SupportedType W) :
    supportedToFinPair W c =
      (⟨c.1.i, Nat.lt_succ_of_le (c.1.hi.trans c.2.1)⟩, ⟨c.1.k, Nat.lt_succ_of_le c.2.1⟩) := by
  unfold supportedToFinPair; rfl

theorem supportedToFinPair_injective (W : DegreeDist) :
    Function.Injective (supportedToFinPair W) := by
  intro ⟨⟨i₁, k₁, _⟩, _⟩ ⟨⟨i₂, k₂, _⟩, _⟩ h
  have hi : i₁ = i₂ := congrArg (fun p => p.1.val) h
  have hk : k₁ = k₂ := congrArg (fun p => p.2.val) h
  subst hi hk; rfl

instance instFintypeSupportedType (W : DegreeDist) : Fintype (SupportedType W) :=
  Fintype.ofInjective (supportedToFinPair W) (supportedToFinPair_injective W)

/-- Embed an active type into `SupportedType W`. -/
def ActiveType.toSupported {W : DegreeDist} (a : ActiveType W) : SupportedType W :=
  ⟨a.1, a.2.1, a.2.2.1⟩

theorem ActiveType.toSupported_def {W : DegreeDist} (a : ActiveType W) :
    a.toSupported = ⟨a.1, a.2.1, a.2.2.1⟩ := by unfold ActiveType.toSupported; rfl

theorem ActiveType.toSupported_injective (W : DegreeDist) :
    Function.Injective (ActiveType.toSupported (W := W)) := by
  intro a₁ a₂ h; exact Subtype.ext (congrArg (fun c : SupportedType W => c.1) h)

instance instFintypeActiveType (W : DegreeDist) : Fintype (ActiveType W) :=
  Fintype.ofInjective ActiveType.toSupported (ActiveType.toSupported_injective W)

/-- Embed a saturated type into `SupportedType W`. -/
def SatType.toSupported {W : DegreeDist} (s : SatType W) : SupportedType W :=
  ⟨s.1, s.2.1, s.2.2.1⟩

theorem SatType.toSupported_def {W : DegreeDist} (s : SatType W) :
    s.toSupported = ⟨s.1, s.2.1, s.2.2.1⟩ := by unfold SatType.toSupported; rfl

theorem SatType.toSupported_injective (W : DegreeDist) :
    Function.Injective (SatType.toSupported (W := W)) := by
  intro s₁ s₂ h; exact Subtype.ext (congrArg (fun c : SupportedType W => c.1) h)

instance instFintypeSatType (W : DegreeDist) : Fintype (SatType W) :=
  Fintype.ofInjective SatType.toSupported (SatType.toSupported_injective W)

instance instNonemptySupportedType (W : DegreeDist) : Nonempty (SupportedType W) := by
  have hsum : ∑ k ∈ Finset.range (W.maxDeg + 1), W.w k ≠ 0 := by
    rw [W.w_sum_one]; exact one_ne_zero
  obtain ⟨k, hk, hwk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hwk_pos : 0 < W.w k := lt_of_le_of_ne (W.w_nonneg k) (Ne.symm hwk_ne)
  exact ⟨⟨⟨0, k, Nat.zero_le k⟩, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), hwk_pos⟩⟩

/-- Existence of a supported degree `k₀ ≥ 1` implies `Nonempty (ActiveType W)`. -/
theorem nonempty_activeType_of_exists_pos_deg {W : DegreeDist}
    (hW : ∃ k₀ ≤ W.maxDeg, 1 ≤ k₀ ∧ 0 < W.w k₀) : Nonempty (ActiveType W) := by
  obtain ⟨k₀, hk₀_le, hk₀_pos, hw₀⟩ := hW
  exact ⟨⟨⟨0, k₀, Nat.zero_le k₀⟩, hk₀_le, hw₀, hk₀_pos⟩⟩

/-! ### 2. Generator matrix `A` and linear ODE system `eq:stationary_distribution_ode_random` -/

/-- Generator matrix `A` on `SupportedType W` for the expected type-count ODE system
`eq:stationary_distribution_ode_random` (lines 479–483 of `arXiv:2606.19405v1`). -/
def generatorMatrix (W : DegreeDist) (θ : BranchingParams) :
    Matrix (SupportedType W) (SupportedType W) ℝ :=
  fun a b =>
    (if a = b then -θ.exitRate a.1.k a.1.i else 0) +
    (if a.1.i = 0 then W.w a.1.k * θ.infRate b.1.k b.1.i else 0) +
    (if a.1.k = b.1.k ∧ a.1.i = b.1.i + 1 then θ.infRate b.1.k b.1.i else 0)

theorem generatorMatrix_def (W : DegreeDist) (θ : BranchingParams) :
    generatorMatrix W θ = fun a b =>
      (if a = b then -θ.exitRate a.1.k a.1.i else 0) +
      (if a.1.i = 0 then W.w a.1.k * θ.infRate b.1.k b.1.i else 0) +
      (if a.1.k = b.1.k ∧ a.1.i = b.1.i + 1 then θ.infRate b.1.k b.1.i else 0) := by
  unfold generatorMatrix; rfl

@[simp]
theorem generatorMatrix_apply (W : DegreeDist) (θ : BranchingParams) (a b : SupportedType W) :
    generatorMatrix W θ a b =
      (if a = b then -θ.exitRate a.1.k a.1.i else 0) +
      (if a.1.i = 0 then W.w a.1.k * θ.infRate b.1.k b.1.i else 0) +
      (if a.1.k = b.1.k ∧ a.1.i = b.1.i + 1 then θ.infRate b.1.k b.1.i else 0) := by
  rw [generatorMatrix_def]

/-- `generatorMatrix W θ` is a Metzler (essentially nonnegative) matrix on `SupportedType W`. -/
theorem generatorMatrix_isMetzler (W : DegreeDist) (θ : BranchingParams) :
    (generatorMatrix W θ).IsMetzler := by
  intro a b hab
  simp only [generatorMatrix_apply, ite_eq_right_iff.mpr fun h => absurd h hab, zero_add]
  refine add_nonneg ?_ ?_
  · split_ifs
    · exact mul_nonneg (W.w_nonneg _) (θ.infRate_nonneg _ _)
    · exact le_rfl
  · split_ifs
    · exact θ.infRate_nonneg _ _
    · exact le_rfl

/-- The matrix exponential trajectory `t ↦ NormedSpace.exp (t • generatorMatrix W θ) *ᵥ n₀`
differentiates to `generatorMatrix W θ *ᵥ n(t)`. -/
theorem hasDerivAt_exp_smul_generatorMatrix (W : DegreeDist) (θ : BranchingParams)
    (n₀ : SupportedType W → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • generatorMatrix W θ) *ᵥ n₀)
      (generatorMatrix W θ *ᵥ (NormedSpace.exp (t • generatorMatrix W θ) *ᵥ n₀)) t :=
  Matrix.MetzlerPerron.hasDerivAt_exp_smul_mulVec (generatorMatrix W θ) n₀ t

/-- Componentwise action of `generatorMatrix W θ` at `i = 0` matches the first equation of
`eq:stationary_distribution_ode_random` (line 480). -/
theorem generatorMatrix_mulVec_coord_zero (W : DegreeDist) (θ : BranchingParams)
    (n : SupportedType W → ℝ) (a : SupportedType W) (ha : a.1.i = 0) :
    (generatorMatrix W θ *ᵥ n) a =
      -θ.exitRate a.1.k 0 * n a +
        W.w a.1.k * ∑ b : ActiveType W, θ.infRate b.1.k b.1.i * n b.toSupported := by
  simp only [Matrix.mulVec, dotProduct, generatorMatrix_apply, ha, ↓reduceIte,
    Nat.zero_ne_add_one, and_false, add_zero]
  have hsplit : ∑ b : SupportedType W,
      ((if a = b then -θ.exitRate a.1.k 0 else 0) + W.w a.1.k * θ.infRate b.1.k b.1.i) * n b =
      (∑ b : SupportedType W, (if a = b then -θ.exitRate a.1.k 0 else 0) * n b) +
      W.w a.1.k * ∑ b : SupportedType W, θ.infRate b.1.k b.1.i * n b := by
    simp_rw [add_mul]; rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun b _ => by ring
  rw [hsplit]
  congr 1
  · simp
  · congr 1; symm
    refine Finset.sum_of_injOn ActiveType.toSupported
      (fun _ _ _ _ h => ActiveType.toSupported_injective W h)
      (fun _ _ => Finset.mem_univ _) ?_ (fun _ _ => rfl)
    intro b _ hb_not
    have hge : b.1.k ≤ b.1.i := by
      by_contra hlt; push Not at hlt
      exact hb_not ⟨⟨b.1, b.2.1, b.2.2, hlt⟩, Finset.mem_univ _, rfl⟩
    simp [le_antisymm b.1.hi hge]

/-- Componentwise action of `generatorMatrix W θ` at `i ≥ 1` matches the second equation of
`eq:stationary_distribution_ode_random` (line 481). -/
theorem generatorMatrix_mulVec_coord_succ (W : DegreeDist) (θ : BranchingParams)
    (n : SupportedType W → ℝ) (a : SupportedType W) {i' : ℕ} (ha : a.1.i = i' + 1) :
    let aPrev : SupportedType W :=
      ⟨⟨i', a.1.k, by have := a.1.hi; omega⟩, a.2.1, a.2.2⟩
    (generatorMatrix W θ *ᵥ n) a =
      -θ.exitRate a.1.k (i' + 1) * n a + θ.infRate a.1.k i' * n aPrev := by
  intro aPrev
  simp only [Matrix.mulVec, dotProduct, generatorMatrix_apply, ha, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, ↓reduceIte, add_zero, Nat.add_right_cancel_iff]
  have hsplit : ∑ b : SupportedType W,
      ((if a = b then -θ.exitRate a.1.k (i' + 1) else 0) +
        (if a.1.k = b.1.k ∧ i' = b.1.i then θ.infRate b.1.k b.1.i else 0)) * n b =
      (∑ b : SupportedType W, (if a = b then -θ.exitRate a.1.k (i' + 1) else 0) * n b) +
      (∑ b : SupportedType W,
        (if a.1.k = b.1.k ∧ i' = b.1.i then θ.infRate b.1.k b.1.i else 0) * n b) := by
    simp_rw [add_mul]; rw [Finset.sum_add_distrib]
  rw [hsplit]; congr 1
  · simp
  · rw [Finset.sum_eq_single aPrev]
    · simp [aPrev]
    · intro b _ hb_ne
      have hcond : ¬ (a.1.k = b.1.k ∧ i' = b.1.i) := by
        rintro ⟨hk, hi⟩; apply hb_ne
        rcases b with ⟨⟨bi, bk, _⟩, _, _⟩; dsimp only at hk hi; subst hk hi; rfl
      simp [hcond]
    · intro hmem; exact absurd (Finset.mem_univ aPrev) hmem

/-! ### 3. Active submatrix `activeGeneratorMatrix` and irreducibility -/

/-- Restriction of `generatorMatrix W θ` to the active (non-saturated) types `ActiveType W`. -/
def activeGeneratorMatrix (W : DegreeDist) (θ : BranchingParams) :
    Matrix (ActiveType W) (ActiveType W) ℝ :=
  fun a b => generatorMatrix W θ a.toSupported b.toSupported

theorem activeGeneratorMatrix_def (W : DegreeDist) (θ : BranchingParams) :
    activeGeneratorMatrix W θ = fun a b => generatorMatrix W θ a.toSupported b.toSupported := by
  unfold activeGeneratorMatrix; rfl

@[simp]
theorem activeGeneratorMatrix_apply (W : DegreeDist) (θ : BranchingParams) (a b : ActiveType W) :
    activeGeneratorMatrix W θ a b = generatorMatrix W θ a.toSupported b.toSupported := by
  rw [activeGeneratorMatrix_def]

/-- `activeGeneratorMatrix W θ` is a Metzler matrix. -/
theorem activeGeneratorMatrix_isMetzler (W : DegreeDist) (θ : BranchingParams) :
    (activeGeneratorMatrix W θ).IsMetzler := by
  intro a b hab; rw [activeGeneratorMatrix_apply]
  exact generatorMatrix_isMetzler W θ a.toSupported b.toSupported
    (fun h => hab (ActiveType.toSupported_injective W h))

/-- Entries of `generatorMatrix W θ` in active rows and saturated columns vanish. -/
theorem generatorMatrix_active_row_sat_col_eq_zero (W : DegreeDist) (θ : BranchingParams)
    (a : ActiveType W) (b : SupportedType W) (hbsat : b.1.i = b.1.k) :
    generatorMatrix W θ a.toSupported b = 0 := by
  have hne : a.toSupported ≠ b := fun h => by
    have hi : a.1.i = b.1.i := congrArg (fun x : SupportedType W => x.1.i) h
    have hk : a.1.k = b.1.k := congrArg (fun x : SupportedType W => x.1.k) h
    have hlt := a.2.2.2; omega
  rw [generatorMatrix_apply, ite_eq_right_iff.mpr fun h => absurd h hne]
  simp only [ActiveType.toSupported_def, hbsat, BranchingParams.infRate_self,
    mul_zero, ite_self, add_zero]

private lemma activeShift_diag_ge_one (W : DegreeDist) (θ : BranchingParams)
    (a : ActiveType W) :
    let s := θ.exitRate W.maxDeg 0 + 1
    1 ≤ (s • (1 : Matrix (ActiveType W) (ActiveType W) ℝ) + activeGeneratorMatrix W θ) a a := by
  intro s
  have hne_succ : a.1.i ≠ a.1.i + 1 := Nat.ne_of_lt (Nat.lt_succ_self a.1.i)
  simp only [s, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    activeGeneratorMatrix_apply, generatorMatrix_apply, ↓reduceIte, ActiveType.toSupported_def,
    hne_succ, and_false, add_zero]
  have hexit : θ.exitRate a.1.k a.1.i ≤ θ.exitRate W.maxDeg 0 := by
    rw [BranchingParams.exitRate_def, BranchingParams.exitRate_def,
      BranchingParams.infRate_def, BranchingParams.infRate_def, Nat.sub_zero]
    have hsub : ((a.1.k - a.1.i : ℕ) : ℝ) ≤ (W.maxDeg : ℝ) := by
      exact_mod_cast (Nat.sub_le a.1.k a.1.i).trans a.2.1
    linarith [mul_le_mul_of_nonneg_right hsub θ.β_nonneg]
  have hbirth : 0 ≤ (if a.1.i = 0 then W.w a.1.k * θ.infRate a.1.k a.1.i else 0) := by
    split_ifs
    · exact mul_nonneg (W.w_nonneg _) (θ.infRate_nonneg _ _)
    · exact le_rfl
  linarith

private lemma activeShift_nonneg (W : DegreeDist) (θ : BranchingParams) :
    let s := θ.exitRate W.maxDeg 0 + 1
    ∀ a b : ActiveType W,
      0 ≤ (s • (1 : Matrix (ActiveType W) (ActiveType W) ℝ) + activeGeneratorMatrix W θ) a b := by
  intro s a b
  by_cases hab : a = b
  · subst hab; exact zero_le_one.trans (activeShift_diag_ge_one W θ a)
  · simp only [s, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hab, smul_zero, zero_add]
    exact activeGeneratorMatrix_isMetzler W θ a b hab

private lemma activeShift_pow_pos_of_le (W : DegreeDist) (θ : BranchingParams)
    {m N : ℕ} (hmN : m ≤ N) {x y : ActiveType W}
    (h : 0 < (((θ.exitRate W.maxDeg 0 + 1) • (1 : Matrix (ActiveType W) (ActiveType W) ℝ) +
      activeGeneratorMatrix W θ) ^ m) x y) :
    0 < (((θ.exitRate W.maxDeg 0 + 1) • (1 : Matrix (ActiveType W) (ActiveType W) ℝ) +
      activeGeneratorMatrix W θ) ^ N) x y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmN
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ', Matrix.mul_apply]
    have hnn := activeShift_nonneg W θ
    have hpow_nn : ∀ u v, 0 ≤ (((θ.exitRate W.maxDeg 0 + 1) •
        (1 : Matrix (ActiveType W) (ActiveType W) ℝ) +
        activeGeneratorMatrix W θ) ^ (m + d)) u v :=
      fun u v => Matrix.pow_apply_nonneg hnn (m + d) u v
    refine Finset.sum_pos' (fun z _ => mul_nonneg (hnn x z) (hpow_nn z y))
      ⟨x, Finset.mem_univ x,
        mul_pos (zero_lt_one.trans_le (activeShift_diag_ge_one W θ x)) (ih (Nat.le_add_right m d))⟩

private lemma activeShift_birth_pos (W : DegreeDist) (θ : BranchingParams) (hβ : 0 < θ.β)
    (a₀ b : ActiveType W) (ha₀ : a₀.1.i = 0) :
    0 < ((θ.exitRate W.maxDeg 0 + 1) • (1 : Matrix (ActiveType W) (ActiveType W) ℝ) +
      activeGeneratorMatrix W θ) a₀ b := by
  by_cases hab : a₀ = b
  · subst hab; exact zero_lt_one.trans_le (activeShift_diag_ge_one W θ a₀)
  · have hsupp_ne : a₀.toSupported ≠ b.toSupported :=
      fun h => hab (ActiveType.toSupported_injective W h)
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hab, smul_zero, zero_add,
      activeGeneratorMatrix_apply, generatorMatrix_apply,
      ite_eq_right_iff.mpr fun h => absurd h hsupp_ne]
    simp only [ActiveType.toSupported_def, ha₀, ↓reduceIte, zero_add, Nat.zero_ne_add_one,
      and_false, add_zero]
    rw [BranchingParams.infRate_def]
    exact mul_pos a₀.2.2.1 (mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt b.2.2.2)) hβ)

private lemma activeShift_aging_pow_pos (W : DegreeDist) (θ : BranchingParams) (hβ : 0 < θ.β)
    (a : ActiveType W) :
    let a₀ : ActiveType W :=
      ⟨⟨0, a.1.k, Nat.zero_le _⟩, a.2.1, a.2.2.1, lt_of_le_of_lt (Nat.zero_le _) a.2.2.2⟩
    0 < (((θ.exitRate W.maxDeg 0 + 1) • (1 : Matrix (ActiveType W) (ActiveType W) ℝ) +
      activeGeneratorMatrix W θ) ^ a.1.i) a a₀ := by
  intro a₀
  have hgen : ∀ m (hm : m ≤ a.1.i),
      let am : ActiveType W :=
        ⟨⟨m, a.1.k, hm.trans a.1.hi⟩, a.2.1, a.2.2.1, lt_of_le_of_lt hm a.2.2.2⟩
      0 < (((θ.exitRate W.maxDeg 0 + 1) • (1 : Matrix (ActiveType W) (ActiveType W) ℝ) +
        activeGeneratorMatrix W θ) ^ m) am a₀ := by
    intro m
    induction m with
    | zero =>
      intro hm am
      have ham : am = a₀ := Subtype.ext (by rcases a with ⟨⟨_, _, _⟩, _⟩; rfl)
      rw [ham, pow_zero, Matrix.one_apply_eq]; exact zero_lt_one
    | succ m ih =>
      intro hm am
      let am' : ActiveType W :=
        ⟨⟨m, a.1.k, (Nat.le_succ m).trans (hm.trans a.1.hi)⟩, a.2.1, a.2.2.1,
          lt_of_le_of_lt (Nat.le_succ m) (lt_of_le_of_lt hm a.2.2.2)⟩
      have hne : am ≠ am' := fun h => by
        have hi : am.1.i = am'.1.i := congrArg (fun x => x.1.i) h
        simp [am, am'] at hi
      have hsupp_ne : am.toSupported ≠ am'.toSupported :=
        fun h => hne (ActiveType.toSupported_injective W h)
      have hstep : 0 < ((θ.exitRate W.maxDeg 0 + 1) •
          (1 : Matrix (ActiveType W) (ActiveType W) ℝ) + activeGeneratorMatrix W θ) am am' := by
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero, zero_add,
          activeGeneratorMatrix_apply, generatorMatrix_apply,
          ite_eq_right_iff.mpr fun h => absurd h hsupp_ne]
        have hne0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
        simp only [ActiveType.toSupported_def, am, am', hne0, ↓reduceIte, and_self, zero_add]
        rw [BranchingParams.infRate_def]
        have hpos : (0 : ℝ) < ((a.1.k - m : ℕ) : ℝ) := by
          exact_mod_cast (by have := am'.2.2.2; dsimp [am'] at this; omega : 0 < a.1.k - m)
        exact mul_pos hpos hβ
      rw [pow_succ', Matrix.mul_apply]
      have hnn := activeShift_nonneg W θ
      have hpow_nn : ∀ u v, 0 ≤ (((θ.exitRate W.maxDeg 0 + 1) •
          (1 : Matrix (ActiveType W) (ActiveType W) ℝ) + activeGeneratorMatrix W θ) ^ m) u v :=
        fun u v => Matrix.pow_apply_nonneg hnn m u v
      refine Finset.sum_pos' (fun z _ => mul_nonneg (hnn am z) (hpow_nn z a₀))
        ⟨am', Finset.mem_univ am', mul_pos hstep (ih ((Nat.le_succ m).trans hm))⟩
  have hfinal := hgen a.1.i le_rfl
  have ha_eq : (⟨⟨a.1.i, a.1.k, a.1.hi⟩, a.2.1, a.2.2.1, a.2.2.2⟩ : ActiveType W) = a :=
    Subtype.ext (by rcases a with ⟨⟨_, _, _⟩, _⟩; rfl)
  rwa [ha_eq] at hfinal

/-- Whenever `0 < θ.β`, `activeGeneratorMatrix W θ` is an irreducible Metzler matrix. -/
theorem activeGeneratorMatrix_isIrreducibleMetzler {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) :
    (activeGeneratorMatrix W θ).IsIrreducibleMetzler := by
  refine ⟨activeGeneratorMatrix_isMetzler W θ, θ.exitRate W.maxDeg 0 + 1,
    W.maxDeg + 1, Nat.succ_pos _, fun a b => ?_⟩
  let B := (θ.exitRate W.maxDeg 0 + 1) • (1 : Matrix (ActiveType W) (ActiveType W) ℝ) +
    activeGeneratorMatrix W θ
  let a₀ : ActiveType W :=
    ⟨⟨0, a.1.k, Nat.zero_le _⟩, a.2.1, a.2.2.1, lt_of_le_of_lt (Nat.zero_le _) a.2.2.2⟩
  have hstep1 : 0 < B a₀ b := activeShift_birth_pos W θ hβ a₀ b rfl
  have hstep2 : 0 < (B ^ a.1.i) a a₀ := activeShift_aging_pow_pos W θ hβ a
  have hcomb : 0 < (B ^ (a.1.i + 1)) a b := by
    rw [pow_succ, Matrix.mul_apply]
    have hnn := activeShift_nonneg W θ
    have hpow_nn : ∀ u v, 0 ≤ (B ^ a.1.i) u v := fun u v => Matrix.pow_apply_nonneg hnn a.1.i u v
    refine Finset.sum_pos' (fun z _ => mul_nonneg (hpow_nn a z) (hnn z b))
      ⟨a₀, Finset.mem_univ a₀, mul_pos hstep2 hstep1⟩
  exact activeShift_pow_pos_of_le W θ (Nat.succ_le_succ (a.2.2.2.le.trans a.2.1)) hcomb

/-! ### 4. Dominant Malthusian growth rate `r` and lower bound `r > -θ.γ` -/

/-- Dominant real Malthusian growth rate `r` defined as the Frobenius eigenvalue of
`activeGeneratorMatrix W θ`. -/
def dominantGrowthRate (W : DegreeDist) (θ : BranchingParams) : ℝ :=
  (activeGeneratorMatrix W θ).frobeniusEig

theorem dominantGrowthRate_def (W : DegreeDist) (θ : BranchingParams) :
    dominantGrowthRate W θ = (activeGeneratorMatrix W θ).frobeniusEig := by
  unfold dominantGrowthRate; rfl

/-- If `1 < W.meanDeg`, then at least one degree `k₀ ≥ 2` has positive probability `0 < W.w k₀`. -/
theorem exists_deg_ge_two_of_one_lt_meanDeg {W : DegreeDist} (hW : 1 < W.meanDeg) :
    ∃ k₀ ≤ W.maxDeg, 2 ≤ k₀ ∧ 0 < W.w k₀ := by
  by_contra hnone; push Not at hnone
  have hle : W.meanDeg ≤ 1 := by
    rw [DegreeDist.meanDeg_def, ← W.w_sum_one]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_le : k ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk0 : k = 0
    · simp [hk0, W.w_nonneg 0]
    · by_cases hk1 : k = 1
      · simp [hk1]
      · simp [le_antisymm (hnone k hk_le (by omega)) (W.w_nonneg k)]
  linarith

/-- Closed-form dominant Malthusian growth rate `dominantGrowthRate W θ = (E[K] - 1) * β - γ`
whenever `0 < θ.β` and `1 < W.meanDeg`. -/
theorem dominantGrowthRate_eq {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) :
    dominantGrowthRate W θ = (W.meanDeg - 1) * θ.β - θ.γ := by
  obtain ⟨k₀, hk₀_le, hk₀_ge, hw₀⟩ := exists_deg_ge_two_of_one_lt_meanDeg hW
  have : Nonempty (ActiveType W) :=
    nonempty_activeType_of_exists_pos_deg ⟨k₀, hk₀_le, by omega, hw₀⟩
  have hA := activeGeneratorMatrix_isIrreducibleMetzler (W := W) (θ := θ) hβ
  let r₁ : ℝ := (W.meanDeg - 1) * θ.β - θ.γ
  have hr₁_gt : -θ.γ < r₁ := by have := mul_pos (sub_pos.mpr hW) hβ; dsimp [r₁]; linarith
  have hden_pos : ∀ m : ℕ, 0 < θ.γ + (m : ℝ) * θ.β + r₁ := fun m => by
    have := mul_nonneg (Nat.cast_nonneg m) hβ.le; linarith
  let pf : ℕ → ℕ → ℝ := fun k i =>
    ∏ j ∈ Finset.Icc 1 i, (((k - j + 1 : ℕ) : ℝ) * θ.β) / (θ.γ + ((k - j : ℕ) : ℝ) * θ.β + r₁)
  have hpf_zero : ∀ k, pf k 0 = 1 := fun k => by simp [pf]
  have hpf_step : ∀ k i, 1 ≤ i →
      pf k i = (((k - i + 1 : ℕ) : ℝ) * θ.β /
        (θ.γ + ((k - i : ℕ) : ℝ) * θ.β + r₁)) * pf k (i - 1) := by
    intro k i hi
    have hIcc : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : i ∉ Finset.Icc 1 (i - 1) := by simp only [Finset.mem_Icc]; omega
    dsimp [pf]; rw [hIcc, Finset.prod_insert hnot]
  have hpf_pos : ∀ k i, i ≤ k → 0 < pf k i := fun k i hik =>
    Finset.prod_pos fun j hj => div_pos (mul_pos (by
      exact_mod_cast (by have := (Finset.mem_Icc.mp hj).2; omega : 0 < k - j + 1)) hβ)
      (hden_pos (k - j))
  let v : ActiveType W → ℝ := fun a =>
    (W.w a.1.k / (θ.γ + (a.1.k : ℝ) * θ.β + r₁)) * pf a.1.k a.1.i
  have hv_pos : ∀ a : ActiveType W, 0 < v a := fun a =>
    mul_pos (div_pos a.2.2.1 (hden_pos a.1.k)) (hpf_pos a.1.k a.1.i a.1.hi)
  have htele_k : ∀ k : ℕ,
      (θ.γ + r₁ + θ.β) * ∑ m ∈ Finset.range k, ((k - m : ℕ) : ℝ) * pf k m =
        (k : ℝ) * (θ.γ + (k : ℝ) * θ.β + r₁) := by
    intro k
    let U : ℕ → ℝ := fun m =>
      ((k - m : ℕ) : ℝ) * (θ.γ + r₁ + ((k - m : ℕ) : ℝ) * θ.β) * pf k m
    have hU0 : U 0 = (k : ℝ) * (θ.γ + (k : ℝ) * θ.β + r₁) := by
      simp only [U, Nat.sub_zero, hpf_zero]; ring
    have hUk : U k = 0 := by simp [U]
    have hterm : ∀ m ∈ Finset.range k,
        U m - U (m + 1) = (θ.γ + r₁ + θ.β) * (((k - m : ℕ) : ℝ) * pf k m) := by
      intro m hm
      have hmk : m < k := Finset.mem_range.mp hm
      have hstep := hpf_step k (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
      rw [Nat.add_sub_cancel, show k - (m + 1) + 1 = k - m by omega] at hstep
      have hd : θ.γ + ((k - (m + 1) : ℕ) : ℝ) * θ.β + r₁ ≠ 0 := (hden_pos (k - (m + 1))).ne'
      have hU_succ : U (m + 1) =
          ((k - (m + 1) : ℕ) : ℝ) * (((k - m : ℕ) : ℝ) * θ.β) * pf k m := by
        dsimp [U]
        rw [hstep, show θ.γ + r₁ + ((k - (m + 1) : ℕ) : ℝ) * θ.β =
          θ.γ + ((k - (m + 1) : ℕ) : ℝ) * θ.β + r₁ by ring, ← mul_assoc,
          mul_assoc ((k - (m + 1) : ℕ) : ℝ), mul_div_cancel₀ _ hd]
      have hcast : ((k - (m + 1) : ℕ) : ℝ) = ((k - m : ℕ) : ℝ) - 1 := by
        have h1 : ((k - (m + 1) : ℕ) : ℝ) + 1 = ((k - m : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k - (m + 1) + 1 = k - m)
        linarith
      rw [hU_succ]; dsimp [U]; rw [hcast]; ring
    rw [Finset.mul_sum, ← Finset.sum_congr rfl hterm, Finset.sum_range_sub' U k, hU0, hUk, sub_zero]
  have hsum_birth : ∑ b : ActiveType W, θ.infRate b.1.k b.1.i * v b = 1 := by
    let P := (Finset.range (W.maxDeg + 1)).sigma (fun k => Finset.range k)
    have hsigma : ∑ b : ActiveType W, θ.infRate b.1.k b.1.i * v b =
        ∑ p ∈ P, θ.β * ((p.1 - p.2 : ℕ) : ℝ) *
          ((W.w p.1 / (θ.γ + (p.1 : ℝ) * θ.β + r₁)) * pf p.1 p.2) := by
      refine Finset.sum_of_injOn (fun b : ActiveType W => (⟨b.1.k, b.1.i⟩ : Σ _ : ℕ, ℕ))
        ?_ ?_ ?_ (fun b _ => by dsimp [v]; rw [BranchingParams.infRate_def]; ring)
      · intro ⟨⟨i₁, k₁, _⟩, _⟩ _ ⟨⟨i₂, k₂, _⟩, _⟩ _ heq
        have hk : k₁ = k₂ := congrArg Sigma.fst heq
        have hi : i₁ = i₂ := congrArg Sigma.snd heq
        subst hk hi; rfl
      · intro b _
        exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le b.2.1),
          Finset.mem_range.mpr b.2.2.2⟩
      · intro p hp hp_not
        simp only [P, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hp
        have hw0 : W.w p.1 = 0 := by
          by_contra hne
          have hpos : 0 < W.w p.1 := lt_of_le_of_ne (W.w_nonneg p.1) (Ne.symm hne)
          exact hp_not ⟨(⟨⟨p.2, p.1, hp.2.le⟩, hp.1, hpos, hp.2⟩ : ActiveType W),
            Finset.mem_univ _, rfl⟩
        simp [hw0]
    have hdouble : ∑ p ∈ P, θ.β * ((p.1 - p.2 : ℕ) : ℝ) *
          ((W.w p.1 / (θ.γ + (p.1 : ℝ) * θ.β + r₁)) * pf p.1 p.2) =
        ∑ k ∈ Finset.range (W.maxDeg + 1), (W.w k / (θ.γ + (k : ℝ) * θ.β + r₁)) *
          (θ.β * ∑ m ∈ Finset.range k, ((k - m : ℕ) : ℝ) * pf k m) := by
      dsimp [P]; rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    have hmean_ne : W.meanDeg * θ.β ≠ 0 := mul_ne_zero (lt_trans zero_lt_one hW).ne' hβ.ne'
    have hsum_val :
        ∑ k ∈ Finset.range (W.maxDeg + 1), (W.w k / (θ.γ + (k : ℝ) * θ.β + r₁)) *
          (θ.β * ∑ m ∈ Finset.range k, ((k - m : ℕ) : ℝ) * pf k m) =
        ∑ k ∈ Finset.range (W.maxDeg + 1), ((k : ℝ) * W.w k * θ.β) / (W.meanDeg * θ.β) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hγβ : θ.γ + r₁ + θ.β = W.meanDeg * θ.β := by dsimp [r₁]; ring
      have hinner : ∑ m ∈ Finset.range k, ((k - m : ℕ) : ℝ) * pf k m =
          (k : ℝ) * (θ.γ + (k : ℝ) * θ.β + r₁) / (W.meanDeg * θ.β) := by
        have hk := htele_k k; rw [hγβ] at hk; exact eq_div_of_mul_eq hmean_ne (by linarith)
      rw [hinner]
      have hd : θ.γ + (k : ℝ) * θ.β + r₁ ≠ 0 := (hden_pos k).ne'
      field_simp [hd, hmean_ne]
    rw [hsigma, hdouble, hsum_val, ← Finset.sum_div, ← Finset.sum_mul, ← DegreeDist.meanDeg_def,
      div_self hmean_ne]
  let vExt : SupportedType W → ℝ := fun c =>
    if h : c.1.i < c.1.k then v ⟨c.1, c.2.1, c.2.2, h⟩ else 0
  have hvExt_act : ∀ a : ActiveType W, vExt a.toSupported = v a := fun a => by
    dsimp [vExt]; split_ifs with h
    · rfl
    · exact absurd a.2.2.2 h
  have hAv : activeGeneratorMatrix W θ *ᵥ v = r₁ • v := by
    ext a
    have hact_eq : (activeGeneratorMatrix W θ *ᵥ v) a =
        (generatorMatrix W θ *ᵥ vExt) a.toSupported := by
      simp only [Matrix.mulVec, dotProduct, activeGeneratorMatrix_apply]
      refine Finset.sum_of_injOn ActiveType.toSupported
        (fun _ _ _ _ h => ActiveType.toSupported_injective W h)
        (fun _ _ => Finset.mem_univ _) ?_ (fun b _ => by rw [hvExt_act b])
      intro b _ hb_not
      have hge : b.1.k ≤ b.1.i := by
        by_contra hlt; push Not at hlt
        exact hb_not ⟨⟨b.1, b.2.1, b.2.2, hlt⟩, Finset.mem_univ _, rfl⟩
      rw [generatorMatrix_active_row_sat_col_eq_zero W θ a b (le_antisymm b.1.hi hge), zero_mul]
    rw [hact_eq, Pi.smul_apply, smul_eq_mul]
    by_cases hi0 : a.1.i = 0
    · rw [generatorMatrix_mulVec_coord_zero W θ vExt a.toSupported hi0]
      have hsum_v : ∑ b : ActiveType W, θ.infRate b.1.k b.1.i * vExt b.toSupported = 1 := by
        simpa only [hvExt_act] using hsum_birth
      have hv_a : v a = W.w a.1.k / (θ.γ + (a.1.k : ℝ) * θ.β + r₁) := by simp [v, hi0, hpf_zero]
      have ha_val : vExt a.toSupported = W.w a.1.k / (θ.γ + (a.1.k : ℝ) * θ.β + r₁) := by
        rw [hvExt_act a, hv_a]
      rw [hsum_v, ha_val, hv_a, ActiveType.toSupported_def, BranchingParams.exitRate_def,
        BranchingParams.infRate_zero]
      have hd : θ.γ + (a.1.k : ℝ) * θ.β + r₁ ≠ 0 := (hden_pos a.1.k).ne'
      field_simp [hd]; ring
    · obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have hsucc := generatorMatrix_mulVec_coord_succ W θ vExt a.toSupported
        (show a.toSupported.1.i = i' + 1 from hi')
      dsimp only at hsucc; rw [hsucc]
      have hi'_lt : i' < a.1.k := by have := a.2.2.2; omega
      let aPrev : ActiveType W := ⟨⟨i', a.1.k, hi'_lt.le⟩, a.2.1, a.2.2.1, hi'_lt⟩
      have hprev_eq : (⟨⟨i', a.toSupported.1.k, hi'_lt.le⟩,
          a.toSupported.2.1, a.toSupported.2.2⟩ : SupportedType W) = aPrev.toSupported := rfl
      rw [hprev_eq, hvExt_act a, hvExt_act aPrev, ActiveType.toSupported_def]
      have ha_step : v a = (((a.1.k - (i' + 1) + 1 : ℕ) : ℝ) * θ.β /
          (θ.γ + ((a.1.k - (i' + 1) : ℕ) : ℝ) * θ.β + r₁)) * v aPrev := by
        dsimp [v, aPrev]
        rw [hi', hpf_step a.1.k (i' + 1) (Nat.succ_le_succ (Nat.zero_le i')), Nat.add_sub_cancel]
        ring
      rw [ha_step, show a.1.k - (i' + 1) + 1 = a.1.k - i' by omega, BranchingParams.exitRate_def,
        BranchingParams.infRate_def, BranchingParams.infRate_def]
      have hd : θ.γ + ((a.1.k - (i' + 1) : ℕ) : ℝ) * θ.β + r₁ ≠ 0 :=
        (hden_pos (a.1.k - (i' + 1))).ne'
      field_simp [hd]; ring
  have hv_ne : v ≠ 0 := fun h =>
    (hv_pos (Classical.arbitrary (ActiveType W))).ne' (congrFun h _)
  rw [dominantGrowthRate_def,
    ← hA.frobeniusEig_eq_of_mulVec_eq_smul (fun a => (hv_pos a).le) hv_ne hAv]

/-- When `0 < θ.β` and `1 < W.meanDeg`, the dominant growth rate satisfies `r > -θ.γ`
(equivalently `0 < θ.γ + r`). -/
theorem neg_gamma_lt_dominantGrowthRate {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) :
    -θ.γ < dominantGrowthRate W θ := by
  rw [dominantGrowthRate_eq hβ hW]
  linarith [mul_pos (sub_pos.mpr hW) hβ]

/-- Any complex eigenvalue `μ ≠ dominantGrowthRate W θ` of `activeGeneratorMatrix W θ` satisfies
`μ.re < dominantGrowthRate W θ`. -/
theorem activeGeneratorMatrix_re_lt_dominantGrowthRate {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : ∃ k₀ ≤ W.maxDeg, 1 ≤ k₀ ∧ 0 < W.w k₀)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((activeGeneratorMatrix W θ).map Complex.ofReal))
    (hne : μ ≠ (dominantGrowthRate W θ : ℂ)) :
    μ.re < dominantGrowthRate W θ := by
  have : Nonempty (ActiveType W) := nonempty_activeType_of_exists_pos_deg hW
  have hA := activeGeneratorMatrix_isIrreducibleMetzler (W := W) (θ := θ) hβ
  rw [dominantGrowthRate_def] at hne ⊢
  exact hA.re_lt_frobeniusEig_of_mem_spectrum hμ hne

/-! ### 5. Full spectrum of `generatorMatrix W θ` and positivity of the spectral gap `δ > 0` -/

/-- Every complex eigenvalue of `generatorMatrix W θ` either lies in the spectrum of the active
submatrix `activeGeneratorMatrix W θ` or equals `-θ.γ` (from the saturated diagonal block). -/
theorem generatorMatrix_mem_spectrum_cases (W : DegreeDist) (θ : BranchingParams)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((generatorMatrix W θ).map Complex.ofReal)) :
    μ ∈ spectrum ℂ ((activeGeneratorMatrix W θ).map Complex.ofReal) ∨ μ = (-θ.γ : ℂ) := by
  obtain ⟨z, hz, hAz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  let zAct : ActiveType W → ℂ := fun a => z a.toSupported
  by_cases hzAct : zAct = 0
  · right
    obtain ⟨c, hzc⟩ := Function.ne_iff.mp hz
    have hc_sat : c.1.i = c.1.k := by
      by_contra hne
      exact hzc (congrFun hzAct ⟨c.1, c.2.1, c.2.2, lt_of_le_of_ne c.1.hi hne⟩)
    have hrow := congrFun hAz c
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hrow
    rw [Finset.sum_eq_single c] at hrow
    · have hcc : generatorMatrix W θ c c = -θ.γ := by simp [generatorMatrix_apply, hc_sat]
      rw [hcc, Complex.ofReal_neg] at hrow
      exact mul_right_cancel₀ hzc hrow.symm
    · intro b _ hbc
      by_cases hbi : b.1.i < b.1.k
      · rw [show z b = 0 from congrFun hzAct ⟨b.1, b.2.1, b.2.2, hbi⟩, mul_zero]
      · have hbsat : b.1.i = b.1.k := le_antisymm b.1.hi (Nat.not_lt.mp hbi)
        have hcb : generatorMatrix W θ c b = 0 := by
          rw [generatorMatrix_apply, ite_eq_right_iff.mpr fun h => absurd h.symm hbc]
          simp only [hbsat, BranchingParams.infRate_self, mul_zero, ite_self, add_zero]
        rw [hcb, Complex.ofReal_zero, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ c) hmem
  · left
    refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨zAct, hzAct, ?_⟩
    ext a
    have hrow := congrFun hAz a.toSupported
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hrow ⊢
    rw [← hrow]
    refine Finset.sum_of_injOn ActiveType.toSupported
      (fun _ _ _ _ h => ActiveType.toSupported_injective W h)
      (fun _ _ => Finset.mem_univ _) ?_
      (fun b _ => by simp only [activeGeneratorMatrix_apply, zAct])
    intro b _ hb_not
    have hge : b.1.k ≤ b.1.i := by
      by_contra hlt; push Not at hlt
      exact hb_not ⟨⟨b.1, b.2.1, b.2.2, hlt⟩, Finset.mem_univ _, rfl⟩
    rw [generatorMatrix_active_row_sat_col_eq_zero W θ a b (le_antisymm b.1.hi hge),
      Complex.ofReal_zero, zero_mul]

/-- Every complex eigenvalue `μ ≠ dominantGrowthRate W θ` of `generatorMatrix W θ` satisfies
`μ.re < dominantGrowthRate W θ`. -/
theorem generatorMatrix_re_lt_dominantGrowthRate {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((generatorMatrix W θ).map Complex.ofReal))
    (hne : μ ≠ (dominantGrowthRate W θ : ℂ)) :
    μ.re < dominantGrowthRate W θ := by
  obtain ⟨k₀, hk₀, hge, hw⟩ := exists_deg_ge_two_of_one_lt_meanDeg hW
  rcases generatorMatrix_mem_spectrum_cases W θ hμ with hact | hsat
  · exact activeGeneratorMatrix_re_lt_dominantGrowthRate hβ ⟨k₀, hk₀, by omega, hw⟩ hact hne
  · rw [hsat, Complex.neg_re, Complex.ofReal_re]
    exact neg_gamma_lt_dominantGrowthRate hβ hW

/-- Exact spectral gap `δ = γ + r = (E[K] - 1) * β` of `generatorMatrix W θ` separating
`dominantGrowthRate W θ` from the saturated eigenvalue `-γ` and all remaining eigenvalues. -/
def spectralGap (W : DegreeDist) (θ : BranchingParams) : ℝ :=
  θ.γ + dominantGrowthRate W θ

theorem spectralGap_def (W : DegreeDist) (θ : BranchingParams) :
    spectralGap W θ = θ.γ + dominantGrowthRate W θ := by
  unfold spectralGap; rfl

/-- Closed-form spectral gap `spectralGap W θ = (E[K] - 1) * β` whenever `0 < θ.β` and
`1 < W.meanDeg`. -/
theorem spectralGap_eq {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) :
    spectralGap W θ = (W.meanDeg - 1) * θ.β := by
  rw [spectralGap_def, dominantGrowthRate_eq hβ hW]; ring

/-- Positivity of the exact spectral gap `0 < spectralGap W θ` whenever `0 < θ.β` and
`1 < W.meanDeg`. -/
theorem spectralGap_pos {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) :
    0 < spectralGap W θ := by
  rw [spectralGap_eq hβ hW]
  exact mul_pos (sub_pos.mpr hW) hβ

/-- Exact closed-form left Perron eigenvector of `activeGeneratorMatrix W θ`: the remaining
susceptible count vector `u(i, k) = k - i` satisfies `A_actᵀ *ᵥ u = r • u`. -/
theorem activeGeneratorMatrix_transpose_mulVec_susceptible
    {W : DegreeDist} {θ : BranchingParams} (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) :
    (activeGeneratorMatrix W θ)ᵀ *ᵥ (fun a : ActiveType W => ((a.1.k - a.1.i : ℕ) : ℝ)) =
      dominantGrowthRate W θ • (fun a : ActiveType W => ((a.1.k - a.1.i : ℕ) : ℝ)) := by
  ext b
  let u : ActiveType W → ℝ := fun a => ((a.1.k - a.1.i : ℕ) : ℝ)
  change ∑ a : ActiveType W, activeGeneratorMatrix W θ a b * u a =
    dominantGrowthRate W θ * u b
  have hsub_eq : ∀ a : ActiveType W,
      ((⟨a.1, a.2.1, a.2.2.1⟩ : SupportedType W) = ⟨b.1, b.2.1, b.2.2.1⟩) ↔ a = b := by
    intro a; constructor
    · intro h; exact Subtype.ext (congrArg (fun x : SupportedType W => x.1) h)
    · intro h; subst h; rfl
  have hsplit : ∑ a : ActiveType W, activeGeneratorMatrix W θ a b * u a =
      (∑ a : ActiveType W, (if a = b then -θ.exitRate b.1.k b.1.i * u b else 0)) +
      (θ.infRate b.1.k b.1.i *
        ∑ a : ActiveType W, (if a.1.i = 0 then ((a.1.k : ℝ) * W.w a.1.k) else 0)) +
      (∑ a : ActiveType W,
        (if a.1.k = b.1.k ∧ a.1.i = b.1.i + 1 then θ.infRate b.1.k b.1.i * u a else 0)) := by
    have hterm : ∀ a : ActiveType W, activeGeneratorMatrix W θ a b * u a =
        (if a = b then -θ.exitRate b.1.k b.1.i * u b else 0) +
        θ.infRate b.1.k b.1.i * (if a.1.i = 0 then ((a.1.k : ℝ) * W.w a.1.k) else 0) +
        (if a.1.k = b.1.k ∧ a.1.i = b.1.i + 1 then θ.infRate b.1.k b.1.i * u a else 0) := by
      intro a
      rw [activeGeneratorMatrix_apply, generatorMatrix_apply]
      simp only [ActiveType.toSupported_def, hsub_eq, add_mul]
      congr 1
      · congr 1
        · split_ifs with hab
          · subst hab; rfl
          · ring
        · by_cases hi0 : a.1.i = 0
          · simp [hi0, u]; ring
          · simp [hi0]
      · split_ifs <;> simp
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ a : ActiveType W, (if a = b then -θ.exitRate b.1.k b.1.i * u b else 0) =
      -θ.exitRate b.1.k b.1.i * u b := by
    simp
  have h2 : ∑ a : ActiveType W, (if a.1.i = 0 then ((a.1.k : ℝ) * W.w a.1.k) else 0) =
      W.meanDeg := by
    rw [← Finset.sum_filter, DegreeDist.meanDeg_def]
    refine Finset.sum_of_injOn (fun a : ActiveType W => a.1.k) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a₁ ha₁ a₂ ha₂ heq
      have hi₁ : a₁.1.i = 0 := (Finset.mem_filter.mp ha₁).2
      have hi₂ : a₂.1.i = 0 := (Finset.mem_filter.mp ha₂).2
      rcases a₁ with ⟨⟨i₁, k₁, _⟩, _⟩
      rcases a₂ with ⟨⟨i₂, k₂, _⟩, _⟩
      dsimp only at hi₁ hi₂ heq
      subst hi₁ hi₂ heq; rfl
    · intro a _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le a.2.1)
    · intro k hk hk_not
      have hk_le : k ≤ W.maxDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hk0 : k = 0
      · simp [hk0]
      · by_cases hwk0 : W.w k = 0
        · simp [hwk0]
        · have hwk_pos : 0 < W.w k := lt_of_le_of_ne (W.w_nonneg k) (Ne.symm hwk0)
          have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
          exact absurd
            ⟨⟨⟨0, k, Nat.zero_le k⟩, hk_le, hwk_pos, hk_pos⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
            hk_not
  have h3 : ∑ a : ActiveType W,
      (if a.1.k = b.1.k ∧ a.1.i = b.1.i + 1 then θ.infRate b.1.k b.1.i * u a else 0) =
      θ.infRate b.1.k b.1.i * (u b - 1) := by
    by_cases hnext : b.1.i + 1 < b.1.k
    · let aNext : ActiveType W :=
        ⟨⟨b.1.i + 1, b.1.k, hnext.le⟩, b.2.1, b.2.2.1, hnext⟩
      rw [Finset.sum_eq_single aNext]
      · have hcast : u aNext = u b - 1 := by
          dsimp [u, aNext]
          have hadd : ((b.1.k - (b.1.i + 1) : ℕ) : ℝ) + 1 =
              ((b.1.k - b.1.i : ℕ) : ℝ) := by
            exact_mod_cast (by omega : b.1.k - (b.1.i + 1) + 1 = b.1.k - b.1.i)
          linarith
        simp [aNext, hcast]
      · intro a _ ha_ne
        have hnot : ¬ (a.1.k = b.1.k ∧ a.1.i = b.1.i + 1) := by
          rintro ⟨hk, hi⟩; apply ha_ne
          rcases a with ⟨⟨ai, ak, _⟩, _⟩
          dsimp only at hk hi; subst hk hi; rfl
        simp [hnot]
      · intro hmem; exact absurd (Finset.mem_univ aNext) hmem
    · have hnot : ∀ a : ActiveType W, ¬ (a.1.k = b.1.k ∧ a.1.i = b.1.i + 1) := by
        rintro a ⟨hk, hi⟩
        have hlt_a := a.2.2.2
        have hlt_b := b.2.2.2
        omega
      have hub : u b = 1 := by
        dsimp [u]
        have hsub : b.1.k - b.1.i = 1 := by have := b.2.2.2; omega
        rw [hsub]; norm_num
      simp [hnot, hub]
  rw [hsplit, h1, h2, h3, dominantGrowthRate_eq hβ hW,
    BranchingParams.exitRate_def, BranchingParams.infRate_def]
  dsimp [u]
  ring

/-- Every complex eigenvalue `μ ≠ dominantGrowthRate W θ` of `activeGeneratorMatrix W θ`
satisfies `μ.re ≤ -θ.γ - θ.β`. -/
theorem activeGeneratorMatrix_nondom_re_le {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((activeGeneratorMatrix W θ).map Complex.ofReal))
    (hne : μ ≠ (dominantGrowthRate W θ : ℂ)) :
    μ.re ≤ -θ.γ - θ.β := by
  obtain ⟨z, hz, hAz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  let u : ActiveType W → ℝ := fun a => ((a.1.k - a.1.i : ℕ) : ℝ)
  let uC : ActiveType W → ℂ := fun a => (u a : ℂ)
  have hu_left : ((activeGeneratorMatrix W θ).map Complex.ofReal)ᵀ *ᵥ uC =
      (dominantGrowthRate W θ : ℂ) • uC := by
    ext b
    have hb := congrFun (activeGeneratorMatrix_transpose_mulVec_susceptible hβ hW) b
    simp only [Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul] at hb ⊢
    calc ∑ a : ActiveType W, uC a * (activeGeneratorMatrix W θ a b : ℂ)
        = ∑ a : ActiveType W, ((u a * activeGeneratorMatrix W θ a b : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp [uC]; rw [Complex.ofReal_mul]
      _ = ((∑ a : ActiveType W, u a * activeGeneratorMatrix W θ a b : ℝ) : ℂ) := by
          rw [← Complex.ofReal_sum]
      _ = ((dominantGrowthRate W θ * u b : ℝ) : ℂ) := by
          have hb' : ∑ a : ActiveType W, u a * activeGeneratorMatrix W θ a b =
              dominantGrowthRate W θ * u b := by
            simpa only [mul_comm] using hb
          rw [hb']
      _ = (dominantGrowthRate W θ : ℂ) * uC b := by dsimp [uC]; rw [Complex.ofReal_mul]
  have hdot_eq : (dominantGrowthRate W θ : ℂ) * (uC ⬝ᵥ z) = μ * (uC ⬝ᵥ z) := by
    calc (dominantGrowthRate W θ : ℂ) * (uC ⬝ᵥ z)
        = ((dominantGrowthRate W θ : ℂ) • uC) ⬝ᵥ z := by rw [smul_dotProduct, smul_eq_mul]
      _ = (((activeGeneratorMatrix W θ).map Complex.ofReal)ᵀ *ᵥ uC) ⬝ᵥ z := by rw [hu_left]
      _ = uC ⬝ᵥ (((activeGeneratorMatrix W θ).map Complex.ofReal) *ᵥ z) := by
          rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      _ = uC ⬝ᵥ (μ • z) := by rw [hAz]
      _ = μ * (uC ⬝ᵥ z) := by rw [dotProduct_smul, smul_eq_mul]
  have hu_dot_zero : uC ⬝ᵥ z = 0 := by
    have hdiff : ((dominantGrowthRate W θ : ℂ) - μ) * (uC ⬝ᵥ z) = 0 := by
      linear_combination hdot_eq
    have hsub_ne : (dominantGrowthRate W θ : ℂ) - μ ≠ 0 := sub_ne_zero.mpr hne.symm
    exact (mul_eq_zero.mp hdiff).resolve_left hsub_ne
  have hbirth_zero : ∑ b : ActiveType W, (θ.infRate b.1.k b.1.i : ℂ) * z b = 0 := by
    have hsum : ∑ b : ActiveType W, (θ.infRate b.1.k b.1.i : ℂ) * z b =
        (θ.β : ℂ) * (uC ⬝ᵥ z) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [BranchingParams.infRate_def, Complex.ofReal_mul]
      dsimp [uC, u]; ring
    rw [hsum, hu_dot_zero, mul_zero]
  let S : Finset (ActiveType W) := Finset.univ.filter (fun b => z b ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hz
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
  obtain ⟨a, haS, ha_min⟩ := Finset.exists_min_image S (fun b : ActiveType W => b.1.i) hS
  have hza : z a ≠ 0 := (Finset.mem_filter.mp haS).2
  have hzero_lt : ∀ b : ActiveType W, b.1.i < a.1.i → z b = 0 := by
    intro b hlt
    by_contra hne0
    exact absurd (ha_min b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hne0⟩))
      (not_le.mpr hlt)
  have hrow := congrFun hAz a
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hrow
  have hlhs : ∑ b : ActiveType W, (activeGeneratorMatrix W θ a b : ℂ) * z b =
      -(θ.exitRate a.1.k a.1.i : ℂ) * z a := by
    by_cases hi0 : a.1.i = 0
    · have hterm : ∀ b : ActiveType W, (activeGeneratorMatrix W θ a b : ℂ) * z b =
          (if a = b then -(θ.exitRate a.1.k a.1.i : ℂ) * z a else 0) +
            (W.w a.1.k : ℂ) * ((θ.infRate b.1.k b.1.i : ℂ) * z b) := by
        intro b
        by_cases hab : a = b
        · subst hab
          simp [ActiveType.toSupported_def, hi0]
          ring
        · have hne_supp : a.toSupported ≠ b.toSupported :=
            fun h => hab (ActiveType.toSupported_injective W h)
          rw [activeGeneratorMatrix_apply, generatorMatrix_apply,
            ite_eq_right_iff.mpr fun h => absurd h hne_supp]
          simp [hab, ActiveType.toSupported_def, hi0]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hbirth_zero, mul_zero, add_zero]
      simp
    · rw [Finset.sum_eq_single a]
      · simp [ActiveType.toSupported_def, hi0]
      · intro b _ hba
        have hne_supp : a.toSupported ≠ b.toSupported :=
          fun h => hba (ActiveType.toSupported_injective W h).symm
        rw [activeGeneratorMatrix_apply, generatorMatrix_apply,
          ite_eq_right_iff.mpr fun h => absurd h hne_supp]
        simp only [ActiveType.toSupported_def, hi0, ↓reduceIte, zero_add]
        split_ifs with h
        · rw [hzero_lt b (by have := h.2; omega), mul_zero]
        · simp
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
  rw [hlhs] at hrow
  have hμ_eq : μ = -(θ.exitRate a.1.k a.1.i : ℂ) := mul_right_cancel₀ hza hrow.symm
  rw [hμ_eq, Complex.neg_re, Complex.ofReal_re, BranchingParams.exitRate_def,
    BranchingParams.infRate_def]
  have hsub : (1 : ℝ) ≤ ((a.1.k - a.1.i : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt a.2.2.2
  linarith [mul_le_mul_of_nonneg_right hsub θ.β_nonneg]

/-- `-θ.γ` belongs to the complex spectrum of `generatorMatrix W θ` (witnessed by any saturated
unit basis vector `Pi.single c₀ 1`). -/
theorem neg_gamma_mem_spectrum_generatorMatrix {W : DegreeDist} {θ : BranchingParams}
    (hW : 1 < W.meanDeg) :
    (-θ.γ : ℂ) ∈ spectrum ℂ ((generatorMatrix W θ).map Complex.ofReal) := by
  obtain ⟨k₀, hk₀, _, hw₀⟩ := exists_deg_ge_two_of_one_lt_meanDeg hW
  let c₀ : SupportedType W := ⟨⟨k₀, k₀, le_rfl⟩, hk₀, hw₀⟩
  refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨Pi.single c₀ (1 : ℂ), ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 c₀
    simp at h1
  · ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single c₀]
    · by_cases hac : a = c₀
      · subst hac
        simp [c₀, generatorMatrix_apply]
      · have hzero : generatorMatrix W θ a c₀ = 0 := by
          rw [generatorMatrix_apply, ite_eq_right_iff.mpr fun h => absurd h hac]
          simp [c₀]
        rw [hzero]
        simp [hac]
    · intro b _ hb_ne
      simp [Pi.single_eq_of_ne hb_ne]
    · intro hmem; exact absurd (Finset.mem_univ c₀) hmem

/-- Every complex eigenvalue `μ ≠ dominantGrowthRate W θ` of `generatorMatrix W θ` satisfies
`μ.re ≤ dominantGrowthRate W θ - spectralGap W θ`. -/
theorem generatorMatrix_re_le_sub_spectralGap {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((generatorMatrix W θ).map Complex.ofReal))
    (hne : μ ≠ (dominantGrowthRate W θ : ℂ)) :
    μ.re ≤ dominantGrowthRate W θ - spectralGap W θ := by
  have hsub : dominantGrowthRate W θ - spectralGap W θ = -θ.γ := by
    rw [spectralGap_def]; ring
  rw [hsub]
  rcases generatorMatrix_mem_spectrum_cases W θ hμ with hact | hsat
  · linarith [activeGeneratorMatrix_nondom_re_le hβ hW hact hne, hβ]
  · rw [hsat, Complex.neg_re, Complex.ofReal_re]

/-- Sharpness of `spectralGap W θ`: `-θ.γ` is a non-dominant eigenvalue of `generatorMatrix W θ`
whose real part equals `dominantGrowthRate W θ - spectralGap W θ`. -/
theorem exists_nondom_eigenvalue_re_eq_sub_spectralGap {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) :
    ∃ μ ∈ spectrum ℂ ((generatorMatrix W θ).map Complex.ofReal),
      μ ≠ (dominantGrowthRate W θ : ℂ) ∧
        μ.re = dominantGrowthRate W θ - spectralGap W θ := by
  refine ⟨(-θ.γ : ℂ), neg_gamma_mem_spectrum_generatorMatrix hW, ?_, ?_⟩
  · intro heq
    have hre := congrArg Complex.re heq
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    linarith [neg_gamma_lt_dominantGrowthRate hβ hW]
  · rw [spectralGap_def]; simp

/-- **Positivity of the spectral gap** (`prop:spectral-gap-random`): there exists `δ > 0` such
that every non-dominant eigenvalue `μ ≠ r` of `generatorMatrix W θ` satisfies `μ.re ≤ r - δ`. -/
theorem exists_spectralGap_pos {W : DegreeDist} {θ : BranchingParams}
    (hβ : 0 < θ.β) (hW : 1 < W.meanDeg) :
    ∃ δ > 0, ∀ μ ∈ spectrum ℂ ((generatorMatrix W θ).map Complex.ofReal),
      μ ≠ (dominantGrowthRate W θ : ℂ) → μ.re ≤ dominantGrowthRate W θ - δ :=
  ⟨spectralGap W θ, spectralGap_pos hβ hW, fun _ => generatorMatrix_re_le_sub_spectralGap hβ hW⟩

end Papers.arxiv_2606_19405

