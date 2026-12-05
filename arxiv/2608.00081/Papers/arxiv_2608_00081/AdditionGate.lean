module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Yashunsky, Dmitrii Tabalin, "Value
   distributions for read-once polynomials on finite fields", arXiv:2608.00081v1
   (arXiv:2608.00081), https://arxiv.org/abs/2608.00081. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00081.AdditionBand
import Mathlib.Algebra.Order.Rearrangement

/-!
# Quasigroup and Addition Gate Closure (`arXiv:2608.00081v1`)

This module re-exports `Papers.«arxiv-2608.00081».AdditionBand` and proves that convolution with
respect to any quasigroup operation on a finite carrier of cardinality at least `4` preserves the
invariant body `body Q`, for Alexey Yashunsky and Dmitrii Tabalin, *Value distributions for
read-once polynomials on finite fields* (`arXiv:2608.00081v1`), under standard Lean axioms.

## Main Declarations

* Anti-aligned pairing `addAntiAligned` and runner-up pairing `addRunnerUp` on `Fin k → ℝ`,
  together with general `Fin n` permutation rearrangement bounds `sum_mul_perm_ge_antiAligned`,
  `sum_mul_perm_le_aligned`, and `sum_mul_perm_le_runnerUp_of_ne`.
* Quasigroup convolution rearrangement `opConv_rearrangement` and `add_rearrangement`, and the
  runner-up pairing cap `addRunnerUp_le_capRoot`.
* Linear tangent lower bounds `tangentBound` (`addAntiAligned_sub_psi_addRunnerUp_ge_left` and
  `addAntiAligned_sub_psi_addRunnerUp_ge_right`), crossing bounds `max_tangentBound_nonneg` and
  `psi_addRunnerUp_le_addAntiAligned`, and quasigroup gate closure
  `opConv_mem_body_of_isQuasigroupOp` with specializations `mulConv_mem_body_of_quasigroup`,
  `addConv_mem_body_of_addGroup`, and `addConv_mem_body`.

## Source Correspondence

* `eq:add-AB` (`all_q_standalone.tex:677-680`): `addAntiAligned`, `addRunnerUp`.
* `lem:add-rearrangement` (`all_q_standalone.tex:682-687`): `opConv_rearrangement`,
  `add_rearrangement`.
* `lem:add-pairing-cap` (`all_q_standalone.tex:709-711`): `addRunnerUp_le_capRoot`.
* `lem:add-tangent` (`all_q_standalone.tex:743-751`): `tangentBound`,
  `addAntiAligned_sub_psi_addRunnerUp_ge_left`, `addAntiAligned_sub_psi_addRunnerUp_ge_right`.
* `lem:add-crossing` (`all_q_standalone.tex:829-832`): `max_tangentBound_nonneg`,
  `psi_addRunnerUp_le_addAntiAligned`.
* `thm:addition` (`all_q_standalone.tex:930-934`): `opConv_mem_body_of_isQuasigroupOp`,
  `mulConv_mem_body_of_quasigroup`, `addConv_mem_body_of_addGroup`, `addConv_mem_body`.
-/

public section

namespace Papers.arxiv_2608_00081

open scoped BigOperators

/-! ## Finite-index and sorted-vector helpers -/

private lemma fin_rev_zero {k : ℕ} (hk : 1 ≤ k) :
    (⟨0, hk⟩ : Fin k).rev = ⟨k - 1, by omega⟩ := by
  ext; simp [Fin.val_rev]

private lemma fin_rev_one {k : ℕ} (hk : 2 ≤ k) :
    (⟨1, hk⟩ : Fin k).rev = ⟨k - 2, by omega⟩ := by
  ext; simp [Fin.val_rev]

private lemma sum_fin_split_two {k : ℕ} (hk : 2 ≤ k) (f : Fin k → ℝ) :
    ∑ i : Fin k, f i =
      f ⟨0, by omega⟩ + f ⟨1, hk⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1), f i := by
  have hi : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, hk⟩ := by simp [Fin.ext_iff]
  have hSc : ({⟨0, by omega⟩, ⟨1, hk⟩} : Finset (Fin k))ᶜ =
      Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1) := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  rw [← Finset.sum_add_sum_compl {⟨0, by omega⟩, ⟨1, hk⟩} f, Finset.sum_pair hi, hSc]

private lemma largestAtom_eq_of_antitone {k : ℕ} (hk : 1 ≤ k) {w : Fin k → ℝ} (hw : Antitone w) :
    largestAtom w = w ⟨0, hk⟩ := by
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact le_antisymm (largestAtom_le_iff.mpr fun i ↦ hw (Nat.zero_le i.1))
    (le_largestAtom w ⟨0, hk⟩)

private lemma smallestAtom_eq_of_antitone {k : ℕ} (hk : 1 ≤ k) {w : Fin k → ℝ} (hw : Antitone w) :
    smallestAtom w = w ⟨k - 1, by omega⟩ := by
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine le_antisymm (smallestAtom_le w ⟨k - 1, by omega⟩) (le_smallestAtom_iff.mpr fun i ↦ ?_)
  exact hw (show i.1 ≤ k - 1 by omega)

private lemma secondLargestAtom_eq_of_antitone {k : ℕ} (hk : 2 ≤ k) {w : Fin k → ℝ}
    (hw : Antitone w) :
    secondLargestAtom w = w ⟨1, hk⟩ := by
  have hne : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, hk⟩ := by simp [Fin.ext_iff]
  refine secondLargestAtom_eq_of_top_two (by simpa using hk) hne
    (hw (show (0 : ℕ) ≤ 1 by omega)) fun i hi0 hi1 ↦ hw ?_
  change 1 ≤ i.1
  have h0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
  have h1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
  omega

/-! ## Anti-aligned and runner-up pairings and permutation rearrangement -/

/-- Anti-aligned scalar product `∑ i, x i * y i.rev` of two vectors on `Fin k`. -/
noncomputable def addAntiAligned {k : ℕ} (x y : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, x i * y i.rev

theorem addAntiAligned_def {k : ℕ} :
    addAntiAligned (k := k) = fun x y : Fin k → ℝ ↦ ∑ i : Fin k, x i * y i.rev := by rfl

theorem addAntiAligned_eq {k : ℕ} (x y : Fin k → ℝ) :
    addAntiAligned x y = ∑ i : Fin k, x i * y i.rev := by rfl

@[simp]
theorem addAntiAligned_zero_left {k : ℕ} (y : Fin k → ℝ) : addAntiAligned 0 y = 0 := by
  simp [addAntiAligned]

@[simp]
theorem addAntiAligned_zero_right {k : ℕ} (x : Fin k → ℝ) : addAntiAligned x 0 = 0 := by
  simp [addAntiAligned]

theorem addAntiAligned_comm {k : ℕ} (x y : Fin k → ℝ) :
    addAntiAligned x y = addAntiAligned y x := by
  rw [addAntiAligned_eq, addAntiAligned_eq,
    ← Equiv.sum_comp (Fin.revPerm : Fin k ≃ Fin k) (fun i ↦ y i * x i.rev)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Fin.revPerm_apply, mul_comm]

/-- Runner-up scalar product `x 0 * y 1 + x 1 * y 0 + ∑_{i ≥ 2} x i * y i` on `Fin k`
(zero when `k < 2`). -/
noncomputable def addRunnerUp {k : ℕ} (x y : Fin k → ℝ) : ℝ :=
  if hk : 2 ≤ k then
    x ⟨0, by omega⟩ * y ⟨1, hk⟩ + x ⟨1, hk⟩ * y ⟨0, by omega⟩ +
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1), x i * y i
  else 0

theorem addRunnerUp_def {k : ℕ} :
    addRunnerUp (k := k) = fun x y : Fin k → ℝ ↦
      if hk : 2 ≤ k then
        x ⟨0, by omega⟩ * y ⟨1, hk⟩ + x ⟨1, hk⟩ * y ⟨0, by omega⟩ +
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1), x i * y i
      else 0 := by rfl

theorem addRunnerUp_eq_of_two_le {k : ℕ} (hk : 2 ≤ k) (x y : Fin k → ℝ) :
    addRunnerUp x y =
      x ⟨0, by omega⟩ * y ⟨1, hk⟩ + x ⟨1, hk⟩ * y ⟨0, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1), x i * y i := by
  simp [addRunnerUp, hk]

@[simp]
theorem addRunnerUp_of_lt_two {k : ℕ} (hk : k < 2) (x y : Fin k → ℝ) :
    addRunnerUp x y = 0 := by
  simp [addRunnerUp, show ¬ 2 ≤ k by omega]

@[simp]
theorem addRunnerUp_zero_left {k : ℕ} (y : Fin k → ℝ) : addRunnerUp 0 y = 0 := by
  unfold addRunnerUp; split_ifs <;> simp

@[simp]
theorem addRunnerUp_zero_right {k : ℕ} (x : Fin k → ℝ) : addRunnerUp x 0 = 0 := by
  unfold addRunnerUp; split_ifs <;> simp

theorem addRunnerUp_comm {k : ℕ} (x y : Fin k → ℝ) :
    addRunnerUp x y = addRunnerUp y x := by
  by_cases hk : 2 ≤ k
  · rw [addRunnerUp_eq_of_two_le hk, addRunnerUp_eq_of_two_le hk]
    have hsum :
        (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1), x i * y i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1), y i * x i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsum]; ring
  · simp [addRunnerUp, hk]

theorem addRunnerUp_nonneg {k : ℕ} {x y : Fin k → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    0 ≤ addRunnerUp x y := by
  by_cases hk : 2 ≤ k
  · rw [addRunnerUp_eq_of_two_le hk]
    exact add_nonneg (add_nonneg (mul_nonneg (hx _) (hy _)) (mul_nonneg (hx _) (hy _)))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (hy i))
  · simp [addRunnerUp, hk]

/-- Any permuted inner product of two antitone vectors on `Fin n` is at least their
anti-aligned pairing `addAntiAligned x y`. -/
theorem sum_mul_perm_ge_antiAligned {n : ℕ} {x y : Fin n → ℝ}
    (hx : Antitone x) (hy : Antitone y) (π : Equiv.Perm (Fin n)) :
    addAntiAligned x y ≤ ∑ i : Fin n, x i * y (π i) := by
  have hy_rev : Monotone (y ∘ Fin.rev) := fun _ _ hab ↦ hy (Fin.rev_anti hab)
  let τ : Equiv.Perm (Fin n) := π.trans Fin.revPerm
  simpa [addAntiAligned_eq, τ, Function.comp_apply, Fin.revPerm_apply] using
    (hx.antivary hy_rev).sum_mul_le_sum_mul_comp_perm (σ := τ)

/-- Any permuted inner product of two antitone vectors on `Fin n` is at most their aligned
inner product `∑ i, x i * y i`. -/
theorem sum_mul_perm_le_aligned {n : ℕ} {x y : Fin n → ℝ}
    (hx : Antitone x) (hy : Antitone y) (π : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, x i * y (π i) ≤ ∑ i : Fin n, x i * y i :=
  (hx.monovary hy).sum_mul_comp_perm_le_sum_mul

private lemma sum_mul_le_sum_mul_comp_swap {n : ℕ} (x y : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (i j : Fin n) (h : 0 ≤ (x i - x j) * (y (π j) - y (π i))) :
    ∑ k : Fin n, x k * y (π k) ≤ ∑ k : Fin n, x k * y (π (Equiv.swap i j k)) := by
  by_cases hij : i = j
  · subst hij; simp
  · let S : Finset (Fin n) := {i, j}
    have hrest : ∑ k ∈ Sᶜ, x k * y (π (Equiv.swap i j k)) = ∑ k ∈ Sᶜ, x k * y (π k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
    rw [← Finset.sum_add_sum_compl S (fun k ↦ x k * y (π k)),
      ← Finset.sum_add_sum_compl S (fun k ↦ x k * y (π (Equiv.swap i j k))),
      hrest, Finset.sum_pair hij, Finset.sum_pair hij, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    linarith

/-- Any permuted inner product of two antitone vectors on `Fin n` (`2 ≤ n`) whose permutation
does not fix `0` is bounded above by the runner-up pairing `addRunnerUp x y`. -/
theorem sum_mul_perm_le_runnerUp_of_ne {n : ℕ} (hn : 2 ≤ n) {x y : Fin n → ℝ}
    (hx : Antitone x) (hy : Antitone y) (π : Equiv.Perm (Fin n))
    (hπ : π ⟨0, by omega⟩ ≠ ⟨0, by omega⟩) :
    ∑ i : Fin n, x i * y (π i) ≤ addRunnerUp x y := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let j₂ : Fin n := π.symm i₁
  let π₁ : Equiv.Perm (Fin n) := (Equiv.swap i₀ j₂).trans π
  have hstep1 : ∑ k : Fin n, x k * y (π k) ≤ ∑ k : Fin n, x k * y (π₁ k) := by
    refine sum_mul_le_sum_mul_comp_swap x y π i₀ j₂ (mul_nonneg ?_ ?_)
    · exact sub_nonneg.mpr (hx (Nat.zero_le j₂.1))
    · have hne0 : (π i₀).1 ≠ 0 := fun h ↦ hπ (Fin.ext h)
      exact sub_nonneg.mpr (by simpa [j₂] using hy (show 1 ≤ (π i₀).1 by omega))
  have hπ₁_i₀ : π₁ i₀ = i₁ := by simp [π₁, j₂]
  let j₁ : Fin n := π₁.symm i₀
  have hj₁_ne_i₀ : j₁ ≠ i₀ := fun h ↦ by
    have := congr_arg π₁ h; simp [j₁, hπ₁_i₀, hi₀₁] at this
  let π₂ : Equiv.Perm (Fin n) := (Equiv.swap i₁ j₁).trans π₁
  have hstep2 : ∑ k : Fin n, x k * y (π₁ k) ≤ ∑ k : Fin n, x k * y (π₂ k) := by
    refine sum_mul_le_sum_mul_comp_swap x y π₁ i₁ j₁ (mul_nonneg ?_ ?_)
    · have hne0 : j₁.1 ≠ 0 := fun h ↦ hj₁_ne_i₀ (Fin.ext h)
      exact sub_nonneg.mpr (hx (show 1 ≤ j₁.1 by omega))
    · exact sub_nonneg.mpr (by simpa [j₁] using hy (Nat.zero_le (π₁ i₁).1))
  have hπ₂_i₀ : π₂ i₀ = i₁ := by
    simp [π₂, Equiv.swap_apply_of_ne_of_ne hi₀₁ hj₁_ne_i₀.symm, hπ₁_i₀]
  have hπ₂_i₁ : π₂ i₁ = i₀ := by simp [π₂, j₁]
  let π₃ : Equiv.Perm (Fin n) := (Equiv.swap i₀ i₁).trans π₂
  let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1)
  have hπ₃_supp : {u : Fin n | π₃ u ≠ u} ⊆ (s : Set (Fin n)) := by
    intro u hu
    change π₃ u ≠ u at hu
    by_contra hmem
    have hlt : ¬ 2 ≤ u.1 := by simpa [s] using hmem
    rcases (show u.1 = 0 ∨ u.1 = 1 by omega) with h0 | h1
    · exact hu (by rw [show u = i₀ from Fin.ext h0]; simp [π₃, hπ₂_i₁])
    · exact hu (by rw [show u = i₁ from Fin.ext h1]; simp [π₃, hπ₂_i₀])
  have htail_eq : ∑ i ∈ s, x i * y (π₂ i) = ∑ i ∈ s, x i * y (π₃ i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have h0 : i ≠ i₀ := fun h ↦ by subst h; dsimp [i₀] at hi; omega
    have h1 : i ≠ i₁ := fun h ↦ by subst h; dsimp [i₁] at hi; omega
    simp [π₃, Equiv.swap_apply_of_ne_of_ne h0 h1]
  have htail_le : ∑ i ∈ s, x i * y (π₃ i) ≤ ∑ i ∈ s, x i * y i :=
    ((hx.monovary hy).monovaryOn s).sum_mul_comp_perm_le_sum_mul hπ₃_supp
  have hsum_π₂ :
      ∑ i : Fin n, x i * y (π₂ i) =
        x i₀ * y i₁ + x i₁ * y i₀ + ∑ i ∈ s, x i * y (π₂ i) := by
    rw [sum_fin_split_two hn (fun i ↦ x i * y (π₂ i))]
    dsimp [i₀, i₁, s] at hπ₂_i₀ hπ₂_i₁ ⊢
    rw [hπ₂_i₀, hπ₂_i₁]
  rw [addRunnerUp_eq_of_two_le hn]
  exact hstep1.trans (hstep2.trans (by linarith [hsum_π₂, htail_eq, htail_le]))

/-! ## Quasigroup convolution rearrangement and pairing cap -/

private lemma exists_perm_opConv {Q : Type*} [Fintype Q] {op : Q → Q → Q}
    (hop : IsQuasigroupOp op) {μ ν : Q → ℝ}
    (σ_x σ_y : Fin (Fintype.card Q) ≃ Q) :
    ∀ z : Q, ∃ π : Equiv.Perm (Fin (Fintype.card Q)),
      opConv op μ ν z = ∑ i, μ (σ_x i) * ν (σ_y (π i)) ∧
        ∀ i, op (σ_x i) (σ_y (π i)) = z := by
  classical
  rcases isQuasigroupOp_iff.mp hop with ⟨hopL, hopR⟩
  intro z
  let rx : Q → (Q ≃ Q) := fun x ↦ Equiv.ofBijective (op x) (hopL x)
  let f : Q → Q := fun x ↦ (rx x).symm z
  have hf_eq : ∀ x, op x (f x) = z := fun x ↦ (rx x).apply_symm_apply z
  have hf_inj : Function.Injective f := fun x₁ x₂ hx ↦
    (hopR (f x₁)).injective ((hf_eq x₁).trans (hx ▸ hf_eq x₂).symm)
  let ez : Q ≃ Q := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let π : Equiv.Perm (Fin (Fintype.card Q)) := σ_x.trans (ez.trans σ_y.symm)
  refine ⟨π, ?_, fun i ↦ by simpa [π, ez] using hf_eq (σ_x i)⟩
  rw [opConv_apply]
  have hinner : ∀ x : Q,
      (∑ y : Q, if op x y = z then μ x * ν y else 0) = μ x * ν (ez x) := by
    intro x
    have hiff : ∀ y : Q, op x y = z ↔ y = ez x := fun y ↦
      ⟨fun hy ↦ (hopL x).injective (hy.trans (hf_eq x).symm), fun hy ↦ hy ▸ hf_eq x⟩
    simp [hiff]
  simp_rw [hinner]
  rw [← σ_x.sum_comp (fun x ↦ μ x * ν (ez x))]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [π]

/-- Quasigroup rearrangement bounds for arbitrary real functions on a finite carrier of
cardinality at least `2`: the smallest, largest, and second-largest atoms of `opConv op μ ν`
are bounded respectively below by `addAntiAligned`, above by the aligned inner product, and
above by `addRunnerUp` of `sortedAtoms μ` and `sortedAtoms ν`. -/
theorem opConv_rearrangement {Q : Type*} [Fintype Q] {op : Q → Q → Q}
    (hop : IsQuasigroupOp op) (hk : 2 ≤ Fintype.card Q) (μ ν : Q → ℝ) :
    addAntiAligned (sortedAtoms μ) (sortedAtoms ν) ≤ smallestAtom (opConv op μ ν) ∧
      largestAtom (opConv op μ ν) ≤ ∑ i, sortedAtoms μ i * sortedAtoms ν i ∧
      secondLargestAtom (opConv op μ ν) ≤ addRunnerUp (sortedAtoms μ) (sortedAtoms ν) := by
  have _ : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨σ_x, hσ_x⟩ := exists_equiv_sortedAtoms μ
  obtain ⟨σ_y, hσ_y⟩ := exists_equiv_sortedAtoms ν
  have hx_anti := antitone_sortedAtoms μ
  have hy_anti := antitone_sortedAtoms ν
  have hperm := exists_perm_opConv hop (μ := μ) (ν := ν) σ_x σ_y
  refine ⟨le_smallestAtom_iff.mpr fun z ↦ ?_, largestAtom_le_iff.mpr fun z ↦ ?_, ?_⟩
  · obtain ⟨π, hval, _⟩ := hperm z
    simpa [hval, hσ_x, hσ_y] using sum_mul_perm_ge_antiAligned hx_anti hy_anti π
  · obtain ⟨π, hval, _⟩ := hperm z
    simpa [hval, hσ_x, hσ_y] using sum_mul_perm_le_aligned hx_anti hy_anti π
  · let i₀ : Fin (Fintype.card Q) := ⟨0, by omega⟩
    refine secondLargestAtom_le_of_exists_except hk (op (σ_x i₀) (σ_y i₀)) fun z hz ↦ ?_
    obtain ⟨π, hval, hop_eq⟩ := hperm z
    have hπ₀ : π i₀ ≠ i₀ := fun h0 ↦ hz (by have := hop_eq i₀; rw [h0] at this; exact this.symm)
    simpa [hval, hσ_x, hσ_y] using sum_mul_perm_le_runnerUp_of_ne hk hx_anti hy_anti π hπ₀

/-- Quasigroup rearrangement inequality for probability laws: under any quasigroup operation on
a carrier of cardinality at least `2`, the fiber convolution of two probability laws is a
probability law whose smallest atom is at least the anti-aligned pairing and whose
second-largest atom is at most the runner-up pairing. -/
theorem add_rearrangement {Q : Type*} [Fintype Q] {op : Q → Q → Q}
    (hop : IsQuasigroupOp op) (hk : 2 ≤ Fintype.card Q) {μ ν : Q → ℝ}
    (hμ : μ ∈ probSimplex Q) (hν : ν ∈ probSimplex Q) :
    opConv op μ ν ∈ probSimplex Q ∧
      addAntiAligned (sortedAtoms μ) (sortedAtoms ν) ≤ smallestAtom (opConv op μ ν) ∧
      secondLargestAtom (opConv op μ ν) ≤ addRunnerUp (sortedAtoms μ) (sortedAtoms ν) := by
  have h := opConv_rearrangement hop hk μ ν
  exact ⟨opConv_mem_probSimplex op hμ hν, h.1, h.2.2⟩

private lemma addRunnerUp_le_capRoot_of_antitone {k : ℕ} (hk : 2 ≤ k)
    {x y : Fin k → ℝ} (hx_anti : Antitone x) (hx_body : x ∈ body (Fin k))
    (hy_anti : Antitone y) (hy_body : y ∈ body (Fin k)) :
    addRunnerUp x y ≤ capRoot k := by
  have hx_prob := mem_probSimplex_iff.mp (mem_probSimplex_of_mem_body hx_body)
  have hy_prob := mem_probSimplex_iff.mp (mem_probSimplex_of_mem_body hy_body)
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, hk⟩
  let S₂ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1)
  have hx_rem : ∑ i ∈ S₂, x i = 1 - x i₀ - x i₁ := by
    have hsp := sum_fin_split_two hk x
    rw [hx_prob.2] at hsp
    dsimp [i₀, i₁, S₂]; linarith
  have htail_le : ∑ i ∈ S₂, x i * y i ≤ (1 - x i₀ - x i₁) * y i₁ := by
    rw [← hx_rem, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact mul_le_mul_of_nonneg_left (hy_anti (show (1 : ℕ) ≤ i.1 by omega)) (hx_prob.1 i)
  have hB_step1 : addRunnerUp x y ≤ y i₁ + x i₁ * (y i₀ - y i₁) := by
    rw [addRunnerUp_eq_of_two_le hk]
    have hexp : x i₀ * y i₁ + x i₁ * y i₀ + (1 - x i₀ - x i₁) * y i₁ =
        y i₁ + x i₁ * (y i₀ - y i₁) := by ring
    dsimp [i₀, i₁, S₂] at htail_le hexp
    linarith
  have hy1_le_y0 : y i₁ ≤ y i₀ := hy_anti (show (0 : ℕ) ≤ 1 by omega)
  have hx1_cap : x i₁ ≤ capRoot k := by
    have hc := secondLargestAtom_le_capRoot (by simpa using hk) hx_body
    rwa [Fintype.card_fin, secondLargestAtom_eq_of_antitone hk hx_anti] at hc
  have hy1_cap : y i₁ ≤ capRoot k := by
    have hc := secondLargestAtom_le_capRoot (by simpa using hk) hy_body
    rwa [Fintype.card_fin, secondLargestAtom_eq_of_antitone hk hy_anti] at hc
  have hy0_sharp : y i₀ ≤ sharpComp k (y i₁) := by
    have hc := largestAtom_le_sharpComp_secondLargestAtom (by simpa using hk) hy_body
    rwa [Fintype.card_fin, largestAtom_eq_of_antitone (by omega) hy_anti,
      secondLargestAtom_eq_of_antitone hk hy_anti] at hc
  have hT_pos : 0 < capRoot k := (capRoot_mem_Ioo hk).1
  have hB_step2 :
      y i₁ + x i₁ * (y i₀ - y i₁) ≤ y i₁ + capRoot k * (sharpComp k (y i₁) - y i₁) := by
    have h1 := mul_le_mul_of_nonneg_right hx1_cap (sub_nonneg.mpr hy1_le_y0)
    have h2 := mul_le_mul_of_nonneg_left (show y i₀ - y i₁ ≤ sharpComp k (y i₁) - y i₁ by linarith)
      hT_pos.le
    linarith
  set t := y i₁
  set T := capRoot k
  let b : ℝ := t / T
  have hb0 : 0 ≤ b := div_nonneg (hy_prob.1 i₁) hT_pos.le
  have ha0 : 0 ≤ 1 - b := sub_nonneg.mpr ((div_le_one hT_pos).mpr hy1_cap)
  have hcomb : b * T = t := div_mul_cancel₀ t hT_pos.ne'
  have hpsi_conc : b * psi k T ≤ psi k t := by
    have hc := (concaveOn_psi hk).2 ⟨le_rfl, zero_le_one⟩ (capRoot_mem_Icc k) ha0 hb0
      (sub_add_cancel 1 b)
    have hc' : (1 - b) * psi k 0 + b * psi k T ≤ psi k ((1 - b) * 0 + b * T) := hc
    simpa [hcomb, psi_zero] using hc'
  have hk2 : 0 ≤ (k : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk; linarith
  have hcap_conc : b ≤ capFunc k t := by
    have h1 : b * capFunc k T ≤ capFunc k t := by
      rw [capFunc_eq, capFunc_eq]
      have hmul := mul_le_mul_of_nonneg_left hpsi_conc hk2
      linarith [hcomb]
    rwa [capFunc_capRoot hk, mul_one] at h1
  have ht_le_T_cap : t ≤ T * capFunc k t := by
    have := mul_le_mul_of_nonneg_left hcap_conc hT_pos.le
    linarith [hcomb]
  have hB_step3 : t + T * (sharpComp k t - t) ≤ T := by
    have hsharp : sharpComp k t - t = 1 - capFunc k t := by linarith [capFunc_add_sharpComp k t]
    rw [hsharp]; linarith
  exact hB_step1.trans (hB_step2.trans hB_step3)

/-- Pairing-cap bound: for any two members `μ, ν ∈ body Q` on a carrier of cardinality at least
`2`, the runner-up pairing of their sorted atoms is at most `capRoot (Fintype.card Q)`. -/
theorem addRunnerUp_le_capRoot {Q : Type*} [Fintype Q] (hk : 2 ≤ Fintype.card Q)
    {μ ν : Q → ℝ} (hμ : μ ∈ body Q) (hν : ν ∈ body Q) :
    addRunnerUp (sortedAtoms μ) (sortedAtoms ν) ≤ capRoot (Fintype.card Q) :=
  addRunnerUp_le_capRoot_of_antitone hk (antitone_sortedAtoms μ)
    (sortedAtoms_mem_body_iff.mpr hμ) (antitone_sortedAtoms ν)
    (sortedAtoms_mem_body_iff.mpr hν)

/-! ## Tangent lower bounds and crossing -/

/-- Linear tangent lower bound `x_1 * tangentBottom y + ∑_{i ≥ 2} x_i * tangentCoeff y i`
for `addAntiAligned x y - psi k (addRunnerUp x y)` (zero when `k < 2`). -/
noncomputable def tangentBound {k : ℕ} (x y : Fin k → ℝ) : ℝ :=
  if hk : 2 ≤ k then
    x ⟨1, hk⟩ * tangentBottom y +
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1), x i * tangentCoeff y i
  else 0

theorem tangentBound_def {k : ℕ} :
    tangentBound (k := k) = fun x y : Fin k → ℝ ↦
      if hk : 2 ≤ k then
        x ⟨1, hk⟩ * tangentBottom y +
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1), x i * tangentCoeff y i
      else 0 := by rfl

theorem tangentBound_eq_of_two_le {k : ℕ} (hk : 2 ≤ k) (x y : Fin k → ℝ) :
    tangentBound x y =
      x ⟨1, hk⟩ * tangentBottom y +
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1), x i * tangentCoeff y i := by
  simp [tangentBound, hk]

/-- First tangent bound: for sorted members `x, y ∈ body (Fin k)` (`2 ≤ k`),
`addAntiAligned x y - psi k (addRunnerUp x y)` is bounded below by `tangentBound x y`. -/
theorem addAntiAligned_sub_psi_addRunnerUp_ge_left {k : ℕ} (hk : 2 ≤ k)
    {x y : Fin k → ℝ} (hx_anti : Antitone x) (hx_body : x ∈ body (Fin k))
    (hy_anti : Antitone y) (hy_body : y ∈ body (Fin k)) :
    tangentBound x y ≤ addAntiAligned x y - psi k (addRunnerUp x y) := by
  have hx_s := mem_probSimplex_of_mem_body hx_body
  have hy_s := mem_probSimplex_of_mem_body hy_body
  have hx_prob := mem_probSimplex_iff.mp hx_s
  have hy_prob := mem_probSimplex_iff.mp hy_s
  have hB_nn : 0 ≤ addRunnerUp x y := addRunnerUp_nonneg hx_prob.1 hy_prob.1
  have hB_le_one : addRunnerUp x y ≤ 1 :=
    (addRunnerUp_le_capRoot_of_antitone hk hx_anti hx_body hy_anti hy_body).trans
      (capRoot_le_one k)
  let i₁ : Fin k := ⟨1, hk⟩
  let S₂ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1)
  have htan : psi k (addRunnerUp x y) ≤
      psi k (y i₁) + psiDeriv k (y i₁) * (addRunnerUp x y - y i₁) :=
    psi_le_add_psiDeriv hk ⟨hB_nn, hB_le_one⟩ (mem_Icc_of_mem_probSimplex hy_s i₁)
  have hy_floor : psi k (y i₁) ≤ y ⟨k - 1, by omega⟩ := by
    have hb := (mem_body_iff.mp hy_body).2
    rwa [Fintype.card_fin, secondLargestAtom_eq_of_antitone hk hy_anti,
      smallestAtom_eq_of_antitone (by omega) hy_anti] at hb
  have hx_rem : ∑ i ∈ S₂, x i = 1 - x ⟨0, by omega⟩ - x ⟨1, hk⟩ := by
    have hsp := sum_fin_split_two hk x; rw [hx_prob.2] at hsp; dsimp [S₂]; linarith
  have hA_split :
      addAntiAligned x y =
        x ⟨0, by omega⟩ * y ⟨k - 1, by omega⟩ + x ⟨1, hk⟩ * y ⟨k - 2, by omega⟩ +
          ∑ i ∈ S₂, x i * y i.rev := by
    rw [addAntiAligned_eq, sum_fin_split_two hk (fun i ↦ x i * y i.rev),
      fin_rev_zero (by omega), fin_rev_one hk]
  have hB_split :
      addRunnerUp x y = x ⟨0, by omega⟩ * y i₁ + x ⟨1, hk⟩ * y ⟨0, by omega⟩ +
        ∑ i ∈ S₂, x i * y i :=
    addRunnerUp_eq_of_two_le hk x y
  have hsum_C :
      (∑ i ∈ S₂, x i * tangentCoeff y i) =
        (∑ i ∈ S₂, x i * y i.rev) - (∑ i ∈ S₂, x i) * y ⟨k - 1, by omega⟩ +
          psiDeriv k (y i₁) * ((∑ i ∈ S₂, x i) * y i₁ - ∑ i ∈ S₂, x i * y i) := by
    have hc :
        (∑ i ∈ S₂, x i * tangentCoeff y i) =
          ∑ i ∈ S₂, (x i * y i.rev - x i * y ⟨k - 1, by omega⟩ +
            psiDeriv k (y i₁) * (x i * y i₁ - x i * y i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [tangentCoeff_eq_of_two_le hk]; ring
    rw [hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hU_expand :
      tangentBound x y =
        addAntiAligned x y - y ⟨k - 1, by omega⟩ -
          psiDeriv k (y i₁) * (addRunnerUp x y - y i₁) := by
    rw [tangentBound_eq_of_two_le hk, tangentBottom_eq_of_two_le hk]
    change x ⟨1, hk⟩ * ((y ⟨k - 2, by omega⟩ - y ⟨k - 1, by omega⟩) -
        psiDeriv k (y i₁) * (y ⟨0, by omega⟩ - y i₁)) + ∑ i ∈ S₂, x i * tangentCoeff y i = _
    rw [hsum_C, hx_rem, hA_split, hB_split]
    ring
  linarith

/-- Second tangent bound: interchanging `x` and `y` bounds
`addAntiAligned x y - psi k (addRunnerUp x y)` below by `tangentBound y x`. -/
theorem addAntiAligned_sub_psi_addRunnerUp_ge_right {k : ℕ} (hk : 2 ≤ k)
    {x y : Fin k → ℝ} (hx_anti : Antitone x) (hx_body : x ∈ body (Fin k))
    (hy_anti : Antitone y) (hy_body : y ∈ body (Fin k)) :
    tangentBound y x ≤ addAntiAligned x y - psi k (addRunnerUp x y) := by
  rw [addAntiAligned_comm, addRunnerUp_comm]
  exact addAntiAligned_sub_psi_addRunnerUp_ge_left hk hy_anti hy_body hx_anti hx_body

private lemma psi_pos_of_mem_Ioo {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < psi k t := by
  have hk1 : 0 < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk; linarith
  have hpow : (1 - t) ^ k < (1 - t) ^ 1 :=
    pow_lt_pow_right_of_lt_one₀ (sub_pos.mpr ht.2) (by linarith [ht.1]) (by omega)
  rw [psi_eq]
  exact div_pos (by simpa using sub_pos.mpr hpow) hk1

/-- Crossing lemma (maximum form): for any two sorted members `x, y ∈ body (Fin k)` (`4 ≤ k`),
at least one of the two linear tangent lower bounds `tangentBound x y`, `tangentBound y x` is
nonnegative. -/
theorem max_tangentBound_nonneg {k : ℕ} (hk : 4 ≤ k)
    {x y : Fin k → ℝ} (hx_anti : Antitone x) (hx_body : x ∈ body (Fin k))
    (hy_anti : Antitone y) (hy_body : y ∈ body (Fin k)) :
    0 ≤ max (tangentBound x y) (tangentBound y x) := by
  have hk2 : 2 ≤ k := by omega
  by_contra hneg
  have hU1 : tangentBound x y < 0 := lt_of_not_ge fun h ↦ hneg (h.trans (le_max_left _ _))
  have hU2 : tangentBound y x < 0 := lt_of_not_ge fun h ↦ hneg (h.trans (le_max_right _ _))
  have hlower :
      ∀ {a b : Fin k → ℝ}, Antitone a → a ∈ body (Fin k) → Antitone b → b ∈ body (Fin k) →
        a ⟨1, hk2⟩ * tangentBottom b + psi k (a ⟨1, hk2⟩) * tangentCoeffSum b ≤
          tangentBound a b := by
    intro a b ha_anti ha_body hb_anti hb_body
    let S₂ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1)
    have ha_floor : ∀ i ∈ S₂, psi k (a ⟨1, hk2⟩) ≤ a i := fun i _ ↦ by
      have hb_min := (mem_body_iff.mp ha_body).2
      rw [Fintype.card_fin, secondLargestAtom_eq_of_antitone hk2 ha_anti] at hb_min
      exact hb_min.trans (smallestAtom_le a i)
    have hsum_le :
        psi k (a ⟨1, hk2⟩) * tangentCoeffSum b ≤ ∑ i ∈ S₂, a i * tangentCoeff b i := by
      have hb_sum := (mem_probSimplex_iff.mp (mem_probSimplex_of_mem_body hb_body)).2
      rw [← sum_tangentCoeff_eq_tangentCoeffSum hk2 hb_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi2 : 2 ≤ i.1 := by simpa [S₂] using hi
      exact mul_le_mul_of_nonneg_right (ha_floor i hi) (tangentCoeff_nonneg hk hb_anti hb_body hi2)
    rw [tangentBound_eq_of_two_le hk2]; linarith
  have hI1 := (hlower hx_anti hx_body hy_anti hy_body).trans_lt hU1
  have hI2 := (hlower hy_anti hy_body hx_anti hx_body).trans_lt hU2
  have hJ1 : 0 ≤ y ⟨1, hk2⟩ * tangentBottom y + psi k (y ⟨1, hk2⟩) * tangentCoeffSum y := by
    simpa [singleMemberMargin_eq_of_two_le hk2] using singleMemberMargin_nonneg hk hy_anti hy_body
  have hJ2 : 0 ≤ x ⟨1, hk2⟩ * tangentBottom x + psi k (x ⟨1, hk2⟩) * tangentCoeffSum x := by
    simpa [singleMemberMargin_eq_of_two_le hk2] using singleMemberMargin_nonneg hk hx_anti hx_body
  have hx₂_pos : 0 < x ⟨1, hk2⟩ := by
    refine lt_of_le_of_ne ((mem_probSimplex_iff.mp (mem_probSimplex_of_mem_body hx_body)).1 _)
      fun h0 ↦ ?_
    rw [← h0, zero_mul, zero_add, psi_zero, zero_mul] at hI1; exact lt_irrefl 0 hI1
  have hy₂_pos : 0 < y ⟨1, hk2⟩ := by
    refine lt_of_le_of_ne ((mem_probSimplex_iff.mp (mem_probSimplex_of_mem_body hy_body)).1 _)
      fun h0 ↦ ?_
    rw [← h0, zero_mul, zero_add, psi_zero, zero_mul] at hI2; exact lt_irrefl 0 hI2
  have hcross :
      ∀ {a b : Fin k → ℝ}, Antitone a → a ∈ body (Fin k) → Antitone b → b ∈ body (Fin k) →
        0 < a ⟨1, hk2⟩ → 0 < b ⟨1, hk2⟩ →
        a ⟨1, hk2⟩ * tangentBottom b + psi k (a ⟨1, hk2⟩) * tangentCoeffSum b < 0 →
        0 ≤ b ⟨1, hk2⟩ * tangentBottom b + psi k (b ⟨1, hk2⟩) * tangentCoeffSum b →
        psi k (a ⟨1, hk2⟩) * b ⟨1, hk2⟩ < a ⟨1, hk2⟩ * psi k (b ⟨1, hk2⟩) := by
    intro a b ha_anti ha_body hb_anti hb_body ha₂_pos hb₂_pos hI hJ
    set a₂ := a ⟨1, hk2⟩
    set b₂ := b ⟨1, hk2⟩
    have ha₂_lt : a₂ < 1 := by
      have hc := secondLargestAtom_le_capRoot (by simpa using hk2) ha_body
      rw [Fintype.card_fin, secondLargestAtom_eq_of_antitone hk2 ha_anti] at hc
      exact hc.trans_lt (capRoot_mem_Ioo hk2).2
    have hb₂_lt : b₂ < 1 := by
      have hc := secondLargestAtom_le_capRoot (by simpa using hk2) hb_body
      rw [Fintype.card_fin, secondLargestAtom_eq_of_antitone hk2 hb_anti] at hc
      exact hc.trans_lt (capRoot_mem_Ioo hk2).2
    have hsumC_nn : 0 ≤ tangentCoeffSum b := by
      have hb_sum := (mem_probSimplex_iff.mp (mem_probSimplex_of_mem_body hb_body)).2
      rw [← sum_tangentCoeff_eq_tangentCoeffSum hk2 hb_sum]
      refine Finset.sum_nonneg fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact tangentCoeff_nonneg hk hb_anti hb_body hi
    have hpa_pos : 0 < psi k a₂ := psi_pos_of_mem_Ioo hk2 ⟨ha₂_pos, ha₂_lt⟩
    have hpb_pos : 0 < psi k b₂ := psi_pos_of_mem_Ioo hk2 ⟨hb₂_pos, hb₂_lt⟩
    have hnegTb_pos : 0 < -tangentBottom b := by
      by_contra hle
      have : 0 ≤ a₂ * tangentBottom b + psi k a₂ * tangentCoeffSum b :=
        add_nonneg (mul_nonneg ha₂_pos.le (by linarith)) (mul_nonneg hpa_pos.le hsumC_nn)
      linarith
    have hmul_I := mul_lt_mul_of_pos_left
      (show psi k a₂ * tangentCoeffSum b < a₂ * (-tangentBottom b) by linarith) hpb_pos
    have hmul_J := mul_le_mul_of_nonneg_left
      (show b₂ * (-tangentBottom b) ≤ psi k b₂ * tangentCoeffSum b by linarith) hpa_pos.le
    exact lt_of_mul_lt_mul_right
      (show (psi k a₂ * b₂) * (-tangentBottom b) < (a₂ * psi k b₂) * (-tangentBottom b) by
        linarith) hnegTb_pos.le
  linarith [hcross hx_anti hx_body hy_anti hy_body hx₂_pos hy₂_pos hI1 hJ1,
    hcross hy_anti hy_body hx_anti hx_body hy₂_pos hx₂_pos hI2 hJ2]

/-- Crossing inequality: for any two sorted members `x, y ∈ body (Fin k)` (`4 ≤ k`),
`psi k (addRunnerUp x y) ≤ addAntiAligned x y`. -/
theorem psi_addRunnerUp_le_addAntiAligned {k : ℕ} (hk : 4 ≤ k)
    {x y : Fin k → ℝ} (hx_anti : Antitone x) (hx_body : x ∈ body (Fin k))
    (hy_anti : Antitone y) (hy_body : y ∈ body (Fin k)) :
    psi k (addRunnerUp x y) ≤ addAntiAligned x y := by
  have hk2 : 2 ≤ k := by omega
  have hmax := max_tangentBound_nonneg hk hx_anti hx_body hy_anti hy_body
  have hge := max_le
    (addAntiAligned_sub_psi_addRunnerUp_ge_left hk2 hx_anti hx_body hy_anti hy_body)
    (addAntiAligned_sub_psi_addRunnerUp_ge_right hk2 hx_anti hx_body hy_anti hy_body)
  linarith

/-! ## Ordinary quasigroup and addition gate closure -/

/-- Ordinary quasigroup gate closure: for every quasigroup operation `op` on a finite carrier `Q`
of cardinality at least `4`, fiber convolution `opConv op` preserves `body Q`. -/
theorem opConv_mem_body_of_isQuasigroupOp {Q : Type*} [Fintype Q] {op : Q → Q → Q}
    (hop : IsQuasigroupOp op) (hk : 4 ≤ Fintype.card Q)
    {μ ν : Q → ℝ} (hμ : μ ∈ body Q) (hν : ν ∈ body Q) :
    opConv op μ ν ∈ body Q := by
  have hk2 : 2 ≤ Fintype.card Q := by omega
  have hμ_s := mem_probSimplex_of_mem_body hμ
  have hν_s := mem_probSimplex_of_mem_body hν
  obtain ⟨hp_prob, hA_le, h2_le_B⟩ := add_rearrangement hop hk2 hμ_s hν_s
  rw [mem_body_iff]
  refine ⟨hp_prob, ?_⟩
  have hcross := psi_addRunnerUp_le_addAntiAligned hk (antitone_sortedAtoms μ)
    (sortedAtoms_mem_body_iff.mpr hμ) (antitone_sortedAtoms ν) (sortedAtoms_mem_body_iff.mpr hν)
  have hB_cap := addRunnerUp_le_capRoot hk2 hμ hν
  have hp2_nn := (secondLargestAtom_mem_Icc hp_prob).1
  have hmono := monotoneOn_psi_capRoot hk ⟨hp2_nn, h2_le_B.trans hB_cap⟩
    ⟨hp2_nn.trans h2_le_B, hB_cap⟩ h2_le_B
  exact (hmono.trans hcross).trans hA_le

/-- Multiplicative convolution on any finite `Quasigroup` of cardinality at least `4` preserves
`body Q`. -/
theorem mulConv_mem_body_of_quasigroup {Q : Type*} [Fintype Q] [Quasigroup Q]
    (hk : 4 ≤ Fintype.card Q) {μ ν : Q → ℝ} (hμ : μ ∈ body Q) (hν : ν ∈ body Q) :
    mulConv μ ν ∈ body Q := by
  rw [mulConv_def]
  exact opConv_mem_body_of_isQuasigroupOp (Quasigroup.isQuasigroupOp Q) hk hμ hν

/-- Additive convolution on any finite `AddGroup` of cardinality at least `4` preserves
`body G`. -/
theorem addConv_mem_body_of_addGroup {G : Type*} [Fintype G] [AddGroup G]
    (hk : 4 ≤ Fintype.card G) {μ ν : G → ℝ} (hμ : μ ∈ body G) (hν : ν ∈ body G) :
    addConv μ ν ∈ body G := by
  rw [addConv_def]
  exact opConv_mem_body_of_isQuasigroupOp (AddGroup.isQuasigroupOp G) hk hμ hν

/-- Additive convolution on any finite `AddCommGroup` of cardinality at least `4` preserves
`body G`. -/
theorem addConv_mem_body {G : Type*} [Fintype G] [AddCommGroup G]
    (hk : 4 ≤ Fintype.card G) {μ ν : G → ℝ} (hμ : μ ∈ body G) (hν : ν ∈ body G) :
    addConv μ ν ∈ body G :=
  addConv_mem_body_of_addGroup hk hμ hν

end Papers.arxiv_2608_00081

end
