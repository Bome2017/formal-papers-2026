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

public import Papers.arxiv_2607_20135.GroupStability
public import Papers.arxiv_2607_20135.LamplighterRep

import Mathlib.Tactic.FinCases

/-!
# Linear Lower Bound on the Stability Radius of the Lamplighter Group

Explicit Pauli-block partial representations establishing a linear lower bound on the
Hilbert–Schmidt stability radius of the lamplighter group
$\Gamma = \mathbb{Z}/2 \wr \mathbb{Z}$ (`SimpleGraph.LamplighterGroup`), formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `wordBall_lampStdGen_bounds`, `natAbs_right_le_of_mem_wordBall`,
  `natAbs_le_of_mem_support_wordBall`: walker position and lamp support bounds for elements in
  `Group.wordBall lampStdGen R`.
- `pauliX`, `pauliZ`, `hsNorm_lie_pauliX_pauliZ_sq`: Pauli involution matrices and the exact
  commutator identity $\|[X, Z]\|_{\mathrm{HS}}^2 = 4$.
- `blockFlipMat`, `blockShiftMat`, `blockFlipUnitary`, `blockShiftUnitary`, `blockConjUnitary`,
  `commute_blockConjUnitary_of_natAbs_le`, `hsNorm_lie_blockFlip_conj_two_mul_sq`:
  $8m \times 8m$ Pauli-block unitaries ($m \ge 1$) whose $T$-conjugates commute within separation
  $m$ and satisfy $\|[A, T^{2m} A T^{-2m}]\|_{\mathrm{HS}} = \sqrt{2}$.
- `prodWindow`, `lampPartialHom`, `localDefect_lampPartialHom_eq_zero`,
  `le_globalDefect_lampPartialHom`, `stabilityRate_lampStdGen_eq_zero`,
  `le_stabilityRadius_lampStdGen`: partial homomorphism on the $R = \lfloor m / 4 \rfloor$ word
  ball with vanishing local defect, global defect $\ge \sqrt{2} / (8m + 4)$, vanishing stability
  rate, and radius lower bound $m / 4 + 1 \le \mathrm{SRad}_\Gamma^S((8m + 4) / \sqrt{2})$.
- `stabilityRadius_lamplighter_mul_ge_one`, `stabilityRadius_lamplighter_mul_pos`,
  `stabilityRadius_lamplighter_asymptoticLeENat_linear`,
  `stabilityRadius_asymptoticLeENat_linear_of_closure_eq_top`,
  `stabilityRadius_mul_linear_lower_of_closure_eq_top`,
  `stabilityRadius_lamplighter_coarseGrowth_linear`,
  `stabilityRadius_coarseGrowth_linear_of_closure_eq_top`: purely multiplicative and
  coarse-growth linear lower bounds on the stability radius for `lampStdGen` and for any finite
  generating set $S$ over all $t > 0$.

## Source correspondence

- `main_v1.tex` (`arXiv:2607.20135v1`):
  - Appendix A (`\label{sec:linear-lower-bound}`, Proposition A.1 `\label{prop:linear-lower-bound}`,
    lines 1799–1931): all declarations in this module, including the purely multiplicative
    linear lower bound $\mathrm{SRad}_\Gamma^S(t) \succeq t$ over all $t > 0$ under positive
    radii $r \ge 1$ (`\label{def:SRad}`, lines 1684–1699).

## Formalization notes

- In `arXiv:2607.20135v1`, Appendix A (line 1852) writes `\|[X, Z]\|_{\mathrm{HS}}^2 = 2` for
  the $2 \times 2$ Pauli matrices $X, Z$; the true normalized Hilbert–Schmidt norm squared is
  `\|[X, Z]\|_{\mathrm{HS}}^2 = 4` (`hsNorm_lie_pauliX_pauliZ_sq`), because $[X, Z] = 2 X Z$ and
  $\|X Z\|_{\mathrm{HS}}^2 = 1$. On line 1857, the block average over $4m$ blocks of size $2$
  with $2m$ commutator blocks gives $(2m / 4m) \cdot 4 = 2$
  (`hsNorm_lie_blockFlip_conj_two_mul_sq`), so the resulting value $2$ on line 1859 is exact.
-/

public section

namespace Papers.arxiv_2607_20135

open scoped Pointwise Function

/-! ### 1. Word-Ball Support and Position Bounds -/

section WordBallBounds

private lemma mult_zmod2_cases (a : Multiplicative (ZMod 2)) :
    a = 1 ∨ a = Multiplicative.ofAdd (1 : ZMod 2) := by
  have hx : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hx (Multiplicative.toAdd a) with h0 | h1
  · left; exact Multiplicative.toAdd.injective (by simpa using h0)
  · right; exact Multiplicative.toAdd.injective (by simpa using h1)

/-- Every element `g` in `Group.wordBall lampStdGen R` has walker coordinate `|g.right.toAdd| ≤ R`
and every active lamp coordinate `j : ℤ` in `[-R, R]`. -/
theorem wordBall_lampStdGen_bounds {inst : DecidableEq SimpleGraph.LamplighterGroup} {R : ℕ}
    {g : SimpleGraph.LamplighterGroup}
    (hg : g ∈ @Group.wordBall _ _ inst lampStdGen R) :
    (Multiplicative.toAdd g.right).natAbs ≤ R ∧
      ∀ j : ℤ, (g.left : Multiplicative ℤ → Multiplicative (ZMod 2))
        (Multiplicative.ofAdd j) ≠ 1 → j.natAbs ≤ R := by
  let _ : DecidableEq SimpleGraph.LamplighterGroup := inst
  induction R generalizing g with
  | zero =>
    rw [Group.wordBall_zero, Finset.mem_singleton] at hg
    subst hg
    exact ⟨by simp, fun _ hj ↦ False.elim (hj rfl)⟩
  | succ R ih =>
    rw [Group.wordBall_add, Finset.mem_mul] at hg
    rcases hg with ⟨x, hx, s, hs, rfl⟩
    obtain ⟨hx_pos, hx_supp⟩ := ih hx
    rw [Group.wordBall_one, Group.mem_symmUnitFinset_iff] at hs
    simp only [mem_lampStdGen_iff] at hs
    have hs_cases : s = 1 ∨ s = lampGenA ∨ s = lampGenT ∨ s = SimpleGraph.lamplighterStepNeg := by
      rcases hs with (rfl | rfl) | (hinvA | hinvT) | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · right; left; exact (inv_inv s).symm.trans (by rw [hinvA, lampGenA_inv])
      · right; right; right; exact (inv_inv s).symm.trans (by rw [hinvT, ← lampGenT_inv])
      · exact Or.inl rfl
    rcases hs_cases with rfl | rfl | rfl | rfl
    · simpa using ⟨Nat.le_succ_of_le hx_pos, fun j hj ↦ Nat.le_succ_of_le (hx_supp j hj)⟩
    · refine ⟨?_, fun j hj ↦ ?_⟩
      · change (Multiplicative.toAdd (x.right * lampGenA.right)).natAbs ≤ R + 1
        rw [lampGenA_right, mul_one]
        exact Nat.le_succ_of_le hx_pos
      · rw [RestrictedWreathProduct.mul_left_apply] at hj
        have hne : (x.left : Multiplicative ℤ → Multiplicative (ZMod 2))
              (Multiplicative.ofAdd j) ≠ 1 ∨
            (lampGenA.left : Multiplicative ℤ → Multiplicative (ZMod 2))
              (x.right⁻¹ • Multiplicative.ofAdd j) ≠ 1 := by
          by_contra hboth
          push Not at hboth
          exact hj (by rw [hboth.1, hboth.2, mul_one])
        rcases hne with hxj | hsj
        · exact Nat.le_succ_of_le (hx_supp j hxj)
        · rw [lampGenA_left] at hsj
          have hcoord : x.right⁻¹ • Multiplicative.ofAdd j = (1 : Multiplicative ℤ) := by
            by_contra hne1
            exact hsj (RestrictedBase.single_apply_of_ne hne1 _)
          have heq_j : j = Multiplicative.toAdd x.right := by
            have hadd := congr_arg Multiplicative.toAdd hcoord
            rw [smul_eq_mul, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_one] at hadd
            omega
          rw [heq_j]
          exact Nat.le_succ_of_le hx_pos
    · refine ⟨?_, fun j hj ↦ ?_⟩
      · change (Multiplicative.toAdd (x.right * lampGenT.right)).natAbs ≤ R + 1
        rw [lampGenT_right, toAdd_mul, toAdd_ofAdd]
        omega
      · rw [RestrictedWreathProduct.mul_left_apply, lampGenT_left] at hj
        have hj' : (x.left : Multiplicative ℤ → Multiplicative (ZMod 2))
            (Multiplicative.ofAdd j) ≠ 1 := by simpa using hj
        exact Nat.le_succ_of_le (hx_supp j hj')
    · refine ⟨?_, fun j hj ↦ ?_⟩
      · change (Multiplicative.toAdd (x.right * SimpleGraph.lamplighterStepNeg.right)).natAbs ≤
          R + 1
        rw [SimpleGraph.lamplighterStepNeg_right, toAdd_mul, toAdd_ofAdd]
        omega
      · rw [RestrictedWreathProduct.mul_left_apply, SimpleGraph.lamplighterStepNeg_left] at hj
        have hj' : (x.left : Multiplicative ℤ → Multiplicative (ZMod 2))
            (Multiplicative.ofAdd j) ≠ 1 := by simpa using hj
        exact Nat.le_succ_of_le (hx_supp j hj')

/-- Every `g ∈ Group.wordBall lampStdGen R` satisfies
`(Multiplicative.toAdd g.right).natAbs ≤ R`. -/
theorem natAbs_right_le_of_mem_wordBall {inst : DecidableEq SimpleGraph.LamplighterGroup}
    {R : ℕ} {g : SimpleGraph.LamplighterGroup}
    (hg : g ∈ @Group.wordBall _ _ inst lampStdGen R) :
    (Multiplicative.toAdd g.right).natAbs ≤ R :=
  (wordBall_lampStdGen_bounds hg).1

/-- Every coordinate `z ∈ g.left.support` of `g ∈ Group.wordBall lampStdGen R` satisfies
`(Multiplicative.toAdd z).natAbs ≤ R`. -/
theorem natAbs_le_of_mem_support_wordBall {inst : DecidableEq SimpleGraph.LamplighterGroup}
    {R : ℕ} {g : SimpleGraph.LamplighterGroup}
    (hg : g ∈ @Group.wordBall _ _ inst lampStdGen R)
    {z : Multiplicative ℤ} (hz : z ∈ g.left.support) : (Multiplicative.toAdd z).natAbs ≤ R := by
  rw [RestrictedBase.mem_support_iff] at hz
  have hz' : (g.left : Multiplicative ℤ → Multiplicative (ZMod 2))
      (Multiplicative.ofAdd (Multiplicative.toAdd z)) ≠ 1 := by simpa using hz
  exact (wordBall_lampStdGen_bounds hg).2 (Multiplicative.toAdd z) hz'

end WordBallBounds

/-! ### 2. Pauli Matrices and Block Unitary Counterexamples -/

section PauliBlockMatrices

open scoped _root_.Matrix

/-- The Pauli $X$ matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Definitional unfolding of `pauliX`. -/
lemma pauliX_def : pauliX = !![0, 1; 1, 0] := by rfl

/-- The Pauli $Z$ matrix $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Definitional unfolding of `pauliZ`. -/
lemma pauliZ_def : pauliZ = !![1, 0; 0, -1] := by rfl

/-- `pauliX` is self-adjoint. -/
@[simp] theorem pauliX_conjTranspose : pauliXᴴ = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def]

/-- `pauliZ` is self-adjoint. -/
@[simp] theorem pauliZ_conjTranspose : pauliZᴴ = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_def]

/-- `pauliX * pauliX = 1`. -/
@[simp] theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliX_def, _root_.Matrix.mul_apply, Fin.sum_univ_two]

/-- `pauliX ^ 2 = 1`. -/
@[simp] theorem pauliX_sq : pauliX ^ 2 = 1 := by rw [sq, pauliX_mul_self]

/-- `pauliZ * pauliZ = 1`. -/
@[simp] theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliZ_def, _root_.Matrix.mul_apply, Fin.sum_univ_two]

/-- `pauliZ ^ 2 = 1`. -/
@[simp] theorem pauliZ_sq : pauliZ ^ 2 = 1 := by rw [sq, pauliZ_mul_self]

/-- `pauliX` is a unitary $2 \times 2$ matrix. -/
theorem pauliX_mem_unitary : pauliX ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [_root_.Unitary.mem_iff, _root_.Matrix.star_eq_conjTranspose, pauliX_conjTranspose,
    pauliX_mul_self]
  exact ⟨rfl, rfl⟩

/-- `pauliZ` is a unitary $2 \times 2$ matrix. -/
theorem pauliZ_mem_unitary : pauliZ ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [_root_.Unitary.mem_iff, _root_.Matrix.star_eq_conjTranspose, pauliZ_conjTranspose,
    pauliZ_mul_self]
  exact ⟨rfl, rfl⟩

/-- Explicit entrywise form of the commutator `⁅pauliX, pauliZ⁆`. -/
theorem lie_pauliX_pauliZ : ⁅pauliX, pauliZ⁆ = !![0, -2; 2, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [Ring.lie_def, _root_.Matrix.sub_apply, _root_.Matrix.mul_apply, Fin.sum_univ_two,
        pauliX_def, pauliZ_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num

/-- Exact squared normalized Hilbert–Schmidt norm `Matrix.hsNorm ⁅pauliX, pauliZ⁆ ^ 2 = 4`. -/
theorem hsNorm_lie_pauliX_pauliZ_sq : Matrix.hsNorm ⁅pauliX, pauliZ⁆ ^ 2 = 4 := by
  rw [Matrix.hsNorm_sq_eq_sum_sum_norm_sq, lie_pauliX_pauliZ]
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- Index equivalence `(Fin (4 * m) × Fin 2) ≃ Fin (8 * m)` for Pauli-block matrices. -/
def blockEquiv (m : ℕ) : Fin (4 * m) × Fin 2 ≃ Fin (8 * m) :=
  finProdFinEquiv.trans (finCongr (by ring))

/-- Definitional unfolding of `blockEquiv`. -/
lemma blockEquiv_def (m : ℕ) : blockEquiv m = finProdFinEquiv.trans (finCongr (by ring)) := by rfl

private noncomputable def reindexMat (m : ℕ) :
    Matrix (Fin (4 * m) × Fin 2) (Fin (4 * m) × Fin 2) ℂ ≃ₐ[ℂ]
      Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ :=
  _root_.Matrix.reindexAlgEquiv ℂ ℂ (blockEquiv m)

private lemma reindexMat_apply (m : ℕ)
    (M : Matrix (Fin (4 * m) × Fin 2) (Fin (4 * m) × Fin 2) ℂ) (i j : Fin (8 * m)) :
    reindexMat m M i j = M ((blockEquiv m).symm i) ((blockEquiv m).symm j) := rfl

private lemma reindexMat_star (m : ℕ)
    (M : Matrix (Fin (4 * m) × Fin 2) (Fin (4 * m) × Fin 2) ℂ) :
    star (reindexMat m M) = reindexMat m (star M) := by
  ext i j; simp only [_root_.Matrix.star_apply, reindexMat_apply]

private lemma reindexMat_lie (m : ℕ)
    (M N : Matrix (Fin (4 * m) × Fin 2) (Fin (4 * m) × Fin 2) ℂ) :
    ⁅reindexMat m M, reindexMat m N⁆ = reindexMat m ⁅M, N⁆ := by
  simp only [Ring.lie_def, map_sub, map_mul]

private lemma reindexMat_mem_unitary {m : ℕ}
    {M : Matrix (Fin (4 * m) × Fin 2) (Fin (4 * m) × Fin 2) ℂ}
    (hM : M ∈ unitary (Matrix (Fin (4 * m) × Fin 2) (Fin (4 * m) × Fin 2) ℂ)) :
    reindexMat m M ∈ unitary (Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ) := by
  rw [_root_.Unitary.mem_iff] at hM ⊢
  rw [reindexMat_star, ← map_mul, ← map_mul, hM.1, hM.2, map_one]
  exact ⟨rfl, rfl⟩

private def blockDiagMat (m : ℕ) (B : Fin (4 * m) → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (4 * m) × Fin 2) (Fin (4 * m) × Fin 2) ℂ :=
  fun p q ↦ if p.1 = q.1 then B p.1 p.2 q.2 else 0

private lemma blockDiagMat_mul (m : ℕ) (B₁ B₂ : Fin (4 * m) → Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagMat m B₁ * blockDiagMat m B₂ = blockDiagMat m (fun r ↦ B₁ r * B₂ r) := by
  ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
  rw [_root_.Matrix.mul_apply, Fintype.sum_prod_type]
  dsimp only [blockDiagMat]
  by_cases h : r₁ = r₂
  · subst h
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'), _root_.Matrix.mul_apply,
      Finset.sum_eq_single r₁]
    · simp
    · intro r _ hr; simp [hr.symm]
    · intro hr; exact absurd (Finset.mem_univ _) hr
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hr : r₁ = r
    · subst hr; simp [h]
    · simp [hr]

private lemma blockDiagMat_one (m : ℕ) : blockDiagMat m (fun _ ↦ 1) = 1 := by
  ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
  by_cases hr : r₁ = r₂ <;> by_cases hc : c₁ = c₂ <;>
    simp [blockDiagMat, _root_.Matrix.one_apply, hr, hc]

private lemma blockDiagMat_star (m : ℕ) (B : Fin (4 * m) → Matrix (Fin 2) (Fin 2) ℂ) :
    star (blockDiagMat m B) = blockDiagMat m (fun r ↦ star (B r)) := by
  ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
  rw [_root_.Matrix.star_apply]
  dsimp only [blockDiagMat]
  by_cases hr : r₁ = r₂
  · subst hr; simp [_root_.Matrix.star_apply]
  · simp [hr, eq_comm]

private lemma blockDiagMat_lie (m : ℕ) (B₁ B₂ : Fin (4 * m) → Matrix (Fin 2) (Fin 2) ℂ) :
    ⁅blockDiagMat m B₁, blockDiagMat m B₂⁆ = blockDiagMat m (fun r ↦ ⁅B₁ r, B₂ r⁆) := by
  rw [Ring.lie_def, blockDiagMat_mul, blockDiagMat_mul]
  ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
  dsimp only [blockDiagMat, _root_.Matrix.sub_apply]
  split_ifs <;> simp [Ring.lie_def]

private lemma blockDiagMat_mem_unitary (m : ℕ) (B : Fin (4 * m) → Matrix (Fin 2) (Fin 2) ℂ)
    (hB : ∀ r, B r ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
    blockDiagMat m B ∈ unitary (Matrix (Fin (4 * m) × Fin 2) (Fin (4 * m) × Fin 2) ℂ) := by
  rw [_root_.Unitary.mem_iff, blockDiagMat_star, blockDiagMat_mul, blockDiagMat_mul,
    ← blockDiagMat_one]
  refine ⟨congr_arg (blockDiagMat m) (funext fun r ↦ (_root_.Unitary.mem_iff.mp (hB r)).1),
    congr_arg (blockDiagMat m) (funext fun r ↦ (_root_.Unitary.mem_iff.mp (hB r)).2)⟩

private lemma hsNorm_reindexMat_blockDiagMat_sq (m : ℕ)
    (B : Fin (4 * m) → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.hsNorm (reindexMat m (blockDiagMat m B)) ^ 2 =
      (4 * m : ℝ)⁻¹ * ∑ r : Fin (4 * m), Matrix.hsNorm (B r) ^ 2 := by
  rw [Matrix.hsNorm_sq_eq_sum_sum_norm_sq]
  have hsum : ∑ i : Fin (8 * m), ∑ j : Fin (8 * m),
      ‖reindexMat m (blockDiagMat m B) i j‖ ^ 2 =
      ∑ r : Fin (4 * m), 2 * Matrix.hsNorm (B r) ^ 2 := by
    simp_rw [reindexMat_apply]
    rw [Fintype.sum_equiv (blockEquiv m).symm _ (fun p ↦ ∑ j : Fin (8 * m),
        ‖blockDiagMat m B p ((blockEquiv m).symm j)‖ ^ 2) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    have hinner (c₁ : Fin 2) : (∑ j : Fin (8 * m),
        ‖blockDiagMat m B (r₁, c₁) ((blockEquiv m).symm j)‖ ^ 2) =
        ∑ c₂ : Fin 2, ‖B r₁ c₁ c₂‖ ^ 2 := by
      rw [Fintype.sum_equiv (blockEquiv m).symm _
        (fun q ↦ ‖blockDiagMat m B (r₁, c₁) q‖ ^ 2) (fun _ ↦ rfl),
        Fintype.sum_prod_type, Finset.sum_eq_single r₁]
      · simp [blockDiagMat]
      · intro r₂ _ hr₂; simp [blockDiagMat, hr₂.symm]
      · intro hr; exact absurd (Finset.mem_univ _) hr
    calc ∑ c₁ : Fin 2, ∑ j : Fin (8 * m),
          ‖blockDiagMat m B (r₁, c₁) ((blockEquiv m).symm j)‖ ^ 2
        = ∑ c₁ : Fin 2, ∑ c₂ : Fin 2, ‖B r₁ c₁ c₂‖ ^ 2 :=
            Finset.sum_congr rfl fun c₁ _ ↦ hinner c₁
      _ = 2 * Matrix.hsNorm (B r₁) ^ 2 := by
            rw [Matrix.hsNorm_sq_eq_sum_sum_norm_sq (B r₁)]; ring
  rw [hsum, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
    push_cast
    ring

private def kronOne (m : ℕ) (U : Matrix (Fin (4 * m)) (Fin (4 * m)) ℂ) :
    Matrix (Fin (4 * m) × Fin 2) (Fin (4 * m) × Fin 2) ℂ :=
  fun p q ↦ if p.2 = q.2 then U p.1 q.1 else 0

private lemma kronOne_mul (m : ℕ) (U V : Matrix (Fin (4 * m)) (Fin (4 * m)) ℂ) :
    kronOne m (U * V) = kronOne m U * kronOne m V := by
  ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
  rw [_root_.Matrix.mul_apply, Fintype.sum_prod_type]
  dsimp only [kronOne]
  by_cases hc : c₁ = c₂
  · subst hc
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'), _root_.Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single c₁]
    · simp
    · intro c _ hne; simp [hne.symm]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hc)]
    refine (Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_).symm
    by_cases hc1 : c₁ = c
    · subst hc1; simp [hc]
    · simp [hc1]

private lemma kronOne_one (m : ℕ) : kronOne m 1 = 1 := by
  ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
  by_cases hr : r₁ = r₂ <;> by_cases hc : c₁ = c₂ <;>
    simp [kronOne, _root_.Matrix.one_apply, hr, hc]

private lemma kronOne_star (m : ℕ) (U : Matrix (Fin (4 * m)) (Fin (4 * m)) ℂ) :
    star (kronOne m U) = kronOne m (star U) := by
  ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
  rw [_root_.Matrix.star_apply]
  dsimp only [kronOne]
  by_cases hc : c₁ = c₂
  · subst hc; simp [_root_.Matrix.star_apply]
  · simp [hc, eq_comm]

private lemma kronOne_mem_unitary {m : ℕ} {U : Matrix (Fin (4 * m)) (Fin (4 * m)) ℂ}
    (hU : U ∈ unitary (Matrix (Fin (4 * m)) (Fin (4 * m)) ℂ)) :
    kronOne m U ∈ unitary (Matrix (Fin (4 * m) × Fin 2) (Fin (4 * m) × Fin 2) ℂ) := by
  rw [_root_.Unitary.mem_iff] at hU ⊢
  rw [kronOne_star, ← kronOne_mul, ← kronOne_mul, hU.1, hU.2, kronOne_one]
  exact ⟨rfl, rfl⟩

/-- The $r$-th $2 \times 2$ diagonal block of the counterexample operator $A$: $X$ on $[0, m)$,
$I_2$ on $[m, 2m)$, $Z$ on $[2m, 3m)$, and $I_2$ on $[3m, 4m)$. -/
def blockDiagEntry (m : ℕ) (r : Fin (4 * m)) : Matrix (Fin 2) (Fin 2) ℂ :=
  if r.1 < m then pauliX else if 2 * m ≤ r.1 ∧ r.1 < 3 * m then pauliZ else 1

/-- Definitional unfolding of `blockDiagEntry`. -/
lemma blockDiagEntry_def (m : ℕ) (r : Fin (4 * m)) :
    blockDiagEntry m r =
      if r.1 < m then pauliX else if 2 * m ≤ r.1 ∧ r.1 < 3 * m then pauliZ else 1 := by rfl

private lemma blockDiagEntry_mem_unitary (m : ℕ) (r : Fin (4 * m)) :
    blockDiagEntry m r ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [blockDiagEntry_def]; split_ifs
  · exact pauliX_mem_unitary
  · exact pauliZ_mem_unitary
  · exact one_mem _

private lemma blockDiagEntry_mul_self (m : ℕ) (r : Fin (4 * m)) :
    blockDiagEntry m r * blockDiagEntry m r = 1 := by
  rw [blockDiagEntry_def]; split_ifs <;> simp

/-- The $8m \times 8m$ Pauli-block involution matrix $A = \bigoplus_{r \in \mathbb{Z}/4m} B_r$. -/
noncomputable def blockFlipMat (m : ℕ) : Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ :=
  reindexMat m (blockDiagMat m (blockDiagEntry m))

/-- Definitional unfolding of `blockFlipMat`. -/
lemma blockFlipMat_def (m : ℕ) :
    blockFlipMat m = _root_.Matrix.reindex (blockEquiv m) (blockEquiv m)
      (fun p q ↦ if p.1 = q.1 then blockDiagEntry m p.1 p.2 q.2 else 0) := by rfl

private lemma blockFlipMat_eq (m : ℕ) :
    blockFlipMat m = reindexMat m (blockDiagMat m (blockDiagEntry m)) := by rfl

/-- The $8m \times 8m$ block cyclic shift matrix $T = C_{4m, 1} \otimes I_2$. -/
noncomputable def blockShiftMat (m : ℕ) : Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ :=
  reindexMat m (kronOne m (cyclicShiftMatrix (4 * m) 1))

/-- Definitional unfolding of `blockShiftMat`. -/
lemma blockShiftMat_def (m : ℕ) :
    blockShiftMat m = _root_.Matrix.reindex (blockEquiv m) (blockEquiv m)
      (fun p q ↦ if p.2 = q.2 then cyclicShiftMatrix (4 * m) 1 p.1 q.1 else 0) := by rfl

private lemma blockShiftMat_eq (m : ℕ) :
    blockShiftMat m = reindexMat m (kronOne m (cyclicShiftMatrix (4 * m) 1)) := by rfl

/-- `blockFlipMat m * blockFlipMat m = 1`. -/
@[simp] theorem blockFlipMat_mul_self (m : ℕ) : blockFlipMat m * blockFlipMat m = 1 := by
  rw [blockFlipMat_eq, ← map_mul, blockDiagMat_mul,
    show (fun r ↦ blockDiagEntry m r * blockDiagEntry m r) = fun _ ↦ 1 from
      funext (blockDiagEntry_mul_self m),
    blockDiagMat_one, map_one]

/-- `blockFlipMat m ^ 2 = 1`. -/
@[simp] theorem blockFlipMat_sq (m : ℕ) : blockFlipMat m ^ 2 = 1 := by
  rw [sq, blockFlipMat_mul_self]

/-- `blockFlipMat m` is unitary. -/
theorem blockFlipMat_mem_unitary (m : ℕ) :
    blockFlipMat m ∈ unitary (Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ) :=
  reindexMat_mem_unitary (blockDiagMat_mem_unitary m _ (blockDiagEntry_mem_unitary m))

/-- `blockShiftMat m` is unitary. -/
theorem blockShiftMat_mem_unitary (m : ℕ) :
    blockShiftMat m ∈ unitary (Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ) :=
  reindexMat_mem_unitary (kronOne_mem_unitary (cyclicShiftMatrix_mem_unitary (4 * m) 1))

/-- `blockFlipMat m` packaged as an element of `unitary (Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ)`. -/
noncomputable def blockFlipUnitary (m : ℕ) : unitary (Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ) :=
  ⟨blockFlipMat m, blockFlipMat_mem_unitary m⟩

/-- Definitional unfolding of `blockFlipUnitary`. -/
lemma blockFlipUnitary_def (m : ℕ) :
    blockFlipUnitary m = ⟨blockFlipMat m, blockFlipMat_mem_unitary m⟩ := by rfl

/-- Coercion of `blockFlipUnitary m` to a matrix. -/
@[simp] theorem coe_blockFlipUnitary (m : ℕ) :
    (blockFlipUnitary m : Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ) = blockFlipMat m := by rfl

/-- `blockFlipUnitary m ^ 2 = 1`. -/
@[simp] theorem blockFlipUnitary_sq (m : ℕ) : blockFlipUnitary m ^ 2 = 1 :=
  Subtype.ext (blockFlipMat_sq m)

/-- `blockShiftMat m` packaged as an element of `unitary (Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ)`. -/
noncomputable def blockShiftUnitary (m : ℕ) : unitary (Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ) :=
  ⟨blockShiftMat m, blockShiftMat_mem_unitary m⟩

/-- Definitional unfolding of `blockShiftUnitary`. -/
lemma blockShiftUnitary_def (m : ℕ) :
    blockShiftUnitary m = ⟨blockShiftMat m, blockShiftMat_mem_unitary m⟩ := by rfl

/-- Coercion of `blockShiftUnitary m` to a matrix. -/
@[simp] theorem coe_blockShiftUnitary (m : ℕ) :
    (blockShiftUnitary m : Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ) = blockShiftMat m := by rfl

/-- The $i$-th shifted conjugate $A_i = T^i A T^{-i}$ in
`unitary (Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ)`. -/
noncomputable def blockConjUnitary (m : ℕ) (i : ℤ) :
    unitary (Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ) :=
  blockShiftUnitary m ^ i * blockFlipUnitary m * blockShiftUnitary m ^ (-i)

/-- Definitional unfolding of `blockConjUnitary`. -/
lemma blockConjUnitary_def (m : ℕ) (i : ℤ) :
    blockConjUnitary m i =
      blockShiftUnitary m ^ i * blockFlipUnitary m * blockShiftUnitary m ^ (-i) := by rfl

/-- At `i = 0`, `blockConjUnitary m 0 = blockFlipUnitary m`. -/
@[simp] theorem blockConjUnitary_zero (m : ℕ) : blockConjUnitary m 0 = blockFlipUnitary m := by
  simp [blockConjUnitary_def]

/-- Every shifted conjugate `blockConjUnitary m i` squares to `1`. -/
@[simp] theorem blockConjUnitary_sq (m : ℕ) (i : ℤ) : blockConjUnitary m i ^ 2 = 1 := by
  rw [blockConjUnitary_def, sq, zpow_neg]
  calc blockShiftUnitary m ^ i * blockFlipUnitary m * (blockShiftUnitary m ^ i)⁻¹ *
        (blockShiftUnitary m ^ i * blockFlipUnitary m * (blockShiftUnitary m ^ i)⁻¹)
      = blockShiftUnitary m ^ i * (blockFlipUnitary m * blockFlipUnitary m) *
          (blockShiftUnitary m ^ i)⁻¹ := by group
    _ = 1 := by rw [← sq, blockFlipUnitary_sq, mul_one, mul_inv_cancel]

/-- Conjugating `blockConjUnitary m j` by `blockShiftUnitary m ^ k` yields
`blockConjUnitary m (j + k)`. -/
theorem blockShiftUnitary_zpow_conj_blockConjUnitary (m : ℕ) (k j : ℤ) :
    blockShiftUnitary m ^ k * blockConjUnitary m j * (blockShiftUnitary m ^ k)⁻¹ =
      blockConjUnitary m (j + k) := by
  rw [blockConjUnitary_def, blockConjUnitary_def]
  have h1 : blockShiftUnitary m ^ k * blockShiftUnitary m ^ j = blockShiftUnitary m ^ (j + k) := by
    rw [← zpow_add, add_comm]
  have h2 : blockShiftUnitary m ^ (-j) * (blockShiftUnitary m ^ k)⁻¹ =
      blockShiftUnitary m ^ (-(j + k)) := by
    rw [← zpow_neg, ← zpow_add]; congr 1; omega
  calc blockShiftUnitary m ^ k *
        (blockShiftUnitary m ^ j * blockFlipUnitary m * blockShiftUnitary m ^ (-j)) *
        (blockShiftUnitary m ^ k)⁻¹
      = (blockShiftUnitary m ^ k * blockShiftUnitary m ^ j) * blockFlipUnitary m *
          (blockShiftUnitary m ^ (-j) * (blockShiftUnitary m ^ k)⁻¹) := by group
    _ = blockShiftUnitary m ^ (j + k) * blockFlipUnitary m *
          blockShiftUnitary m ^ (-(j + k)) := by rw [h1, h2]

private def rotShift {n : ℕ} (hn : 0 < n) (i : ℤ) (r : Fin n) : Fin n :=
  ⟨(((r.1 : ℤ) - i) % (n : ℤ)).toNat, by
    have hn0 : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hnn : 0 ≤ ((r.1 : ℤ) - i) % (n : ℤ) := Int.emod_nonneg _ hn0
    have hlt : ((r.1 : ℤ) - i) % (n : ℤ) < (n : ℤ) :=
      Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hn)
    omega⟩

private lemma rotShift_val {n : ℕ} (hn : 0 < n) (i : ℤ) (r : Fin n) :
    ((rotShift hn i r).1 : ℤ) = ((r.1 : ℤ) - i) % (n : ℤ) := by
  have hn0 : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hn0)

private lemma rotShift_zero {n : ℕ} (hn : 0 < n) (r : Fin n) : rotShift hn 0 r = r := by
  apply Fin.ext
  have hr : ((rotShift hn 0 r).1 : ℤ) = (r.1 : ℤ) := by
    rw [rotShift_val, sub_zero, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r.2)]
  exact_mod_cast hr

private lemma rotShift_add {n : ℕ} (hn : 0 < n) (i j : ℤ) (r : Fin n) :
    rotShift hn (i + j) r = rotShift hn j (rotShift hn i r) := by
  apply Fin.ext
  have h : ((rotShift hn (i + j) r).1 : ℤ) = ((rotShift hn j (rotShift hn i r)).1 : ℤ) := by
    rw [rotShift_val, rotShift_val, rotShift_val, Int.emod_sub_emod, sub_sub]
  exact_mod_cast h

private lemma rotShift_neg_cancel {n : ℕ} (hn : 0 < n) (i : ℤ) (r : Fin n) :
    rotShift hn (-i) (rotShift hn i r) = r := by
  rw [← rotShift_add, add_neg_cancel, rotShift_zero]

private lemma rotShift_cancel_neg {n : ℕ} (hn : 0 < n) (i : ℤ) (r : Fin n) :
    rotShift hn i (rotShift hn (-i) r) = r := by
  rw [← rotShift_add, neg_add_cancel, rotShift_zero]

private def rotMat {n : ℕ} (hn : 0 < n) (i : ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  fun r₁ r₂ ↦ if r₂ = rotShift hn i r₁ then 1 else 0

private lemma rotMat_zero {n : ℕ} (hn : 0 < n) : rotMat hn 0 = 1 := by
  ext r₁ r₂
  rw [rotMat, rotShift_zero, _root_.Matrix.one_apply]
  by_cases h : r₁ = r₂ <;> simp [h, eq_comm]

private lemma rotMat_add {n : ℕ} (hn : 0 < n) (i j : ℤ) :
    rotMat hn (i + j) = rotMat hn i * rotMat hn j := by
  ext r₁ r₃
  rw [_root_.Matrix.mul_apply, Finset.sum_eq_single (rotShift hn i r₁)]
  · dsimp only [rotMat]
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'), one_mul, rotShift_add]
  · intro r _ hr; simp [rotMat, hr]
  · intro hr; exact absurd (Finset.mem_univ _) hr

private lemma rotMat_one {n : ℕ} (hn : 0 < n) : rotMat hn 1 = cyclicShiftMatrix n 1 := by
  ext r₁ r₂
  rw [rotMat, cyclicShiftMatrix_apply, Circle.coe_one]
  by_cases h1 : r₁.1 = 0
  · have hrot : (rotShift hn 1 r₁).1 = n - 1 := by
      have hz : ((rotShift hn 1 r₁).1 : ℤ) = (n : ℤ) - 1 := by
        rw [rotShift_val, h1, Nat.cast_zero, zero_sub]
        have hn1 : (-1 : ℤ) = (n - 1 : ℤ) + (-1) * (n : ℤ) := by ring
        rw [hn1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    have hiff : r₂.1 + 1 = n ↔ r₂ = rotShift hn 1 r₁ := by rw [Fin.ext_iff, hrot]; omega
    simp [h1, hiff]
  · have hrot : (rotShift hn 1 r₁).1 = r₁.1 - 1 := by
      have hz : ((rotShift hn 1 r₁).1 : ℤ) = (r₁.1 : ℤ) - 1 := by
        rw [rotShift_val, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    have hiff : r₂.1 + 1 = r₁.1 ↔ r₂ = rotShift hn 1 r₁ := by rw [Fin.ext_iff, hrot]; omega
    simp [h1, hiff]

private lemma rotMat_neg_one {n : ℕ} (hn : 0 < n) :
    rotMat hn (-1) = star (cyclicShiftMatrix n 1) := by
  rw [← rotMat_one hn]
  ext r₁ r₂
  rw [_root_.Matrix.star_apply, rotMat, rotMat]
  have hiff : r₂ = rotShift hn (-1) r₁ ↔ r₁ = rotShift hn 1 r₂ :=
    ⟨fun h ↦ by rw [h, rotShift_cancel_neg], fun h ↦ by rw [h, rotShift_neg_cancel]⟩
  by_cases h : r₁ = rotShift hn 1 r₂
  · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd (hiff.mpr h) h'),
      ite_eq_left_iff.mpr (fun h' ↦ absurd h h'), star_one]
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd (hiff.mp h') h),
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), star_zero]

private lemma coe_blockShiftUnitary_zpow {m : ℕ} (hm : 1 ≤ m) (i : ℤ) :
    ((blockShiftUnitary m ^ i : unitary (Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ)) :
        Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ) =
      reindexMat m (kronOne m (rotMat (by omega : 0 < 4 * m) i)) := by
  have hn : 0 < 4 * m := by omega
  induction i using Int.induction_on with
  | zero =>
    rw [zpow_zero, OneMemClass.coe_one, rotMat_zero, kronOne_one, map_one]
  | succ k ih =>
    rw [zpow_add, zpow_one, Submonoid.coe_mul, ih, coe_blockShiftUnitary, blockShiftMat_eq,
      ← rotMat_one hn, ← map_mul, ← kronOne_mul, ← rotMat_add hn]
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Submonoid.coe_mul, ih]
    have hinv : ((blockShiftUnitary m)⁻¹ : unitary _).1 =
        reindexMat m (kronOne m (rotMat hn (-1))) := by
      change star (blockShiftMat m) = _
      rw [blockShiftMat_eq, reindexMat_star, kronOne_star, rotMat_neg_one hn]
    rw [hinv, ← map_mul, ← kronOne_mul, ← rotMat_add hn]

private lemma coe_blockConjUnitary {m : ℕ} (hm : 1 ≤ m) (i : ℤ) :
    (blockConjUnitary m i : Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ) =
      reindexMat m
        (blockDiagMat m fun r ↦ blockDiagEntry m (rotShift (by omega : 0 < 4 * m) i r)) := by
  have hn : 0 < 4 * m := by omega
  rw [blockConjUnitary_def, Submonoid.coe_mul, Submonoid.coe_mul, coe_blockShiftUnitary_zpow hm i,
    coe_blockShiftUnitary_zpow hm (-i), coe_blockFlipUnitary, blockFlipMat_eq,
    ← map_mul, ← map_mul]
  congr 1
  ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
  have hleft (r : Fin (4 * m)) (c : Fin 2) :
      (kronOne m (rotMat hn i) * blockDiagMat m (blockDiagEntry m)) (r₁, c₁) (r, c) =
        if r = rotShift hn i r₁ then blockDiagEntry m r c₁ c else 0 := by
    rw [_root_.Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (rotShift hn i r₁)]
    · rw [Finset.sum_eq_single c₁]
      · dsimp only [kronOne, rotMat, blockDiagMat]
        rw [ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'),
          ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'), one_mul]
        by_cases hr : r = rotShift hn i r₁
        · subst hr
          rw [ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h')]
        · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h'.symm hr),
            ite_eq_right_iff.mpr (fun h' ↦ absurd h' hr)]
      · intro c' _ hc'
        dsimp only [kronOne]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hc'), zero_mul]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · intro r' _ hr'; refine Finset.sum_eq_zero fun c' _ ↦ ?_
      dsimp only [kronOne, rotMat]
      rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hr')]
      split_ifs <;> simp
    · intro hr; exact absurd (Finset.mem_univ _) hr
  rw [_root_.Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (rotShift hn i r₁)]
  · rw [Finset.sum_eq_single c₂]
    · rw [hleft, ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h')]
      have hiff : r₂ = rotShift hn (-i) (rotShift hn i r₁) ↔ r₁ = r₂ := by
        rw [rotShift_neg_cancel, eq_comm]
      dsimp only [kronOne, rotMat, blockDiagMat]
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h')]
      by_cases h12 : r₁ = r₂
      · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd (hiff.mpr h12) h'),
          ite_eq_left_iff.mpr (fun h' ↦ absurd h12 h'), mul_one]
      · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd (hiff.mp h') h12),
          ite_eq_right_iff.mpr (fun h' ↦ absurd h' h12), mul_zero]
    · intro c _ hc
      dsimp only [kronOne]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc), mul_zero]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · intro r _ hr; refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [hleft, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hr), zero_mul]
  · intro hr; exact absurd (Finset.mem_univ _) hr

/-- When `1 ≤ m` and `(i - j).natAbs ≤ m`, the $T$-conjugates `blockConjUnitary m i` and
`blockConjUnitary m j` commute. -/
theorem commute_blockConjUnitary_of_natAbs_le {m : ℕ} (hm : 1 ≤ m) {i j : ℤ}
    (hij : (i - j).natAbs ≤ m) : Commute (blockConjUnitary m i) (blockConjUnitary m j) := by
  have hn : 0 < 4 * m := by omega
  rw [commute_iff_eq]
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_blockConjUnitary hm i, coe_blockConjUnitary hm j,
    ← map_mul, ← map_mul, blockDiagMat_mul, blockDiagMat_mul]
  congr 1; apply congr_arg (blockDiagMat m); funext r
  let r₁ := rotShift hn i r
  let r₂ := rotShift hn j r
  have hr₂ : r₂ = rotShift hn (j - i) r₁ := by
    dsimp only [r₁, r₂]; rw [← rotShift_add]; congr 1; omega
  have hr₂_val : (r₂.1 : ℤ) = ((r₁.1 : ℤ) - (j - i)) % (4 * m : ℤ) := by
    rw [hr₂, rotShift_val]; push_cast; rfl
  have hk_bd : -(m : ℤ) ≤ -(j - i) ∧ -(j - i) ≤ (m : ℤ) := by omega
  have hr₁_lt : (r₁.1 : ℤ) < 4 * m := by exact_mod_cast r₁.2
  have hcomm_block : Commute (blockDiagEntry m r₁) (blockDiagEntry m r₂) := by
    dsimp only [blockDiagEntry]
    by_cases h1 : r₁.1 < m
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h1 h')]
      have hnotZ : ¬ (2 * m ≤ r₂.1 ∧ r₂.1 < 3 * m) := by
        rcases le_or_gt 0 ((r₁.1 : ℤ) - (j - i)) with hnn | hneg
        · have heq : (r₂.1 : ℤ) = (r₁.1 : ℤ) - (j - i) := by
            rw [hr₂_val, Int.emod_eq_of_lt hnn (by omega)]
          omega
        · have heq : (r₂.1 : ℤ) = (r₁.1 : ℤ) - (j - i) + 4 * m := by
            have hadd : (r₁.1 : ℤ) - (j - i) = (r₁.1 : ℤ) - (j - i) + 4 * m + (-1) * (4 * m) := by
              ring
            rw [hr₂_val]; nth_rw 1 [hadd]
            rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
          omega
      split_ifs
      · exact Commute.refl _
      · exact Commute.one_right _
    · by_cases h2 : 2 * m ≤ r₁.1 ∧ r₁.1 < 3 * m
      · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h1),
          ite_eq_left_iff.mpr (fun h' ↦ absurd h2 h')]
        have heq : (r₂.1 : ℤ) = (r₁.1 : ℤ) - (j - i) := by
          rw [hr₂_val, Int.emod_eq_of_lt (by omega) (by omega)]
        have hnotX : ¬ (r₂.1 < m) := by omega
        split_ifs
        · exact Commute.refl _
        · exact Commute.one_right _
      · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h1),
          ite_eq_right_iff.mpr (fun h' ↦ absurd h' h2)]
        exact Commute.one_left _
  exact hcomm_block.eq

/-- For `1 ≤ m` and `i.natAbs ≤ m`, `blockFlipMat m` commutes with `blockConjUnitary m i`. -/
theorem lie_blockFlipMat_conj_eq_zero {m : ℕ} (hm : 1 ≤ m) {i : ℤ} (hi : i.natAbs ≤ m) :
    ⁅blockFlipMat m, (blockConjUnitary m i : Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ)⁆ = 0 := by
  have hc := (commute_blockConjUnitary_of_natAbs_le hm (i := 0) (j := i) (by simpa)).eq
  have hc' := congr_arg Subtype.val hc
  simp only [blockConjUnitary_zero, Submonoid.coe_mul, coe_blockFlipUnitary] at hc'
  rw [Ring.lie_def, hc', sub_self]

/-- At shift `2 * m` (`m ≥ 1`),
`Matrix.hsNorm ⁅blockFlipMat m, (blockConjUnitary m (2 * m) : _)⁆ ^ 2 = 2`. -/
theorem hsNorm_lie_blockFlip_conj_two_mul_sq {m : ℕ} (hm : 1 ≤ m) :
    Matrix.hsNorm ⁅blockFlipMat m,
      (blockConjUnitary m (2 * m : ℤ) : Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ)⁆ ^ 2 = 2 := by
  have hn : 0 < 4 * m := by omega
  have hflip : blockFlipMat m = (blockConjUnitary m 0 : Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ) := by
    simp
  rw [hflip, coe_blockConjUnitary hm 0, coe_blockConjUnitary hm (2 * m : ℤ), reindexMat_lie,
    blockDiagMat_lie, hsNorm_reindexMat_blockDiagMat_sq]
  have hterm : ∀ r : Fin (4 * m),
      Matrix.hsNorm ⁅blockDiagEntry m (rotShift hn 0 r),
        blockDiagEntry m (rotShift hn (2 * m : ℤ) r)⁆ ^ 2 =
        if r.1 < m ∨ (2 * m ≤ r.1 ∧ r.1 < 3 * m) then 4 else 0 := fun r ↦ by
    rw [rotShift_zero]
    have hshift : ((rotShift hn (2 * m : ℤ) r).1 : ℤ) =
        if r.1 < 2 * m then (r.1 : ℤ) + 2 * m else (r.1 : ℤ) - 2 * m := by
      rw [rotShift_val]
      have hr_lt := r.2
      split_ifs with hr
      · have hmod : (r.1 : ℤ) - 2 * (m : ℤ) =
            ((r.1 : ℤ) + 2 * (m : ℤ)) + (-1) * (4 * (m : ℤ)) := by ring
        push_cast
        rw [hmod, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      · push_cast
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
    dsimp only [blockDiagEntry]
    by_cases h1 : r.1 < m
    · have hs1 : ¬ (rotShift hn (2 * m : ℤ) r).1 < m := by
        rw [ite_eq_left_iff.mpr (fun h' ↦ absurd (by omega) h')] at hshift; omega
      have hs2 : 2 * m ≤ (rotShift hn (2 * m : ℤ) r).1 ∧
          (rotShift hn (2 * m : ℤ) r).1 < 3 * m := by
        rw [ite_eq_left_iff.mpr (fun h' ↦ absurd (by omega) h')] at hshift; omega
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h1 h'),
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' hs1),
        ite_eq_left_iff.mpr (fun h' ↦ absurd hs2 h'),
        ite_eq_left_iff.mpr (fun h' ↦ absurd (Or.inl h1) h')]
      exact hsNorm_lie_pauliX_pauliZ_sq
    · by_cases h2 : 2 * m ≤ r.1 ∧ r.1 < 3 * m
      · have hs1 : (rotShift hn (2 * m : ℤ) r).1 < m := by
          rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' (by omega))] at hshift; omega
        rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h1),
          ite_eq_left_iff.mpr (fun h' ↦ absurd h2 h'),
          ite_eq_left_iff.mpr (fun h' ↦ absurd hs1 h'),
          ite_eq_left_iff.mpr (fun h' ↦ absurd (Or.inr h2) h')]
        rw [Ring.lie_def, ← neg_sub, Matrix.hsNorm_neg, ← Ring.lie_def]
        exact hsNorm_lie_pauliX_pauliZ_sq
      · have hor : ¬ (r.1 < m ∨ (2 * m ≤ r.1 ∧ r.1 < 3 * m)) := by omega
        rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hor),
          ite_eq_right_iff.mpr (fun h' ↦ absurd h' h1),
          ite_eq_right_iff.mpr (fun h' ↦ absurd h' h2)]
        by_cases hr2 : r.1 < 2 * m
        · have hs1 : ¬ (rotShift hn (2 * m : ℤ) r).1 < m := by
            rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hr2 h')] at hshift; omega
          have hs2 : ¬ (2 * m ≤ (rotShift hn (2 * m : ℤ) r).1 ∧
              (rotShift hn (2 * m : ℤ) r).1 < 3 * m) := by
            rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hr2 h')] at hshift; omega
          rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hs1),
            ite_eq_right_iff.mpr (fun h' ↦ absurd h' hs2),
            Ring.lie_def, sub_self, Matrix.hsNorm_zero]
          norm_num
        · have hs1 : ¬ (rotShift hn (2 * m : ℤ) r).1 < m := by
            rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hr2)] at hshift; omega
          have hs2 : ¬ (2 * m ≤ (rotShift hn (2 * m : ℤ) r).1 ∧
              (rotShift hn (2 * m : ℤ) r).1 < 3 * m) := by
            rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hr2)] at hshift; omega
          rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hs1),
            ite_eq_right_iff.mpr (fun h' ↦ absurd h' hs2),
            Ring.lie_def, sub_self, Matrix.hsNorm_zero]
          norm_num
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ if k < m ∨ (2 * m ≤ k ∧ k < 3 * m) then (4 : ℝ) else 0) (4 * m)]
  have hsum_val : (∑ k ∈ Finset.range (4 * m),
      if k < m ∨ (2 * m ≤ k ∧ k < 3 * m) then (4 : ℝ) else 0) = 8 * (m : ℝ) := by
    rw [show 4 * m = m + (m + (m + m)) by omega,
      Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
    have s1 : (∑ k ∈ Finset.range m,
        if k < m ∨ (2 * m ≤ k ∧ k < 3 * m) then (4 : ℝ) else 0) = 4 * (m : ℝ) := by
      have hc : ∀ k ∈ Finset.range m,
          (if k < m ∨ (2 * m ≤ k ∧ k < 3 * m) then (4 : ℝ) else 0) = 4 := fun k hk ↦ by
        rw [Finset.mem_range] at hk; exact ite_eq_left_iff.mpr (fun h' ↦ absurd (Or.inl hk) h')
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have s2 : (∑ k ∈ Finset.range m,
        if m + k < m ∨ (2 * m ≤ m + k ∧ m + k < 3 * m) then (4 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk; exact ite_eq_right_iff.mpr (fun h' ↦ absurd h' (by omega))
    have s3 : (∑ k ∈ Finset.range m,
        if m + (m + k) < m ∨ (2 * m ≤ m + (m + k) ∧ m + (m + k) < 3 * m) then (4 : ℝ) else 0) =
        4 * (m : ℝ) := by
      have hc : ∀ k ∈ Finset.range m,
          (if m + (m + k) < m ∨ (2 * m ≤ m + (m + k) ∧ m + (m + k) < 3 * m) then (4 : ℝ) else 0) =
            4 := fun k hk ↦ by
        rw [Finset.mem_range] at hk
        exact ite_eq_left_iff.mpr (fun h' ↦ absurd (Or.inr ⟨by omega, by omega⟩) h')
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have s4 : (∑ k ∈ Finset.range m,
        if m + (m + (m + k)) < m ∨ (2 * m ≤ m + (m + (m + k)) ∧ m + (m + (m + k)) < 3 * m) then
          (4 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk; exact ite_eq_right_iff.mpr (fun h' ↦ absurd h' (by omega))
    rw [s1, s2, s3, s4]; ring
  rw [hsum_val]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  field_simp
  norm_num

/-- At shift `2 * m` (`m ≥ 1`),
`Matrix.hsNorm ⁅blockFlipMat m, (blockConjUnitary m (2 * m) : _)⁆ = Real.sqrt 2`. -/
theorem hsNorm_lie_blockFlip_conj_two_mul {m : ℕ} (hm : 1 ≤ m) :
    Matrix.hsNorm ⁅blockFlipMat m,
      (blockConjUnitary m (2 * m : ℤ) : Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ)⁆ =
      Real.sqrt 2 := by
  rw [← hsNorm_lie_blockFlip_conj_two_mul_sq hm, Real.sqrt_sq (Matrix.hsNorm_nonneg _)]

end PauliBlockMatrices

/-! ### 3. Partial Homomorphism, Local Defect, and Global Defect Lower Bound -/

section PartialHomomorphism

open scoped _root_.Matrix

/-- Ordered product of shifted flip unitaries `blockConjUnitary m j` across the window
`symmWindow (2 * R)` for active coordinates of `f`. -/
noncomputable def prodWindow (m R : ℕ)
    (f : RestrictedBase (Multiplicative (ZMod 2)) (Multiplicative ℤ)) :
    unitary (Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ) := by
  classical
  exact ((symmWindow (2 * R)).sort (· ≤ ·) |>.map fun j ↦
    if (f : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd j) = 1
    then 1 else blockConjUnitary m j).prod

/-- Definitional unfolding of `prodWindow`. -/
lemma prodWindow_def (m R : ℕ)
    (f : RestrictedBase (Multiplicative (ZMod 2)) (Multiplicative ℤ)) :
    prodWindow m R f = ((symmWindow (2 * R)).sort (· ≤ ·) |>.map fun j ↦
      by classical exact
        if (f : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd j) = 1
        then 1 else blockConjUnitary m j).prod := by rfl

private lemma commute_if_blockConjUnitary {m : ℕ} (hm : 1 ≤ m) {s : Finset ℤ}
    (hs : ∀ i ∈ s, ∀ j ∈ s, (i - j).natAbs ≤ m)
    (g : ℤ → unitary (Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ))
    (hg : ∀ j ∈ s, g j = 1 ∨ g j = blockConjUnitary m j) :
    (s : Set ℤ).Pairwise (Commute on g) := by
  intro i hi j hj _
  rcases hg i hi with h1 | h1 <;> rcases hg j hj with h2 | h2
  · rw [Function.onFun, h1, h2]
  · rw [Function.onFun, h1]; exact Commute.one_left _
  · rw [Function.onFun, h2]; exact Commute.one_right _
  · rw [Function.onFun, h1, h2]
    exact commute_blockConjUnitary_of_natAbs_le hm (hs i hi j hj)

private lemma prodWindow_eq_noncommProd {m R : ℕ} (hm : 1 ≤ m) (hR : 4 * R ≤ m)
    (f : RestrictedBase (Multiplicative (ZMod 2)) (Multiplicative ℤ)) :
    prodWindow m R f = (symmWindow (2 * R)).noncommProd
      (fun j ↦ by classical exact
        if (f : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd j) = 1
        then 1 else blockConjUnitary m j)
      (commute_if_blockConjUnitary hm (fun i hi j hj ↦ by
        rw [mem_symmWindow_iff] at hi hj; push_cast at hi hj; omega) _ fun j _ ↦ by
          split_ifs <;> simp) := by
  classical
  rw [prodWindow_def]
  have hnodup := (symmWindow (2 * R)).sort_nodup (· ≤ ·)
  have hto : ((symmWindow (2 * R)).sort (· ≤ ·)).toFinset = symmWindow (2 * R) :=
    Finset.sort_toFinset _ _
  exact (Finset.noncommProd_toFinset _ _ (by
    rw [hto]
    exact commute_if_blockConjUnitary hm (fun i hi j hj ↦ by
      rw [mem_symmWindow_iff] at hi hj; push_cast at hi hj; omega) _ fun j _ ↦ by
        split_ifs <;> simp) hnodup).symm.trans (Finset.noncommProd_congr hto
          (fun _ _ ↦ rfl) _)

private lemma noncommProd_subset_of_eq_one {α β : Type*} [Monoid β]
    {s t : Finset α} (hst : t ⊆ s) (f : α → β)
    (comm : (s : Set α).Pairwise (Commute on f)) (hone : ∀ x ∈ s, x ∉ t → f x = 1) :
    s.noncommProd f comm =
      t.noncommProd f (comm.mono (Finset.coe_subset.mpr hst)) := by
  classical
  have hu : t ∪ (s \ t) = s := Finset.union_sdiff_of_subset hst
  have hdisj : Disjoint t (s \ t) := disjoint_sdiff_self_right
  have h1 : (s \ t).noncommProd f (comm.mono (Finset.coe_subset.mpr Finset.sdiff_subset)) = 1 := by
    rw [Finset.noncommProd_eq_pow_card _ _ _ (1 : β) fun x hx ↦
      hone x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2, one_pow]
  calc s.noncommProd f comm
      = (t ∪ (s \ t)).noncommProd f (by rw [hu]; exact comm) := Finset.noncommProd_congr hu.symm
          (fun _ _ ↦ rfl) _
    _ = t.noncommProd f (comm.mono (Finset.coe_subset.mpr hst)) *
          (s \ t).noncommProd f _ := Finset.noncommProd_union_of_disjoint hdisj f _
    _ = t.noncommProd f (comm.mono (Finset.coe_subset.mpr hst)) := by rw [h1, mul_one]

private lemma noncommProd_image_of_injOn {α β γ : Type*} [DecidableEq β]
    [Monoid γ] (s : Finset α) (e : α → β) (he : Set.InjOn e s) (g : β → γ)
    (comm : ((s.image e : Finset β) : Set β).Pairwise (Commute on g)) :
    (s.image e).noncommProd g comm =
      s.noncommProd (fun x ↦ g (e x)) (fun _ hx _ hy hxy ↦
        comm (Finset.mem_image_of_mem e hx) (Finset.mem_image_of_mem e hy)
          (fun h ↦ hxy (he hx hy h))) := by
  induction s using Finset.cons_induction with
  | empty =>
    exact (Finset.noncommProd_congr (Finset.image_empty e) (fun _ _ ↦ rfl) comm).trans
      ((Finset.noncommProd_empty g _).trans (Finset.noncommProd_empty (fun x ↦ g (e x)) _).symm)
  | @cons a s ha ih =>
    have hnot : e a ∉ s.image e := by
      rw [Finset.mem_image]
      rintro ⟨b, hb, hab⟩
      exact ha (he (Finset.mem_cons_of_mem hb) (Finset.mem_cons_self a s) hab ▸ hb)
    have himg : (Finset.cons a s ha).image e = Finset.cons (e a) (s.image e) hnot := by
      ext y; simp [Finset.mem_image, Finset.mem_cons, eq_comm]
    calc ((Finset.cons a s ha).image e).noncommProd g comm
        = (Finset.cons (e a) (s.image e) hnot).noncommProd g _ :=
            Finset.noncommProd_congr himg (fun _ _ ↦ rfl) comm
      _ = g (e a) * (s.image e).noncommProd g _ := Finset.noncommProd_cons _ _ _ hnot _
      _ = g (e a) * s.noncommProd (fun x ↦ g (e x)) _ := by
            congr 1
            exact ih (he.mono (Finset.coe_subset.mpr (Finset.subset_cons _))) _
      _ = (Finset.cons a s ha).noncommProd (fun x ↦ g (e x)) _ :=
            (Finset.noncommProd_cons s a (fun x ↦ g (e x)) ha _).symm

private lemma prodWindow_mul {m R : ℕ} (hm : 1 ≤ m) (hR : 4 * R ≤ m)
    (f₁ f₂ : RestrictedBase (Multiplicative (ZMod 2)) (Multiplicative ℤ)) :
    prodWindow m R (f₁ * f₂) = prodWindow m R f₁ * prodWindow m R f₂ := by
  classical
  rw [prodWindow_eq_noncommProd hm hR, prodWindow_eq_noncommProd hm hR,
    prodWindow_eq_noncommProd hm hR]
  let F₁ : ℤ → unitary (Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ) := fun j ↦
    if (f₁ : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd j) = 1
    then 1 else blockConjUnitary m j
  let F₂ : ℤ → unitary (Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ) := fun j ↦
    if (f₂ : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd j) = 1
    then 1 else blockConjUnitary m j
  have hprod : (fun j : ℤ ↦
      if ((f₁ * f₂ : RestrictedBase (Multiplicative (ZMod 2)) (Multiplicative ℤ)) :
          Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd j) = 1
      then (1 : unitary (Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ)) else blockConjUnitary m j) =
      F₁ * F₂ := by
    funext j
    rw [Pi.mul_apply]
    dsimp only [F₁, F₂]
    have hmul_app : ((f₁ * f₂ : RestrictedBase (Multiplicative (ZMod 2)) (Multiplicative ℤ)) :
        Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd j) =
        (f₁ : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd j) *
          (f₂ : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd j) := rfl
    rw [hmul_app]
    have hsq : blockConjUnitary m j * blockConjUnitary m j = 1 := by
      rw [← sq, blockConjUnitary_sq]
    have hmul1 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      decide
    have hne1 : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := by decide
    rcases mult_zmod2_cases
        ((f₁ : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd j)) with
      h1 | h1 <;>
      rcases mult_zmod2_cases
        ((f₂ : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd j)) with
      h2 | h2
    · rw [h1, h2, mul_one, ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'), one_mul]
    · rw [h1, h2, one_mul, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hne1),
        ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'), one_mul]
    · rw [h1, h2, mul_one, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hne1),
        ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'), mul_one]
    · rw [h1, h2, hmul1, ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'),
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' hne1), hsq]
  have hcomm_ij : ∀ i ∈ symmWindow (2 * R), ∀ j ∈ symmWindow (2 * R), (i - j).natAbs ≤ m :=
    fun i hi j hj ↦ by rw [mem_symmWindow_iff] at hi hj; push_cast at hi hj; omega
  have hcf1 := commute_if_blockConjUnitary hm hcomm_ij F₁ fun j _ ↦ by
    dsimp [F₁]; split_ifs <;> simp
  have hcf2 := commute_if_blockConjUnitary hm hcomm_ij F₂ fun j _ ↦ by
    dsimp [F₂]; split_ifs <;> simp
  have hcgf : (symmWindow (2 * R) : Set ℤ).Pairwise fun x y ↦ Commute (F₂ x) (F₁ y) := by
    intro x hx y hy _
    dsimp only [F₁, F₂]; split_ifs
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · exact commute_blockConjUnitary_of_natAbs_le hm (hcomm_ij x hx y hy)
  calc (symmWindow (2 * R)).noncommProd _ _
      = (symmWindow (2 * R)).noncommProd (F₁ * F₂) _ :=
          Finset.noncommProd_congr rfl (fun j _ ↦ congr_fun hprod j) _
    _ = (symmWindow (2 * R)).noncommProd F₁ hcf1 *
          (symmWindow (2 * R)).noncommProd F₂ hcf2 :=
          Finset.noncommProd_mul_distrib F₁ F₂ hcf1 hcf2 hcgf

private lemma prodWindow_shiftHom {m R : ℕ} (hm : 1 ≤ m) (hR : 4 * R ≤ m) {k : ℤ}
    (hk : k.natAbs ≤ R) (f : RestrictedBase (Multiplicative (ZMod 2)) (Multiplicative ℤ))
    (hf : ∀ j : ℤ, (f : Multiplicative ℤ → Multiplicative (ZMod 2))
      (Multiplicative.ofAdd j) ≠ 1 → j.natAbs ≤ R) :
    blockShiftUnitary m ^ k * prodWindow m R f * (blockShiftUnitary m ^ k)⁻¹ =
      prodWindow m R
        (RestrictedBase.shiftHom (Multiplicative (ZMod 2)) (Multiplicative ℤ) (Multiplicative ℤ)
          (Multiplicative.ofAdd k) f) := by
  classical
  let U := unitary (Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ)
  let cconj : U →* U := (MulAut.conj (blockShiftUnitary m ^ k)).toMonoidHom
  let F : ℤ → U := fun j ↦
    if (f : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd j) = 1
    then 1 else blockConjUnitary m j
  let f' := RestrictedBase.shiftHom (Multiplicative (ZMod 2)) (Multiplicative ℤ) (Multiplicative ℤ)
    (Multiplicative.ofAdd k) f
  let F' : ℤ → U := fun j' ↦
    if (f' : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd j') = 1
    then 1 else blockConjUnitary m j'
  have hsubR : symmWindow R ⊆ symmWindow (2 * R) := symmWindow_mono (by omega)
  have hsubImg : (symmWindow R).image (· + k) ⊆ symmWindow (2 * R) := fun j' hj' ↦ by
    rcases Finset.mem_image.mp hj' with ⟨j, hj, rfl⟩
    rw [mem_symmWindow_iff] at hj ⊢; push_cast at hj ⊢; omega
  have hlhs1 : blockShiftUnitary m ^ k * prodWindow m R f * (blockShiftUnitary m ^ k)⁻¹ =
      cconj (prodWindow m R f) := rfl
  have hcommF : (symmWindow (2 * R) : Set ℤ).Pairwise (Commute on F) :=
    commute_if_blockConjUnitary hm
      (fun i hi j hj ↦ by rw [mem_symmWindow_iff] at hi hj; push_cast at hi hj; omega)
      F fun j _ ↦ by dsimp only [F]; split_ifs <;> simp
  have hlhs2 : cconj (prodWindow m R f) =
      (symmWindow R).noncommProd (fun j ↦ cconj (F j))
        (fun i hi j hj hij ↦ (hcommF (hsubR hi) (hsubR hj) hij).map cconj) := by
    rw [prodWindow_eq_noncommProd hm hR]
    change cconj ((symmWindow (2 * R)).noncommProd F hcommF) = _
    rw [Finset.map_noncommProd]
    exact noncommProd_subset_of_eq_one hsubR (fun j ↦ cconj (F j)) _ fun j _ hjn ↦ by
      have hf1 : (f : Multiplicative ℤ → Multiplicative (ZMod 2))
          (Multiplicative.ofAdd j) = 1 := by
        by_contra hne
        exact hjn (mem_symmWindow_iff_natAbs_le.mpr (hf j hne))
      dsimp only [F]
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hf1 h'), map_one]
  have hf'_eq : ∀ j' : ℤ,
      (f' : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd j') =
      (f : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd (j' - k)) :=
    fun j' ↦ by
    dsimp only [f']
    rw [RestrictedBase.shiftHom_apply_coe, smul_eq_mul,
      show (Multiplicative.ofAdd k)⁻¹ * Multiplicative.ofAdd j' =
        Multiplicative.ofAdd (j' - k) by
        apply Multiplicative.toAdd.injective; simp; omega]
  have hcommF' : (symmWindow (2 * R) : Set ℤ).Pairwise (Commute on F') :=
    commute_if_blockConjUnitary hm
      (fun i hi j hj ↦ by rw [mem_symmWindow_iff] at hi hj; push_cast at hi hj; omega)
      F' fun j _ ↦ by dsimp only [F']; split_ifs <;> simp
  have hrhs : prodWindow m R f' =
      (symmWindow R).noncommProd (fun j ↦ F' (j + k)) (fun i hi j hj hij ↦
        hcommF' (hsubImg (Finset.mem_image_of_mem _ hi))
          (hsubImg (Finset.mem_image_of_mem _ hj)) (fun h ↦ hij (add_right_cancel h))) := by
    rw [prodWindow_eq_noncommProd hm hR]
    change (symmWindow (2 * R)).noncommProd F' hcommF' = _
    have hs := noncommProd_subset_of_eq_one hsubImg F' hcommF' fun j' _ hj'n ↦ by
      have hf1 : (f' : Multiplicative ℤ → Multiplicative (ZMod 2))
          (Multiplicative.ofAdd j') = 1 := by
        by_contra hne
        rw [hf'_eq] at hne
        exact hj'n (Finset.mem_image.mpr ⟨j' - k, mem_symmWindow_iff_natAbs_le.mpr (hf _ hne),
          by omega⟩)
      dsimp only [F']
      exact ite_eq_left_iff.mpr (fun h' ↦ absurd hf1 h')
    rw [hs]
    exact noncommProd_image_of_injOn (symmWindow R) (· + k)
      (fun x _ y _ hxy ↦ add_right_cancel hxy) F' _
  rw [hlhs1, hlhs2, hrhs]
  refine Finset.noncommProd_congr rfl (fun j _ ↦ ?_) _
  dsimp only [F, F', cconj, MulAut.conj_apply]
  rw [hf'_eq, add_sub_cancel_right]
  rcases eq_or_ne ((f : Multiplicative ℤ → Multiplicative (ZMod 2))
      (Multiplicative.ofAdd j)) 1 with hf1 | hf1
  · simp only [ite_eq_left_iff.mpr (fun h' ↦ absurd hf1 h'), map_one]
  · simp only [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hf1)]
    exact blockShiftUnitary_zpow_conj_blockConjUnitary m k j

/-- The partial homomorphism $\varphi : \Gamma \to U(8m)$ mapping $g = (\ell, k)$ to
$(\prod_{j \in [-2R, 2R]} A_j^{\ell(j)}) T^k$, where $R = \lfloor m / 4 \rfloor$. -/
noncomputable def lampPartialHom (m : ℕ) (g : SimpleGraph.LamplighterGroup) :
    unitary (Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ) :=
  prodWindow m (m / 4) g.left * blockShiftUnitary m ^ Multiplicative.toAdd g.right

/-- Definitional unfolding of `lampPartialHom`. -/
lemma lampPartialHom_def (m : ℕ) (g : SimpleGraph.LamplighterGroup) :
    lampPartialHom m g =
      prodWindow m (m / 4) g.left * blockShiftUnitary m ^ Multiplicative.toAdd g.right := by rfl

/-- When `4 ≤ m`, `lampPartialHom m lampGenA = blockFlipUnitary m`. -/
@[simp] theorem lampPartialHom_lampGenA {m : ℕ} (hm : 4 ≤ m) :
    lampPartialHom m lampGenA = blockFlipUnitary m := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hR : 4 * (m / 4) ≤ m := by omega
  rw [lampPartialHom_def, lampGenA_right, toAdd_one, zpow_zero, mul_one,
    prodWindow_eq_noncommProd hm1 hR]
  have hsub0 : ({(0 : ℤ)} : Finset ℤ) ⊆ symmWindow (2 * (m / 4)) := by
    intro j hj
    rw [Finset.mem_singleton] at hj; subst hj
    rw [mem_symmWindow_iff]; push_cast; omega
  rw [noncommProd_subset_of_eq_one hsub0 _ _ fun j _ hjn ↦ by
    have hj0 : j ≠ 0 := by simpa using hjn
    have hj1 : Multiplicative.ofAdd j ≠ (1 : Multiplicative ℤ) := fun h ↦
      hj0 (Multiplicative.ofAdd.injective h)
    rw [lampGenA_left, RestrictedBase.single_apply_of_ne hj1,
      ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h')]]
  rw [Finset.noncommProd_singleton, lampGenA_left]
  have h1 : (1 : Multiplicative ℤ) = Multiplicative.ofAdd 0 := rfl
  have hval : ((RestrictedBase.single (1 : Multiplicative ℤ)
      (Multiplicative.ofAdd (1 : ZMod 2)) :
      RestrictedBase (Multiplicative (ZMod 2)) (Multiplicative ℤ)) :
      Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd 0) =
      Multiplicative.ofAdd (1 : ZMod 2) := by
    rw [← h1, RestrictedBase.single_apply_self]
  rw [hval]
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := by decide
  rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hne), blockConjUnitary_zero]

/-- When `4 ≤ m`, `lampPartialHom m lampGenT = blockShiftUnitary m`. -/
@[simp] theorem lampPartialHom_lampGenT {m : ℕ} (hm : 4 ≤ m) :
    lampPartialHom m lampGenT = blockShiftUnitary m := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hR : 4 * (m / 4) ≤ m := by omega
  rw [lampPartialHom_def, lampGenT_left, lampGenT_right, toAdd_ofAdd, zpow_one,
    prodWindow_eq_noncommProd hm1 hR,
    Finset.noncommProd_eq_pow_card _ _ _ 1 (fun j _ ↦ by simp), one_pow, one_mul]

/-- When `4 ≤ m`, `lampPartialHom m` is multiplicative on pairs in
`Group.wordBall lampStdGen (m / 4)`. -/
theorem lampPartialHom_mul_of_mem_wordBall {inst : DecidableEq SimpleGraph.LamplighterGroup}
    {m : ℕ} (hm : 4 ≤ m) {g h : SimpleGraph.LamplighterGroup}
    (hg : g ∈ @Group.wordBall _ _ inst lampStdGen (m / 4))
    (hh : h ∈ @Group.wordBall _ _ inst lampStdGen (m / 4)) :
    lampPartialHom m (g * h) = lampPartialHom m g * lampPartialHom m h := by
  have hm1 : 1 ≤ m := by omega
  have hR : 4 * (m / 4) ≤ m := by omega
  obtain ⟨hg_pos, _⟩ := wordBall_lampStdGen_bounds hg
  obtain ⟨_, hh_supp⟩ := wordBall_lampStdGen_bounds hh
  rw [lampPartialHom_def, lampPartialHom_def, lampPartialHom_def,
    SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    prodWindow_mul hm1 hR, toAdd_mul, zpow_add]
  have hshift := prodWindow_shiftHom hm1 hR hg_pos h.left hh_supp
  rw [ofAdd_toAdd] at hshift
  rw [← hshift]
  group

/-- For `m ≥ 4`, the local defect of `lampPartialHom m` on `Group.wordBall lampStdGen (m / 4)`
vanishes. -/
theorem localDefect_lampPartialHom_eq_zero {m : ℕ} (hm : 4 ≤ m) :
    localDefect lampStdGen (m / 4) (lampPartialHom m) = 0 := by
  classical
  refine le_antisymm ?_ (localDefect_nonneg lampStdGen (m / 4) (lampPartialHom m))
  rw [localDefect_le_iff]
  intro g hg h hh _
  rw [lampPartialHom_mul_of_mem_wordBall hm hg hh, Submonoid.coe_mul, sub_self, Matrix.hsNorm_zero]

private lemma hsNorm_unitary_mul_sub_mul_le {d : ℕ}
    (u u' v v' : unitary (Matrix (Fin d) (Fin d) ℂ)) :
    Matrix.hsNorm ((u * v).1 - (u' * v').1) ≤
      Matrix.hsNorm (u.1 - u'.1) + Matrix.hsNorm (v.1 - v'.1) := by
  have hsplit : (u * v).1 - (u' * v').1 = (u.1 - u'.1) * v.1 + u'.1 * (v.1 - v'.1) := by
    change u.1 * v.1 - u'.1 * v'.1 = _; rw [sub_mul, mul_sub]; abel
  rw [hsplit]
  exact (Matrix.hsNorm_add_le _ _).trans (by
    rw [Matrix.hsNorm_mul_right_of_mem_unitary v.2, Matrix.hsNorm_mul_left_of_mem_unitary u'.2])

private lemma hsNorm_unitary_inv_sub_inv {d : ℕ}
    (u v : unitary (Matrix (Fin d) (Fin d) ℂ)) :
    Matrix.hsNorm ((u⁻¹).1 - (v⁻¹).1) = Matrix.hsNorm (u.1 - v.1) := by
  have hu : (u⁻¹).1 * u.1 = 1 := congr_arg Subtype.val (inv_mul_cancel u)
  have hv : v.1 * (v⁻¹).1 = 1 := congr_arg Subtype.val (mul_inv_cancel v)
  have hmul : (u⁻¹).1 - (v⁻¹).1 = -((u⁻¹).1 * (u.1 - v.1) * (v⁻¹).1) := by
    rw [mul_sub, hu, sub_mul, one_mul, mul_assoc, hv, mul_one, neg_sub]
  rw [hmul, Matrix.hsNorm_neg, Matrix.hsNorm_mul_right_of_mem_unitary v⁻¹.2,
    Matrix.hsNorm_mul_left_of_mem_unitary u⁻¹.2]

private lemma hsNorm_unitary_pow_sub_pow_le {d : ℕ}
    (u v : unitary (Matrix (Fin d) (Fin d) ℂ)) (n : ℕ) :
    Matrix.hsNorm ((u ^ n).1 - (v ^ n).1) ≤ (n : ℝ) * Matrix.hsNorm (u.1 - v.1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Nat.cast_succ, add_mul, one_mul]
    linarith [hsNorm_unitary_mul_sub_mul_le u v (u ^ n) (v ^ n)]

private lemma hsNorm_unitary_lie_sub_lie_le {d : ℕ}
    (a a' b b' : unitary (Matrix (Fin d) (Fin d) ℂ)) :
    Matrix.hsNorm (⁅a.1, b.1⁆ - ⁅a'.1, b'.1⁆) ≤
      2 * Matrix.hsNorm (a.1 - a'.1) + 2 * Matrix.hsNorm (b.1 - b'.1) := by
  have hlie : ⁅a.1, b.1⁆ - ⁅a'.1, b'.1⁆ =
      ((a * b).1 - (a' * b').1) - ((b * a).1 - (b' * a').1) := by
    simp only [Ring.lie_def, Submonoid.coe_mul]; abel
  rw [hlie]
  linarith [Matrix.hsNorm_sub_le ((a * b).1 - (a' * b').1) ((b * a).1 - (b' * a').1),
    hsNorm_unitary_mul_sub_mul_le a a' b b', hsNorm_unitary_mul_sub_mul_le b b' a a']

/-- For `m ≥ 4` and any unitary representation `π` of `SimpleGraph.LamplighterGroup` in dimension
`8 * m`, `Real.sqrt 2 ≤ (8 * m + 4) * repDist lampStdGen (lampPartialHom m) π`. -/
theorem repDist_lampPartialHom_ge {m : ℕ} (hm : 4 ≤ m)
    (π : SimpleGraph.LamplighterGroup →* unitary (Matrix (Fin (8 * m)) (Fin (8 * m)) ℂ)) :
    Real.sqrt 2 ≤ (8 * (m : ℝ) + 4) * repDist lampStdGen (lampPartialHom m) π := by
  have hm1 : 1 ≤ m := by omega
  let κ := repDist lampStdGen (lampPartialHom m) π
  have hA_dist : Matrix.hsNorm ((blockFlipUnitary m).1 - (π lampGenA).1) ≤ κ := by
    rw [← lampPartialHom_lampGenA hm]
    exact (repDist_le_iff (repDist_nonneg lampStdGen (lampPartialHom m) π)).mp le_rfl
      lampGenA lampGenA_mem_lampStdGen
  have hT_dist : Matrix.hsNorm ((blockShiftUnitary m).1 - (π lampGenT).1) ≤ κ := by
    rw [← lampPartialHom_lampGenT hm]
    exact (repDist_le_iff (repDist_nonneg lampStdGen (lampPartialHom m) π)).mp le_rfl
      lampGenT lampGenT_mem_lampStdGen
  let u := blockConjUnitary m (2 * m : ℤ)
  let v := π (lampGenT ^ (2 * m : ℤ) * lampGenA * lampGenT ^ (-(2 * m : ℤ)))
  have h2m : (2 * m : ℤ) = ((2 * m : ℕ) : ℤ) := by push_cast; ring
  have hv_eq : v = (π lampGenT) ^ (2 * m) * π lampGenA * ((π lampGenT) ^ (2 * m))⁻¹ := by
    dsimp only [v]
    rw [map_mul, map_mul, map_zpow, map_zpow, zpow_neg, h2m, zpow_natCast]
  have hu_eq : u = (blockShiftUnitary m) ^ (2 * m) * blockFlipUnitary m *
      ((blockShiftUnitary m) ^ (2 * m))⁻¹ := by
    dsimp only [u, blockConjUnitary]
    rw [zpow_neg, h2m, zpow_natCast]
  have huv_dist : Matrix.hsNorm (u.1 - v.1) ≤ (4 * (m : ℝ) + 1) * κ := by
    rw [hu_eq, hv_eq]
    have hmul := hsNorm_unitary_mul_sub_mul_le
      ((blockShiftUnitary m) ^ (2 * m) * blockFlipUnitary m)
      ((π lampGenT) ^ (2 * m) * π lampGenA)
      (((blockShiftUnitary m) ^ (2 * m))⁻¹) (((π lampGenT) ^ (2 * m))⁻¹)
    have hmul1 := hsNorm_unitary_mul_sub_mul_le ((blockShiftUnitary m) ^ (2 * m))
      ((π lampGenT) ^ (2 * m)) (blockFlipUnitary m) (π lampGenA)
    have hpow := (hsNorm_unitary_pow_sub_pow_le (blockShiftUnitary m) (π lampGenT) (2 * m)).trans
      (mul_le_mul_of_nonneg_left hT_dist (by positivity))
    have hinv :=
      hsNorm_unitary_inv_sub_inv ((blockShiftUnitary m) ^ (2 * m)) ((π lampGenT) ^ (2 * m))
    rw [Nat.cast_mul, Nat.cast_ofNat] at hpow
    linarith
  have hcomm_π : ⁅(π lampGenA).1, v.1⁆ = 0 := by
    have hc := ((commute_lampGenA_conj_zpow (2 * m : ℤ)).map π).eq
    have hc' := congr_arg Subtype.val hc
    rw [Submonoid.coe_mul, Submonoid.coe_mul] at hc'
    rw [Ring.lie_def, hc', sub_self]
  have hnorm : Matrix.hsNorm ⁅(blockFlipUnitary m).1, u.1⁆ = Real.sqrt 2 := by
    simpa [u] using hsNorm_lie_blockFlip_conj_two_mul hm1
  rw [← hnorm]
  calc Matrix.hsNorm ⁅(blockFlipUnitary m).1, u.1⁆
      = Matrix.hsNorm (⁅(blockFlipUnitary m).1, u.1⁆ - ⁅(π lampGenA).1, v.1⁆) := by
          rw [hcomm_π, sub_zero]
    _ ≤ 2 * Matrix.hsNorm ((blockFlipUnitary m).1 - (π lampGenA).1) +
          2 * Matrix.hsNorm (u.1 - v.1) := hsNorm_unitary_lie_sub_lie_le _ _ _ _
    _ ≤ 2 * κ + 2 * ((4 * (m : ℝ) + 1) * κ) := by linarith
    _ = (8 * (m : ℝ) + 4) * κ := by ring

/-- For `m ≥ 4`, the global defect of `lampPartialHom m` satisfies
`Real.sqrt 2 / (8 * m + 4) ≤ globalDefect lampStdGen (lampPartialHom m)`. -/
theorem le_globalDefect_lampPartialHom {m : ℕ} (hm : 4 ≤ m) :
    Real.sqrt 2 / (8 * (m : ℝ) + 4) ≤ globalDefect lampStdGen (lampPartialHom m) := by
  rw [globalDefect_def]
  refine le_ciInf fun π ↦ ?_
  have hpos : 0 < 8 * (m : ℝ) + 4 := by positivity
  rw [div_le_iff₀ hpos]
  exact (repDist_lampPartialHom_ge hm π).trans (by rw [mul_comm])

/-- For `m ≥ 4` and `r ≤ m / 4`, the stability rate `stabilityRate lampStdGen r (√2 / (8m + 4))`
vanishes. -/
theorem stabilityRate_lampStdGen_eq_zero {m r : ℕ} (hm : 4 ≤ m) (hr : r ≤ m / 4) :
    stabilityRate lampStdGen r (Real.sqrt 2 / (8 * (m : ℝ) + 4)) = 0 := by
  refine le_antisymm ?_ (stabilityRate_nonneg _ _ _)
  by_contra hlt
  push Not at hlt
  have hloc : localDefect lampStdGen r (lampPartialHom m) <
      stabilityRate lampStdGen r (Real.sqrt 2 / (8 * (m : ℝ) + 4)) := by
    have h0 : localDefect lampStdGen r (lampPartialHom m) = 0 :=
      le_antisymm
        ((localDefect_mono lampStdGen hr _).trans_eq (localDefect_lampPartialHom_eq_zero hm))
        (localDefect_nonneg _ _ _)
    rwa [h0]
  have hglob := globalDefect_lt_of_localDefect_lt_stabilityRate hloc
  exact not_lt_of_ge (le_globalDefect_lampPartialHom hm) hglob

/-- For every `m ≥ 4`,
`((m / 4 + 1 : ℕ) : ℕ∞) ≤ stabilityRadius lampStdGen ((8 * m + 4) / Real.sqrt 2)`. -/
theorem le_stabilityRadius_lampStdGen {m : ℕ} (hm : 4 ≤ m) :
    ((m / 4 + 1 : ℕ) : ℕ∞) ≤ stabilityRadius lampStdGen ((8 * (m : ℝ) + 4) / Real.sqrt 2) := by
  have hnot : ¬ stabilityRadius lampStdGen ((8 * (m : ℝ) + 4) / Real.sqrt 2) ≤
      ((m / 4 : ℕ) : ℕ∞) := by
    rw [stabilityRadius_le_coe_iff, one_div_div,
      stabilityRate_lampStdGen_eq_zero hm le_rfl]
    exact fun h ↦ lt_irrefl 0 h.2
  rcases eq_top_or_lt_top (stabilityRadius lampStdGen ((8 * (m : ℝ) + 4) / Real.sqrt 2)) with
    htop | hfin
  · rw [htop]; exact le_top
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin.ne
    rw [← hk] at hnot ⊢
    exact Nat.cast_le.mpr (Nat.lt_of_not_le (fun hle ↦ hnot (Nat.cast_le.mpr hle)))

end PartialHomomorphism

/-! ### 4. Linear Lower Bounds -/

section LinearLowerBound

private lemma stabilityRadius_lamplighter_mul_72_ge_one {t : ℝ} (ht : 1 ≤ t) :
    (Nat.ceil t : ℕ∞) ≤ (72 : ℕ∞) * stabilityRadius lampStdGen ((72 : ℝ) * t) := by
  let n : ℕ := Nat.ceil t
  have hn1 : 1 ≤ n := Nat.one_le_cast.mp (ht.trans (Nat.le_ceil t))
  have hm : 4 ≤ 4 * n := by omega
  have hrad := le_stabilityRadius_lampStdGen hm
  have hstep1 : (n : ℕ∞) ≤ stabilityRadius lampStdGen ((8 * ((4 * n : ℕ) : ℝ) + 4) / Real.sqrt 2) :=
    (Nat.cast_le.mpr (by omega : n ≤ (4 * n) / 4 + 1)).trans hrad
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  have hn_lt : (n : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
  have harg_le : (8 * ((4 * n : ℕ) : ℝ) + 4) / Real.sqrt 2 ≤ (72 : ℝ) * t := by
    rw [div_le_iff₀ hsqrt_pos]
    have h1 : 8 * ((4 * n : ℕ) : ℝ) + 4 = 32 * (n : ℝ) + 4 := by push_cast; ring
    have h2 : (n : ℝ) ≤ 2 * t := by linarith
    have h3 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    nlinarith
  have harg_pos : 0 < (8 * ((4 * n : ℕ) : ℝ) + 4) / Real.sqrt 2 := by positivity
  have hmono : stabilityRadius lampStdGen ((8 * ((4 * n : ℕ) : ℝ) + 4) / Real.sqrt 2) ≤
      stabilityRadius lampStdGen ((72 : ℕ) * t) :=
    stabilityRadius_mono lampStdGen harg_pos (by simpa using harg_le)
  have hmul_le : stabilityRadius lampStdGen ((72 : ℕ) * t) ≤
      (72 : ℕ∞) * stabilityRadius lampStdGen ((72 : ℕ) * t) := by
    conv_lhs => rw [← one_mul (stabilityRadius lampStdGen ((72 : ℕ) * t))]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  exact (hstep1.trans hmono).trans hmul_le

/-- Multiplicative linear lower bound on `stabilityRadius lampStdGen` for `t ≥ 1`: there exists
`C ≥ 1` such that `(Nat.ceil t : ℕ∞) ≤ C * stabilityRadius lampStdGen (C * t)` for all `t ≥ 1`. -/
theorem stabilityRadius_lamplighter_mul_ge_one :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      (Nat.ceil t : ℕ∞) ≤ (C : ℕ∞) * stabilityRadius lampStdGen ((C : ℝ) * t) :=
  ⟨72, by omega, fun _ ht ↦ stabilityRadius_lamplighter_mul_72_ge_one ht⟩

/-- Purely multiplicative linear lower bound on `stabilityRadius lampStdGen` over all `t > 0`:
if `stabilityRadius lampStdGen (72 * t) ≤ (r : ℕ∞)`, then `t ≤ 72 * (r : ℝ)`. -/
theorem stabilityRadius_lamplighter_mul_pos :
    ∀ t : ℝ, 0 < t → ∀ r : ℕ,
      stabilityRadius lampStdGen (72 * t) ≤ (r : ℕ∞) → t ≤ 72 * (r : ℝ) := by
  intro t _ r hr
  have hr1 : 1 ≤ r := (stabilityRadius_le_coe_iff.mp hr).1
  rcases le_or_gt t 1 with ht1 | ht1
  · have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    linarith
  · have hle : (Nat.ceil t : ℕ∞) ≤ (72 : ℕ∞) * (r : ℕ∞) :=
      (stabilityRadius_lamplighter_mul_72_ge_one ht1.le).trans (by gcongr)
    have hnat : Nat.ceil t ≤ 72 * r := by exact_mod_cast hle
    have hreal : (Nat.ceil t : ℝ) ≤ 72 * (r : ℝ) := by exact_mod_cast hnat
    exact (Nat.le_ceil t).trans hreal

/-- Purely multiplicative linear lower bound `AsymptoticLeENat` for `stabilityRadius lampStdGen`
over all `t > 0`. -/
theorem stabilityRadius_lamplighter_asymptoticLeENat_linear :
    AsymptoticLeENat (fun t : ℝ ↦ (⌈t⌉₊ : ℕ∞)) (stabilityRadius lampStdGen) := by
  rw [asymptoticLeENat_iff]
  refine ⟨72, by omega, fun t _ ↦ ?_⟩
  rcases le_or_gt 1 t with ht1 | ht1
  · exact stabilityRadius_lamplighter_mul_72_ge_one ht1
  · have hceil : (⌈t⌉₊ : ℕ∞) ≤ 1 := by
      exact_mod_cast Nat.ceil_le.mpr (by exact_mod_cast ht1.le)
    have h1 : (1 : ℕ∞) ≤ (72 : ℕ∞) * stabilityRadius lampStdGen ((72 : ℝ) * t) := by
      calc (1 : ℕ∞) = 1 * 1 := (one_mul 1).symm
        _ ≤ (72 : ℕ∞) * 1 := by gcongr; norm_num
        _ ≤ (72 : ℕ∞) * stabilityRadius lampStdGen ((72 : ℝ) * t) := by
          gcongr; exact one_le_stabilityRadius _ _
    exact hceil.trans h1

/-- Generator-independent purely multiplicative linear lower bound `AsymptoticLeENat` for
`stabilityRadius S` over all `t > 0`. -/
theorem stabilityRadius_asymptoticLeENat_linear_of_closure_eq_top
    {S : Finset SimpleGraph.LamplighterGroup}
    (hS : Subgroup.closure (S : Set SimpleGraph.LamplighterGroup) = ⊤) :
    AsymptoticLeENat (fun t : ℝ ↦ (⌈t⌉₊ : ℕ∞)) (stabilityRadius S) :=
  stabilityRadius_lamplighter_asymptoticLeENat_linear.trans
    (asymptoticEquivENat_iff.mp
      (stabilityRadius_asymptoticEquivENat_of_closure_eq_top closure_lampStdGen hS)).1

/-- Generator-independent purely multiplicative linear lower bound in real form over all `t > 0`:
there exists `C ≥ 1` such that `t ≤ C * r` whenever `stabilityRadius S (C * t) ≤ (r : ℕ∞)`. -/
theorem stabilityRadius_mul_linear_lower_of_closure_eq_top
    {S : Finset SimpleGraph.LamplighterGroup}
    (hS : Subgroup.closure (S : Set SimpleGraph.LamplighterGroup) = ⊤) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ∀ r : ℕ, stabilityRadius S (C * t) ≤ (r : ℕ∞) → t ≤ C * (r : ℝ) := by
  obtain ⟨C, hC, hle⟩ :=
    asymptoticLeENat_iff.mp (stabilityRadius_asymptoticLeENat_linear_of_closure_eq_top hS)
  refine ⟨(C : ℝ), by exact_mod_cast hC, fun t ht r hr ↦ ?_⟩
  have h1 : (⌈t⌉₊ : ℕ∞) ≤ (C : ℕ∞) * (r : ℕ∞) := (hle t ht).trans (by gcongr)
  have hnat : ⌈t⌉₊ ≤ C * r := by exact_mod_cast h1
  have hreal : (⌈t⌉₊ : ℝ) ≤ (C : ℝ) * (r : ℝ) := by exact_mod_cast hnat
  exact (Nat.le_ceil t).trans hreal

/-- Coarse-growth linear lower bound for the stability radius of `SimpleGraph.LamplighterGroup` with
respect to `lampStdGen`. -/
theorem stabilityRadius_lamplighter_coarseGrowth_linear :
    CoarseGrowthLe (fun t : ℝ ↦ (Nat.ceil t : ℕ∞)) (stabilityRadius lampStdGen) :=
  stabilityRadius_lamplighter_asymptoticLeENat_linear.coarseGrowthLe

/-- Coarse-growth linear lower bound for the stability radius of `SimpleGraph.LamplighterGroup` with
respect to any finite generating set `S`. -/
theorem stabilityRadius_coarseGrowth_linear_of_closure_eq_top
    {S : Finset SimpleGraph.LamplighterGroup}
    (hS : Subgroup.closure (S : Set SimpleGraph.LamplighterGroup) = ⊤) :
    CoarseGrowthLe (fun t : ℝ ↦ (Nat.ceil t : ℕ∞)) (stabilityRadius S) :=
  (stabilityRadius_asymptoticLeENat_linear_of_closure_eq_top hS).coarseGrowthLe

end LinearLowerBound

end Papers.arxiv_2607_20135
