module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.GraphExponents
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Border Rank, Universal Bini Conversion, and the Asymptotic Sum Inequality

This module establishes the tensor border-rank toolkit needed for Appendix C (`sec:ar`) and the
rectangular matrix multiplication bounds in Section 6:

* `Tensor.diag`, `Tensor.dsum`, `Tensor.dsumSigma`, `Tensor.kronPi`: diagonal unit tensors,
  homogeneous/heterogeneous direct sums, and indexed Kronecker products.
* `HasBorderRankLe.of_isEquiv`, `HasBorderRankLe.kronPi`: equivalence invariance and indexed
  Kronecker closure of border rank.
* `hasRankLe_of_border_decomp` and `asympRank_le_of_hasBorderRankLe`: universal Bini
  border-to-exact asymptotic conversion (`R̃(T) ≤ R̲(T)`) over **every** commutative semiring /
  field (characteristic-free, via polynomial coefficient convolution).
* `one_le_graphExponent_of_nonempty`: every loopless multigraph with at least one edge satisfies
  `ω(H) ≥ 1` over every field.
* `asymp_sum_ineq_graphTensor`: Schönhage's asymptotic sum inequality for every loopless
  multigraph `H` (`p · N^{ω(H)} ≤ R̃(⟨p⟩ ⊗ T_{H, N})`).
* `asymp_sum_ineq_K4_multigraphs`: the symmetrized `K_4` asymptotic sum inequality
  (Christandl–Vrana–Zuiddam Theorem 2.1.6) used in Proposition C.9 (`prop:tauK4-bound-gamma`).
-/

public section

namespace Papers.arxiv_2602_11975

open Finset Filter Topology

/-! ### Diagonal tensors, direct sums, and Kronecker products over finite families -/

/-- The `ι`-mode diagonal unit tensor `⟨κ⟩`: entry is `1` when all coordinates are equal, and `0`
otherwise. -/
@[expose] noncomputable def Tensor.diag (F : Type*) [Zero F] [One F] (ι κ : Type*) :
    Tensor F (fun _ : ι => κ) :=
  fun idx => @ite F (∃ j : κ, ∀ i : ι, idx i = j) (Classical.dec _) 1 0

/-- Homogeneous direct sum of a family `T : κ → Tensor F X` of tensors sharing mode domains `X`. -/
@[expose] noncomputable def Tensor.dsum {F : Type*} [Zero F] {ι κ : Type*} {X : ι → Type*}
    (T : κ → Tensor F X) : Tensor F (fun i => κ × X i) :=
  fun idx =>
    @dite F (∃ j : κ, ∀ i : ι, (idx i).1 = j) (Classical.dec _)
      (fun h => T h.choose (fun i => (idx i).2)) (fun _ => 0)

/-- Heterogeneous direct sum of a family `T : ∀ j : κ, Tensor F (X j)` of `ι`-mode tensors. -/
@[expose] noncomputable def Tensor.dsumSigma {F : Type*} [Zero F] {ι κ : Type*} {X : κ → ι → Type*}
    (T : ∀ j : κ, Tensor F (X j)) : Tensor F (fun i => Σ j : κ, X j i) :=
  fun idx =>
    @dite F (∃ j : κ, ∀ i : ι, (idx i).1 = j) (Classical.dec _)
      (fun h => T h.choose (fun i => cast (congrArg (fun a => X a i) (h.choose_spec i)) (idx i).2))
      (fun _ => 0)

/-- Indexed Kronecker product `⨂_{a ∈ α} T a` of a finite family of `ι`-mode tensors. -/
@[expose] def Tensor.kronPi {F : Type*} [CommMonoid F] {ι α : Type*} [Fintype α]
    {X : α → ι → Type*} (T : ∀ a : α, Tensor F (X a)) : Tensor F (fun i => ∀ a : α, X a i) :=
  fun idx => ∏ a : α, T a (fun i => idx i a)

theorem Tensor.diag_apply (F : Type*) [Zero F] [One F] (ι κ : Type*) (idx : ι → κ) :
    Tensor.diag F ι κ idx = @ite F (∃ j : κ, ∀ i : ι, idx i = j) (Classical.dec _) 1 0 := rfl

theorem Tensor.dsum_apply {F : Type*} [Zero F] {ι κ : Type*} {X : ι → Type*}
    (T : κ → Tensor F X) (idx : ∀ i, κ × X i) :
    Tensor.dsum T idx =
      @dite F (∃ j : κ, ∀ i : ι, (idx i).1 = j) (Classical.dec _)
        (fun h => T h.choose (fun i => (idx i).2)) (fun _ => 0) := rfl

theorem Tensor.dsumSigma_apply {F : Type*} [Zero F] {ι κ : Type*} {X : κ → ι → Type*}
    (T : ∀ j : κ, Tensor F (X j)) (idx : ∀ i, Σ j : κ, X j i) :
    Tensor.dsumSigma T idx =
      @dite F (∃ j : κ, ∀ i : ι, (idx i).1 = j) (Classical.dec _)
        (fun h =>
          T h.choose (fun i => cast (congrArg (fun a => X a i) (h.choose_spec i)) (idx i).2))
        (fun _ => 0) := rfl

theorem Tensor.kronPi_apply {F : Type*} [CommMonoid F] {ι α : Type*} [Fintype α]
    {X : α → ι → Type*} (T : ∀ a : α, Tensor F (X a)) (idx : ∀ i, ∀ a : α, X a i) :
    Tensor.kronPi T idx = ∏ a : α, T a (fun i => idx i a) := rfl

private theorem cast_dsum_apply {F : Type*} {ι κ : Type*} {X : κ → ι → Type*}
    (T : ∀ j : κ, Tensor F (X j)) {j₁ j₂ : κ} (hj : j₁ = j₂)
    (u : ∀ i : ι, Σ j : κ, X j i) (h₁ : ∀ i : ι, (u i).1 = j₁) (h₂ : ∀ i : ι, (u i).1 = j₂) :
    T j₁ (fun i => cast (congrArg (fun a => X a i) (h₁ i)) (u i).2) =
    T j₂ (fun i => cast (congrArg (fun a => X a i) (h₂ i)) (u i).2) := by
  subst hj; rfl

theorem Tensor.dsum_const_eq_diag_kron {F : Type*} [CommSemiring F] {ι κ : Type*}
    {X : ι → Type*} (T : Tensor F X) :
    Tensor.dsum (fun _ : κ => T) = (Tensor.diag F ι κ).kron T := by
  classical
  funext idx
  simp only [Tensor.dsum, Tensor.kron_apply, Tensor.diag]
  split_ifs <;> simp

theorem Tensor.dsumSigma_apply_same {F : Type*} [Zero F] {ι κ : Type*} [Nonempty ι]
    {X : κ → ι → Type*} (T : ∀ j : κ, Tensor F (X j)) (j : κ) (x : ∀ i : ι, X j i) :
    Tensor.dsumSigma T (fun i => ⟨j, x i⟩) = T j x := by
  classical
  have hex : ∃ j' : κ, ∀ i : ι, (⟨j, x i⟩ : Σ a : κ, X a i).1 = j' := ⟨j, fun _ => rfl⟩
  simp only [Tensor.dsumSigma, hex, ↓reduceDIte]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hEq : hex.choose = j := (hex.choose_spec i₀).symm
  exact cast_dsum_apply T hEq (fun i => ⟨j, x i⟩) hex.choose_spec (fun _ => rfl)

theorem Tensor.dsumSigma_apply_ne {F : Type*} [Zero F] {ι κ : Type*}
    {X : κ → ι → Type*} (T : ∀ j : κ, Tensor F (X j)) (idx : ∀ i : ι, Σ j : κ, X j i)
    (i₁ i₂ : ι) (hne : (idx i₁).1 ≠ (idx i₂).1) :
    Tensor.dsumSigma T idx = 0 := by
  classical
  have hnot : ¬ ∃ j : κ, ∀ i : ι, (idx i).1 = j := by
    rintro ⟨j, hj⟩
    exact hne ((hj i₁).trans (hj i₂).symm)
  simp [Tensor.dsumSigma, hnot]

/-- Selecting a subfamily of summands via an injection `f : κ' ↪ κ` is a restriction of
`Tensor.dsumSigma`. -/
theorem isRestriction_dsumSigma_comp {F : Type*} [CommSemiring F] {ι κ κ' : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]
    {X : κ → ι → Type*} [∀ j i, Fintype (X j i)]
    (T : ∀ j : κ, Tensor F (X j)) (f : κ' ↪ κ) :
    IsRestriction (Tensor.dsumSigma (fun j' : κ' => T (f j'))) (Tensor.dsumSigma T) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let M : ∀ i : ι, (Σ j : κ, X j i) → (Σ j' : κ', X (f j') i) → F := fun i y x =>
    if y = ⟨f x.1, x.2⟩ then 1 else 0
  refine ⟨M, ?_⟩
  funext idx
  simp only [Tensor.restrict_apply]
  let u₀ : ∀ i : ι, Σ j : κ, X j i := fun i => ⟨f (idx i).1, (idx i).2⟩
  rw [Finset.sum_eq_single u₀]
  · have hprod : (∏ i : ι, M i (u₀ i) (idx i)) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [M, u₀]
    rw [hprod, mul_one]
    simp only [Tensor.dsumSigma]
    by_cases h1 : ∃ j' : κ', ∀ i : ι, (idx i).1 = j'
    · have h2 : ∃ j : κ, ∀ i : ι, (u₀ i).1 = j :=
        ⟨f h1.choose, fun i => congrArg f (h1.choose_spec i)⟩
      simp only [h1, h2, ↓reduceDIte]
      have hch : h2.choose = f h1.choose :=
        (h2.choose_spec i₀).symm.trans (congrArg f (h1.choose_spec i₀))
      exact (cast_dsum_apply T hch u₀ h2.choose_spec (fun i => congrArg f (h1.choose_spec i))).symm
    · have h2 : ¬ ∃ j : κ, ∀ i : ι, (u₀ i).1 = j := by
        rintro ⟨j, hj⟩
        exact h1 ⟨(idx i₀).1, fun i => f.injective ((hj i).trans (hj i₀).symm)⟩
      simp [h1, h2]
  · intro u _ hne
    have hex : ∃ i : ι, u i ≠ u₀ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    simp [M, u₀, hi]
  · intro hmem; exact absurd (Finset.mem_univ u₀) hmem

/-- `dsumSigma` is equivalent to `dsum` whenever every summand is equivalent to a fixed tensor `A`
with the identity mode permutation. -/
theorem dsumSigma_isEquiv_dsum_of_isEquiv {F : Type*} [Zero F] {ι κ : Type*}
    {X : κ → ι → Type*} {Y : ι → Type*}
    (T : ∀ j : κ, Tensor F (X j)) (A : Tensor F Y)
    (hEq : ∀ j : κ, ∃ (eX : ∀ i : ι, X j i ≃ Y i),
      ∀ x : ∀ i : ι, X j i, T j x = A (fun i => eX i (x i))) :
    IsEquiv (Tensor.dsumSigma T) (Tensor.dsum (fun _ : κ => A)) := by
  classical
  choose eX heX using hEq
  let eM : ∀ i : ι, (κ × Y i) ≃ (Σ j : κ, X j i) := fun i =>
    { toFun := fun p => ⟨p.1, (eX p.1 i).symm p.2⟩
      invFun := fun s => (s.1, eX s.1 i s.2)
      left_inv := fun ⟨j, y⟩ => by simp
      right_inv := fun ⟨j, x⟩ => Sigma.ext rfl (heq_of_eq ((eX j i).symm_apply_apply x)) }
  refine ⟨Equiv.refl ι, eM, fun idx => ?_⟩
  change Tensor.dsumSigma T idx = Tensor.dsum (fun _ : κ => A) (fun i => (eM i).symm (idx i))
  have hsymm : ∀ i : ι, (eM i).symm (idx i) = ((idx i).1, eX (idx i).1 i (idx i).2) := fun _ => rfl
  simp only [Tensor.dsumSigma, Tensor.dsum, hsymm]
  by_cases h : ∃ j : κ, ∀ i : ι, (idx i).1 = j
  · simp only [h, ↓reduceDIte]
    rw [heX h.choose]
    congr 1
    funext i
    have hcast : ∀ (j₁ j₂ : κ) (hj : j₁ = j₂) (x : X j₁ i),
        eX j₂ i (cast (congrArg (fun a => X a i) hj) x) = eX j₁ i x := by
      rintro j _ rfl x; rfl
    exact hcast (idx i).1 h.choose (h.choose_spec i) (idx i).2
  · simp [h]

/-! ### Equivalence invariance and Kronecker powers for rank, border rank, and asymptotic rank -/

/-- `IsEquiv` is preserved by Kronecker powers. -/
theorem IsEquiv.kronPow {F : Type*} [CommMonoid F] {ι κ : Type*} {X : ι → Type*} {Y : κ → Type*}
    {S : Tensor F X} {T : Tensor F Y} (h : IsEquiv S T) (k : ℕ) :
    IsEquiv (S.kronPow k) (T.kronPow k) := by
  rcases h with ⟨e, f, hST⟩
  refine ⟨e, fun j => Equiv.piCongrRight (fun _ => f j), fun idx => ?_⟩
  simp only [Tensor.kronPow_apply]
  refine Finset.prod_congr rfl fun t _ => ?_
  exact hST (fun i => idx i t)

/-- `asympRank` is invariant under tensor equivalence. -/
theorem asympRank_eq_of_isEquiv {F : Type*} [CommSemiring F] {ι κ : Type*}
    [Fintype ι] [Fintype κ] {X : ι → Type*} {Y : κ → Type*}
    [∀ i, Finite (X i)] [∀ j, Finite (Y j)]
    {S : Tensor F X} {T : Tensor F Y} (h : IsEquiv S T) :
    asympRank S = asympRank T := by
  have hfun : (fun k : ℕ => (tensorRank (S.kronPow k) : ℝ) ^ (k : ℝ)⁻¹) =
      (fun k : ℕ => (tensorRank (T.kronPow k) : ℝ) ^ (k : ℝ)⁻¹) := by
    funext k
    rw [tensorRank_eq_of_isEquiv (h.kronPow k)]
  have h1 := tendsto_asympRank S
  rw [hfun] at h1
  exact tendsto_nhds_unique h1 (tendsto_asympRank T)

/-- Submultiplicativity of tensor rank for Kronecker powers: `R(T^{⊗ k}) ≤ R(T)^k`. -/
theorem tensorRank_kronPow_le {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, Finite (X i)] (T : Tensor F X) (k : ℕ) :
    tensorRank (T.kronPow k) ≤ (tensorRank T) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine tensorRank_le_of_hasRankLe ⟨fun _ => 1, fun _ _ _ => 1, ?_⟩
    funext idx
    simp [Tensor.kronPow_apply, Tensor.rankOne_apply]
  | succ k ih =>
    have hsplit : IsEquiv (T.kronPow (k + 1)) ((T.kronPow k).kron T) := by
      refine ⟨Equiv.refl ι, fun i =>
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun f => (fun t => f t.castSucc, f (Fin.last k))
          left_inv := fun ⟨a, b⟩ => by
            refine Prod.ext (funext fun t => by simp) (by simp)
          right_inv := fun f => by
            funext t
            refine Fin.lastCases (Fin.snoc_last _ _) (fun j => Fin.snoc_castSucc _ _ j) t },
        fun idx => ?_⟩
      simp only [Equiv.refl_apply, Tensor.kronPow_apply, Tensor.kron_apply, Fin.prod_univ_castSucc]
      rfl
    calc tensorRank (T.kronPow (k + 1))
        = tensorRank ((T.kronPow k).kron T) := tensorRank_eq_of_isEquiv hsplit
      _ ≤ tensorRank (T.kronPow k) * tensorRank T := tensorRank_kron_le _ _
      _ ≤ (tensorRank T) ^ k * tensorRank T := Nat.mul_le_mul_right _ ih
      _ = (tensorRank T) ^ (k + 1) := (pow_succ _ k).symm

/-- Border rank is invariant under tensor equivalence. -/
theorem HasBorderRankLe.of_isEquiv {F : Type*} [CommSemiring F] {ι κ : Type*}
    [Fintype ι] [Fintype κ] {X : ι → Type*} {Y : κ → Type*}
    {S : Tensor F X} {T : Tensor F Y} {r : ℕ}
    (hEq : IsEquiv S T) (hT : HasBorderRankLe T r) : HasBorderRankLe S r := by
  rcases hEq with ⟨e, f, hval⟩
  rcases hT with ⟨h, c, v, hlow, htop⟩
  let v' : Fin r → ∀ i : ι, X i → Polynomial F := fun k i x =>
    v k (e.symm i) ((f (e.symm i)).symm ((Equiv.cast (congrArg X (e.apply_symm_apply i).symm)) x))
  have hprod : ∀ (idx : ∀ i, X i) (k : Fin r),
      (∏ i : ι, v' k i (idx i)) = ∏ j : κ, v k j ((f j).symm (idx (e j))) := fun idx k => by
    refine (Fintype.prod_equiv e _ _ fun j => ?_).symm
    dsimp only [v']
    have hj : e.symm (e j) = j := e.symm_apply_apply j
    generalize_proofs hp
    revert hp
    rw [hj]
    intro hp
    rfl
  refine ⟨h, c, v', ?_, ?_⟩
  · intro idx m hm
    simp_rw [hprod idx]
    exact hlow (fun j => (f j).symm (idx (e j))) m hm
  · intro idx
    simp_rw [hprod idx]
    rw [htop, ← hval idx]

/-! ### Polynomial product coefficient helpers and universal Bini conversion -/

private theorem poly_prod_coeff_low {F : Type*} [CommSemiring F] {α : Type*}
    (s : Finset α) (deg : α → ℕ) (P : α → Polynomial F)
    (hP : ∀ a ∈ s, ∀ m < deg a, (P a).coeff m = 0) :
    ∀ m < ∑ a ∈ s, deg a, (∏ a ∈ s, P a).coeff m = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; simp at hm
  | insert a s ha ih =>
    intro m hm
    rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    rw [Finset.sum_insert ha] at hm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : p.1 < deg a
    · rw [hP a (Finset.mem_insert_self a s) p.1 h1, zero_mul]
    · have h2 : p.2 < ∑ b ∈ s, deg b := by omega
      rw [ih (fun b hb => hP b (Finset.mem_insert_of_mem hb)) p.2 h2, mul_zero]

private theorem poly_prod_coeff_top {F : Type*} [CommSemiring F] {α : Type*}
    (s : Finset α) (deg : α → ℕ) (P : α → Polynomial F)
    (hP : ∀ a ∈ s, ∀ m < deg a, (P a).coeff m = 0) :
    (∏ a ∈ s, P a).coeff (∑ a ∈ s, deg a) = ∏ a ∈ s, (P a).coeff (deg a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.coeff_mul,
      Finset.sum_eq_single (deg a, ∑ b ∈ s, deg b)]
    · rw [ih (fun b hb => hP b (Finset.mem_insert_of_mem hb)), Finset.prod_insert ha]
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : p.1 < deg a
      · rw [hP a (Finset.mem_insert_self a s) p.1 h1, zero_mul]
      · have h2 : p.2 < ∑ b ∈ s, deg b := by
          rcases p with ⟨x, y⟩
          simp only [ne_eq, Prod.mk.injEq] at hne
          omega
        rw [poly_prod_coeff_low s deg P (fun b hb => hP b (Finset.mem_insert_of_mem hb)) p.2 h2,
          mul_zero]
    · intro hmem
      have h0 : (deg a, ∑ b ∈ s, deg b) ∈ Finset.antidiagonal (deg a + ∑ b ∈ s, deg b) :=
        Finset.mem_antidiagonal.mpr rfl
      exact absurd h0 hmem

/-- Indexed Kronecker product of border-rank decompositions. -/
theorem HasBorderRankLe.kronPi {F : Type*} [CommSemiring F] {ι α : Type*}
    [Fintype ι] [Fintype α] {X : α → ι → Type*}
    {T : ∀ a : α, Tensor F (X a)} {r : α → ℕ}
    (hT : ∀ a : α, HasBorderRankLe (T a) (r a)) :
    HasBorderRankLe (Tensor.kronPi T) (∏ a : α, r a) := by
  classical
  choose deg c v hlow htop using hT
  let e : (∀ a : α, Fin (r a)) ≃ Fin (∏ a : α, r a) :=
    (Fintype.equivFin (∀ a : α, Fin (r a))).trans (finCongr (by simp))
  have hkey : ∀ (idx : ∀ i : ι, ∀ a : α, X a i),
      (∑ k : Fin (∏ a : α, r a),
        (∏ a : α, c a (e.symm k a)) * ∏ i : ι, ∏ a : α, v a (e.symm k a) i (idx i a)) =
      ∏ a : α, ∑ ka : Fin (r a), c a ka * ∏ i : ι, v a ka i (idx i a) := fun idx => by
    rw [Fintype.prod_sum]
    refine (Fintype.sum_equiv e _ _ fun f => ?_).symm
    simp only [Equiv.symm_apply_apply]
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
  refine ⟨∑ a : α, deg a,
    fun k => ∏ a : α, c a (e.symm k a),
    fun k i x => ∏ a : α, v a (e.symm k a) i (x a), ?_, ?_⟩
  · intro idx m hm
    rw [hkey idx]
    exact poly_prod_coeff_low Finset.univ deg
      (fun a => ∑ ka : Fin (r a), c a ka * ∏ i : ι, v a ka i (idx i a))
      (fun a _ => hlow a (fun i => idx i a)) m hm
  · intro idx
    rw [hkey idx, poly_prod_coeff_top Finset.univ deg
      (fun a => ∑ ka : Fin (r a), c a ka * ∏ i : ι, v a ka i (idx i a))
      (fun a _ => hlow a (fun i => idx i a))]
    simp only [Tensor.kronPi]
    exact Finset.prod_congr rfl fun a _ => htop a (fun i => idx i a)

/-- Explicit polynomial-product coefficient expansion over `Fin n`. -/
private theorem coeff_fin_prod {F : Type*} [CommSemiring F] :
    ∀ (n : ℕ) (f : Fin n → Polynomial F) (h : ℕ),
      (∏ i : Fin n, f i).coeff h =
        ∑ g ∈ (Finset.univ : Finset (Fin n → Fin (h + 1))).filter
          (fun g => ∑ i : Fin n, (g i).1 = h),
          ∏ i : Fin n, (f i).coeff (g i).1 := by
  intro n
  induction n with
  | zero =>
    intro f h
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one]
    by_cases h0 : h = 0
    · subst h0; simp
    · have hne : (0 : ℕ) ≠ h := Ne.symm h0
      simp [h0, hne]
  | succ n ih =>
    intro f h
    rw [Fin.prod_univ_castSucc, Polynomial.coeff_mul]
    simp_rw [ih (fun i => f i.castSucc)]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun s hs => Fin.snoc (fun i => ⟨(s.2 i).1, by
          have ha := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs).1
          have := (s.2 i).2; omega⟩)
        ⟨s.1.2, by
          have ha := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs).1; omega⟩)
      ?_ ?_ ?_ ?_
    · intro s hs
      have hp := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs).1
      have hg := (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      have hp₁ := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs₁).1
      have hp₂ := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs₂).1
      have hlast : s₁.1.2 = s₂.1.2 := by
        have h := congrFun heq (Fin.last n)
        simp only [Fin.snoc_last, Fin.mk.injEq] at h
        exact h
      have hfst : s₁.1.1 = s₂.1.1 := by omega
      have hpEq : s₁.1 = s₂.1 := Prod.ext hfst hlast
      refine Sigma.ext hpEq ?_
      cases s₁ with | mk p₁ g₁ =>
      cases s₂ with | mk p₂ g₂ =>
      dsimp only at hpEq
      subst hpEq
      refine heq_of_eq (funext fun i => Fin.ext ?_)
      have h := congrFun heq i.castSucc
      simp only [Fin.snoc_castSucc, Fin.mk.injEq] at h
      exact h
    · intro g hg
      have hsum := (Finset.mem_filter.mp hg).2
      rw [Fin.sum_univ_castSucc] at hsum
      let a := ∑ i : Fin n, (g i.castSucc).1
      let b := (g (Fin.last n)).1
      let g' : Fin n → Fin (a + 1) := fun i =>
        ⟨(g i.castSucc).1, Nat.lt_succ_of_le
          (Finset.single_le_sum (fun j _ => Nat.zero_le (g j.castSucc).1) (Finset.mem_univ i))⟩
      refine ⟨⟨(a, b), g'⟩, ?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr hsum,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      · funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [b]
        · simp [g']
    · intro s _
      rw [Fin.prod_univ_castSucc]
      simp

/-- Exact rank upper bound from a degree-`h` border-rank-`r` decomposition over **any** commutative
semiring: `R(T) ≤ r · (h + 1)^{|ι| + 1}`. -/
theorem hasRankLe_of_border_decomp {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} {T : Tensor F X} {r h : ℕ}
    (c : Fin r → Polynomial F) (v : Fin r → (∀ i, X i → Polynomial F))
    (htop : ∀ idx : (∀ i, X i), (∑ k : Fin r, c k * ∏ i : ι, v k i (idx i)).coeff h = T idx) :
    HasRankLe T (r * (h + 1) ^ (Fintype.card ι + 1)) := by
  classical
  let d := Fintype.card ι
  let eI : ι ≃ Fin d := Fintype.equivFin ι
  let G := Fin (d + 1) → Fin (h + 1)
  let eG : Fin r × G ≃ Fin (r * (h + 1) ^ (d + 1)) :=
    (Fintype.equivFin (Fin r × G)).trans (finCongr (by simp [G]))
  let c' : Fin (r * (h + 1) ^ (d + 1)) → F := fun t =>
    let p := eG.symm t
    if (∑ j : Fin (d + 1), (p.2 j).1) = h then (c p.1).coeff (p.2 0).1 else 0
  let v' : Fin (r * (h + 1) ^ (d + 1)) → ∀ i : ι, X i → F := fun t i x =>
    let p := eG.symm t
    (v p.1 i x).coeff (p.2 (eI i).succ).1
  refine ⟨c', v', ?_⟩
  funext idx
  rw [← htop idx,
    show (∑ k : Fin r, c k * ∏ i : ι, v k i (idx i)).coeff h =
      ∑ k : Fin r, (c k * ∏ i : ι, v k i (idx i)).coeff h from
      map_sum (Polynomial.lcoeff F h) _ _]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Tensor.rankOne_apply]
  have hrhs : (∑ t : Fin (r * (h + 1) ^ (d + 1)), c' t * ∏ i : ι, v' t i (idx i)) =
      ∑ k : Fin r, ∑ g : G,
        (if (∑ j : Fin (d + 1), (g j).1) = h then (c k).coeff (g 0).1 else 0) *
          ∏ i : ι, (v k i (idx i)).coeff (g (eI i).succ).1 := by
    rw [Fintype.sum_equiv eG.symm _
      (fun p : Fin r × G =>
        (if (∑ j : Fin (d + 1), (p.2 j).1) = h then (c p.1).coeff (p.2 0).1 else 0) *
          ∏ i : ι, (v p.1 i (idx i)).coeff (p.2 (eI i).succ).1) (fun _ => rfl)]
    exact Fintype.sum_prod_type _
  rw [hrhs]
  refine Finset.sum_congr rfl fun k _ => ?_
  let f : Fin (d + 1) → Polynomial F :=
    Fin.cons (c k) (fun j => v k (eI.symm j) (idx (eI.symm j)))
  have hsubV : ∀ (i₁ i₂ : ι), i₁ = i₂ → v k i₁ (idx i₁) = v k i₂ (idx i₂) := by
    rintro _ _ rfl; rfl
  have hfprod : c k * ∏ i : ι, v k i (idx i) = ∏ j : Fin (d + 1), f j := by
    rw [Fin.prod_univ_succ]
    simp only [f, Fin.cons_zero, Fin.cons_succ]
    congr 1
    exact Fintype.prod_equiv eI (fun i => v k i (idx i))
      (fun j => v k (eI.symm j) (idx (eI.symm j)))
      (fun i => hsubV i (eI.symm (eI i)) (eI.symm_apply_apply i).symm)
  rw [hfprod, coeff_fin_prod (d + 1) f h]
  symm
  rw [← Finset.sum_subset (Finset.filter_subset
    (fun g : G => ∑ j : Fin (d + 1), (g j).1 = h) Finset.univ)]
  · refine Finset.sum_congr rfl fun g hg => ?_
    have hsum : (∑ j : Fin (d + 1), (g j).1) = h := (Finset.mem_filter.mp hg).2
    simp only [hsum, ↓reduceIte]
    rw [Fin.prod_univ_succ]
    simp only [f, Fin.cons_zero, Fin.cons_succ]
    congr 1
    exact Fintype.prod_equiv eI (fun i => (v k i (idx i)).coeff (g (eI i).succ).1)
      (fun j => (v k (eI.symm j) (idx (eI.symm j))).coeff (g j.succ).1)
      (fun i => congrArg (fun p : Polynomial F => p.coeff (g (eI i).succ).1)
        (hsubV i (eI.symm (eI i)) (eI.symm_apply_apply i).symm))
  · intro g _ hg
    have hne : (∑ j : Fin (d + 1), (g j).1) ≠ h := fun heq =>
      hg (Finset.mem_filter.mpr ⟨Finset.mem_univ g, heq⟩)
    simp only [hne, ↓reduceIte, zero_mul]

/-- **Universal Bini border-to-exact asymptotic conversion**: over every commutative semiring `F`,
`HasBorderRankLe T r` implies `asympRank T ≤ r`. -/
theorem asympRank_le_of_hasBorderRankLe {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, Finite (X i)] {T : Tensor F X} {r : ℕ}
    (hT : HasBorderRankLe T r) : asympRank T ≤ (r : ℝ) := by
  classical
  rcases hT with ⟨h, c, v, hlow, htop⟩
  let d := Fintype.card ι
  have hpow : ∀ m : ℕ, 1 ≤ m →
      tensorRank (T.kronPow m) ≤ r ^ m * (m * h + 1) ^ (d + 1) := by
    intro m _
    let e : (Fin m → Fin r) ≃ Fin (r ^ m) :=
      (Fintype.equivFin (Fin m → Fin r)).trans (finCongr (by simp))
    let cM : Fin (r ^ m) → Polynomial F := fun k => ∏ t : Fin m, c (e.symm k t)
    let vM : Fin (r ^ m) → ∀ i : ι, (Fin m → X i) → Polynomial F :=
      fun k i x => ∏ t : Fin m, v (e.symm k t) i (x t)
    have hkey : ∀ (idx : ∀ i : ι, Fin m → X i),
        (∑ k : Fin (r ^ m), cM k * ∏ i : ι, vM k i (idx i)) =
        ∏ t : Fin m, ∑ kt : Fin r, c kt * ∏ i : ι, v kt i (idx i t) := fun idx => by
      rw [Fintype.prod_sum]
      refine (Fintype.sum_equiv e _ _ fun f => ?_).symm
      simp only [cM, vM, Equiv.symm_apply_apply]
      rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    have htopM : ∀ idx : ∀ i : ι, Fin m → X i,
        (∑ k : Fin (r ^ m), cM k * ∏ i : ι, vM k i (idx i)).coeff (m * h) = (T.kronPow m) idx := by
      intro idx
      rw [hkey idx]
      have hmh : (∑ _t : Fin m, h) = m * h := by simp
      rw [← hmh, poly_prod_coeff_top Finset.univ (fun _ : Fin m => h)
        (fun t => ∑ kt : Fin r, c kt * ∏ i : ι, v kt i (idx i t))
        (fun t _ => hlow (fun i => idx i t))]
      simp only [Tensor.kronPow_apply]
      exact Finset.prod_congr rfl fun t _ => htop (fun i => idx i t)
    exact tensorRank_le_of_hasRankLe (hasRankLe_of_border_decomp cM vM htopM)
  have hnat_root : Tendsto (fun m : ℕ => (m : ℝ) ^ (m : ℝ)⁻¹) atTop (𝓝 1) := by
    have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, pow_one, one_mul, add_zero] using this
    have hexp := (Real.continuous_exp.tendsto 0).comp hlog
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    simp only [Function.comp_def, Real.rpow_def_of_pos hmpos, div_eq_mul_inv]
  have hlim : Tendsto (fun m : ℕ => (r : ℝ) * (((m * h + 1 : ℕ) : ℝ) ^ (m : ℝ)⁻¹) ^ (d + 1))
      atTop (𝓝 (r : ℝ)) := by
    have hbase : Tendsto (fun m : ℕ => ((m * h + 1 : ℕ) : ℝ) ^ (m : ℝ)⁻¹) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun m : ℕ => ((m : ℝ) * (h + 1)) ^ (m : ℝ)⁻¹) atTop (𝓝 1) by
          have h2 : Tendsto (fun m : ℕ => ((h + 1 : ℕ) : ℝ) ^ (m : ℝ)⁻¹) atTop (𝓝 1) := by
            have := ((Real.continuousAt_const_rpow (a := ((h + 1 : ℕ) : ℝ))
              (by positivity)).tendsto.comp tendsto_inv_atTop_zero).comp
              tendsto_natCast_atTop_atTop
            simpa only [Function.comp_def, Real.rpow_zero] using this
          have h3 := hnat_root.mul h2
          rw [mul_one] at h3
          refine h3.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with m hm
          push_cast
          rw [Real.mul_rpow (by positivity) (by positivity)]) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ m * h + 1 by omega)) (by positivity)
      · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        have : m * h + 1 ≤ m * (h + 1) := by nlinarith
        exact_mod_cast this
    have := (hbase.pow (d + 1)).const_mul (r : ℝ)
    simpa using this
  refine le_of_tendsto_of_tendsto (tendsto_asympRank T) hlim ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have h1 : (tensorRank (T.kronPow m) : ℝ) ≤
      ((r : ℝ) ^ m) * (((m * h + 1 : ℕ) : ℝ) ^ (d + 1)) := by
    exact_mod_cast hpow m hm
  calc (tensorRank (T.kronPow m) : ℝ) ^ (m : ℝ)⁻¹
      ≤ (((r : ℝ) ^ m) * (((m * h + 1 : ℕ) : ℝ) ^ (d + 1))) ^ (m : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)
    _ = ((r : ℝ) ^ m) ^ (m : ℝ)⁻¹ * ((((m * h + 1 : ℕ) : ℝ) ^ (d + 1)) ^ (m : ℝ)⁻¹) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = (r : ℝ) * (((m * h + 1 : ℕ) : ℝ) ^ (m : ℝ)⁻¹) ^ (d + 1) := by
        congr 1
        · rw [← Real.rpow_natCast (r : ℝ) m, ← Real.rpow_mul (Nat.cast_nonneg r),
            mul_inv_cancel₀ hm0, Real.rpow_one]
        · rw [← Real.rpow_natCast _ (d + 1), ← Real.rpow_mul (by positivity),
            mul_comm ((d + 1 : ℕ) : ℝ) _, Real.rpow_mul (by positivity), Real.rpow_natCast]

/-! ### Lower bound `1 ≤ ω(H)` for nonempty loopless multigraphs -/

/-- Every loopless multigraph `H` with at least one edge has `tensorRank (graphTensor F H n) ≥ n`
over any field `F` (directly from conciseness of `graphTensor`). -/
theorem le_tensorRank_graphTensor_of_edge {F : Type*} [Field F] {V E : Type*}
    [Fintype V] [Fintype E] (G : FinMultigraph V E) (e₀ : E) (n : ℕ) :
    n ≤ tensorRank (graphTensor F G n) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · have hconc := graphTensor_isConcise (F := F) G hn
    have hcard := card_le_tensorRank_of_isConcise hconc (G.u e₀)
    have hdeg : 1 ≤ Fintype.card (G.Incident (G.u e₀)) :=
      Fintype.card_pos_iff.mpr ⟨G.incU e₀⟩
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ Fintype.card (G.Incident (G.u e₀)) := Nat.pow_le_pow_right hn hdeg
      _ = Fintype.card (G.Incident (G.u e₀) → Fin n) := by simp
      _ ≤ tensorRank (graphTensor F G n) := hcard

theorem one_le_graphExponent_of_nonempty {F : Type*} [Field F] {V E : Type*}
    [Fintype V] [Fintype E] (G : FinMultigraph V E) [Nonempty E] :
    (1 : ℝ) ≤ graphExponent F G := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  simp only [graphExponent_eq_sInf]
  refine le_csInf (graphExponent_set_nonempty F G) fun β hβ => ?_
  rcases hβ with ⟨_, C, hC⟩
  by_contra hlt
  push Not at hlt
  have hδ : 0 < 1 - β := by linarith
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn1, hbig⟩ :=
    ((Filter.eventually_ge_atTop 1).and (htend.eventually_gt_atTop C)).exists
  have h1 : (n : ℝ) ≤ C * (n : ℝ) ^ β := by
    have hle := le_tensorRank_graphTensor_of_edge (F := F) G e₀ n
    exact (by exact_mod_cast hle : (n : ℝ) ≤ (tensorRank (graphTensor F G n) : ℝ)).trans (hC n hn1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2 : (n : ℝ) ^ (1 - β) * (n : ℝ) ^ β = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
  have h3 : C * (n : ℝ) ^ β < (n : ℝ) ^ (1 - β) * (n : ℝ) ^ β :=
    mul_lt_mul_of_pos_right hbig (Real.rpow_pos_of_pos hn_pos _)
  linarith

/-! ### Generalized Asymptotic Sum Inequality (Schönhage / CVZ Theorem 2.1.6) -/

/-- Any tensor of rank `≤ p` is a restriction of the diagonal unit tensor
`Tensor.diag F ι (Fin p)`. -/
theorem isRestriction_diag_of_hasRankLe {F : Type*} [CommSemiring F] {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {X : ι → Type*} {T : Tensor F X} {p : ℕ}
    (h : HasRankLe T p) : IsRestriction T (Tensor.diag F ι (Fin p)) := by
  classical
  rcases h with ⟨c, v, rfl⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let M : ∀ i : ι, Fin p → X i → F := fun i k x =>
    if i = i₀ then c k * v k i x else v k i x
  refine ⟨M, ?_⟩
  funext idx
  simp only [Tensor.restrict_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Tensor.rankOne_apply]
  let diagSet : Finset (ι → Fin p) := Finset.univ.image (fun k : Fin p => fun _ : ι => k)
  rw [← Finset.sum_subset (Finset.subset_univ diagSet)]
  · rw [Finset.sum_image (fun k₁ _ k₂ _ h => congrFun h i₀)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hd : Tensor.diag F ι (Fin p) (fun _ => k) = 1 := by simp [Tensor.diag]
    rw [hd, one_mul]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => v k i (idx i)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i => M i k (idx i)) (Finset.mem_univ i₀)]
    simp only [M, ↓reduceIte, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [Finset.ne_of_mem_erase hi]
  · intro u _ hu
    have hnot : ¬ ∃ k : Fin p, ∀ i : ι, u i = k := by
      rintro ⟨k, hk⟩
      exact hu (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, funext fun i => (hk i).symm⟩)
    simp [Tensor.diag, hnot]

/-- **Schönhage's Asymptotic Sum Inequality for arbitrary loopless multigraphs**:
over any field `F`, for every finite loopless multigraph `H` with at least one edge, `p ≥ 1`,
`N ≥ 2`, and `R : ℝ`, if `R̃(⟨p⟩ ⊗ T_{H, N}) ≤ R`, then `p · N^{ω(H)} ≤ R`. -/
theorem asymp_sum_ineq_graphTensor {F : Type*} [Field F] {V E : Type*}
    [Fintype V] [Fintype E] [Nonempty E]
    (H : FinMultigraph V E) {p N : ℕ} (hp : 1 ≤ p) (hN : 2 ≤ N) {R : ℝ}
    (hR : asympRank ((Tensor.diag F V (Fin p)).kron (graphTensor F H N)) ≤ R) :
    (p : ℝ) * (N : ℝ) ^ graphExponent F H ≤ R := by
  classical
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have hneV : Nonempty V := ⟨H.u e₀⟩
  let ω := graphExponent F H
  have hω1 : (1 : ℝ) ≤ ω := one_le_graphExponent_of_nonempty H
  have hω0 : 0 < ω := by linarith
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hlb : ∀ L : ℕ, 2 ≤ L → (L : ℝ) ^ ω ≤ (tensorRank (graphTensor F H L) : ℝ) := by
    intro L hL
    have hL1 : (1 : ℝ) < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
    have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
    have hr1 : 1 ≤ tensorRank (graphTensor F H L) := by
      have := le_tensorRank_graphTensor_of_edge (F := F) H e₀ L; omega
    have hr_pos : (0 : ℝ) < (tensorRank (graphTensor F H L) : ℝ) := by exact_mod_cast hr1
    have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos hL1
    let β := Real.log (tensorRank (graphTensor F H L) : ℝ) / Real.log (L : ℝ)
    have hβ_nn : 0 ≤ β := div_nonneg (Real.log_nonneg (by exact_mod_cast hr1)) hlogL.le
    have hmem : β ∈ {γ : ℝ | 0 ≤ γ ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        (tensorRank (graphTensor F H n) : ℝ) ≤ C * (n : ℝ) ^ γ} := by
      refine ⟨hβ_nn, (tensorRank (graphTensor F H L) : ℝ), fun n hn => ?_⟩
      let k := Nat.log L n + 1
      have hnk : n ≤ L ^ k := (Nat.lt_pow_succ_log_self hL n).le
      have hkn : L ^ (k - 1) ≤ n := Nat.pow_log_le_self L (by omega)
      have hres : IsRestriction (graphTensor F H n) (graphTensor F H (L ^ k)) :=
        isRestriction_graphTensor_length F H hnk
      have hrank_le : tensorRank (graphTensor F H n) ≤ (tensorRank (graphTensor F H L)) ^ k := by
        calc tensorRank (graphTensor F H n)
            ≤ tensorRank (graphTensor F H (L ^ k)) := tensorRank_le_of_isRestriction hres
          _ = tensorRank ((graphTensor F H L).kronPow k) :=
              (tensorRank_eq_of_isEquiv (graphTensor_kronPow_isEquiv F H L k)).symm
          _ ≤ (tensorRank (graphTensor F H L)) ^ k := tensorRank_kronPow_le _ k
      have hpow_r : (tensorRank (graphTensor F H L) : ℝ) = (L : ℝ) ^ β := by
        dsimp only [β]
        rw [Real.rpow_def_of_pos hLpos, mul_div_cancel₀ _ hlogL.ne', Real.exp_log hr_pos]
      have hL_le_n : ((L ^ (k - 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      have hreal : (tensorRank (graphTensor F H n) : ℝ) ≤
          (tensorRank (graphTensor F H L) : ℝ) * ((L : ℝ) ^ β) ^ (k - 1) := by
        have hk1 : k = (k - 1) + 1 := by simp [k]
        calc (tensorRank (graphTensor F H n) : ℝ)
            ≤ (tensorRank (graphTensor F H L) : ℝ) ^ k := by exact_mod_cast hrank_le
          _ = (tensorRank (graphTensor F H L) : ℝ) *
                (tensorRank (graphTensor F H L) : ℝ) ^ (k - 1) := by
              conv_lhs => rw [hk1]
              rw [pow_succ, mul_comm]
          _ = (tensorRank (graphTensor F H L) : ℝ) * ((L : ℝ) ^ β) ^ (k - 1) := by rw [hpow_r]
      have hpow2 : ((L : ℝ) ^ β) ^ (k - 1) ≤ (n : ℝ) ^ β := by
        rw [← Real.rpow_natCast ((L : ℝ) ^ β), ← Real.rpow_mul hLpos.le,
          mul_comm β, Real.rpow_mul hLpos.le, Real.rpow_natCast]
        exact Real.rpow_le_rpow (by positivity) (by simpa using hL_le_n) hβ_nn
      exact hreal.trans (mul_le_mul_of_nonneg_left hpow2 hr_pos.le)
    have hω_le : ω ≤ β := csInf_le ⟨0, fun _ h => h.1⟩ hmem
    calc (L : ℝ) ^ ω ≤ (L : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hL1.le hω_le
      _ = (tensorRank (graphTensor F H L) : ℝ) := by
          dsimp only [β]
          rw [Real.rpow_def_of_pos hLpos, mul_div_cancel₀ _ hlogL.ne', Real.exp_log hr_pos]
  by_cases hp_eq1 : p = 1
  · subst hp_eq1
    have hiso : IsEquiv (graphTensor F H N)
        ((Tensor.diag F V (Fin 1)).kron (graphTensor F H N)) := by
      let e1 : ∀ x : V, (Fin 1 × (H.Incident x → Fin N)) ≃ (H.Incident x → Fin N) := fun _ =>
        { toFun := fun p => p.2
          invFun := fun f => (0, f)
          left_inv := fun ⟨a, f⟩ => by simp [Fin.eq_zero a]
          right_inv := fun _ => rfl }
      refine ⟨Equiv.refl V, e1, fun idx => ?_⟩
      change graphTensor F H N idx =
        ((Tensor.diag F V (Fin 1)).kron (graphTensor F H N)) (fun x => (e1 x).symm (idx x))
      have hsymm : ∀ x : V, (e1 x).symm (idx x) = (0, idx x) := fun _ => rfl
      simp only [hsymm, Tensor.kron_apply, Tensor.diag]
      simp
    have h1 : (N : ℝ) ^ ω ≤ asympRank (graphTensor F H N) := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_asympRank (graphTensor F H N)) ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have hNk2 : 2 ≤ N ^ k := hN.trans (Nat.le_self_pow (by omega) N)
      have hlbk := hlb (N ^ k) hNk2
      rw [← tensorRank_eq_of_isEquiv (graphTensor_kronPow_isEquiv F H N k)] at hlbk
      have hL : ((N ^ k : ℕ) : ℝ) ^ ω = ((N : ℝ) ^ ω) ^ k := by
        push_cast
        rw [← Real.rpow_natCast (N : ℝ) k, ← Real.rpow_mul hNpos.le,
          mul_comm (k : ℝ) ω, Real.rpow_mul hNpos.le, Real.rpow_natCast]
      rw [hL] at hlbk
      calc (N : ℝ) ^ ω = (((N : ℝ) ^ ω) ^ k) ^ (k : ℝ)⁻¹ := by
            rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity),
              mul_inv_cancel₀ hk0, Real.rpow_one]
        _ ≤ (tensorRank ((graphTensor F H N).kronPow k) : ℝ) ^ (k : ℝ)⁻¹ :=
            Real.rpow_le_rpow (by positivity) hlbk (by positivity)
    rw [Nat.cast_one, one_mul]
    exact h1.trans ((asympRank_eq_of_isEquiv hiso).le.trans hR)
  have hp2 : 2 ≤ p := by omega
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  suffices hforall : ∀ ε : ℝ, 0 < ε → (p : ℝ) ^ (ω / (ω + ε)) * (N : ℝ) ^ ω ≤ R by
    have htend : Tendsto (fun ε : ℝ => (p : ℝ) ^ (ω / (ω + ε)) * (N : ℝ) ^ ω)
        (𝓝[>] 0) (𝓝 ((p : ℝ) * (N : ℝ) ^ ω)) := by
      have h1 : Tendsto (fun ε : ℝ => ω / (ω + ε)) (𝓝[>] 0) (𝓝 1) := by
        have hcont : ContinuousAt (fun ε : ℝ => ω / (ω + ε)) 0 :=
          continuousAt_const.div (continuousAt_const.add continuousAt_id) (by linarith)
        have ht : Tendsto (fun ε : ℝ => ω / (ω + ε)) (𝓝[>] 0) (𝓝 (ω / (ω + 0))) :=
          hcont.tendsto.mono_left nhdsWithin_le_nhds
        simpa [div_self hω0.ne'] using ht
      have h2 := ((Real.continuousAt_const_rpow (a := (p : ℝ)) hp0.ne').tendsto.comp h1).mul_const
        ((N : ℝ) ^ ω)
      simpa using h2
    exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε => hforall ε hε)
  intro ε hε
  have hL0_ex : ∃ L₀ : ℕ, 2 ≤ L₀ ∧
      (tensorRank (graphTensor F H L₀) : ℝ) ≤ (L₀ : ℝ) ^ (ω + ε) := by
    have hlt : ω < ω + ε / 2 := by linarith
    obtain ⟨β, ⟨_, C, hC⟩, hβlt⟩ := exists_lt_of_csInf_lt (graphExponent_set_nonempty F H) hlt
    have hδ : 0 < ω + ε - β := by linarith
    have htend : Tendsto (fun L : ℕ => (L : ℝ) ^ (ω + ε - β)) atTop atTop :=
      (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
    obtain ⟨L₀, hL₀2, hbig⟩ :=
      ((Filter.eventually_ge_atTop 2).and (htend.eventually_ge_atTop C)).exists
    refine ⟨L₀, hL₀2, ?_⟩
    have hL₀pos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast (show 0 < L₀ by omega)
    calc (tensorRank (graphTensor F H L₀) : ℝ)
        ≤ C * (L₀ : ℝ) ^ β := hC L₀ (by omega)
      _ ≤ (L₀ : ℝ) ^ (ω + ε - β) * (L₀ : ℝ) ^ β :=
          mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hL₀pos.le _)
      _ = (L₀ : ℝ) ^ (ω + ε) := by rw [← Real.rpow_add hL₀pos, sub_add_cancel]
  obtain ⟨L₀, hL₀2, hL₀_bd⟩ := hL0_ex
  let r₀ := tensorRank (graphTensor F H L₀)
  have hr₀2 : 2 ≤ r₀ := by
    have h1 := le_tensorRank_graphTensor_of_edge (F := F) H e₀ L₀; omega
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast (show 0 < r₀ by omega)
  have hlogr₀_pos : 0 < Real.log (r₀ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < r₀ by omega))
  have hL₀_pos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast (show 0 < L₀ by omega)
  let A := (Tensor.diag F V (Fin p)).kron (graphTensor F H N)
  have hstep : ∀ s : ℕ, 1 ≤ s →
      ((L₀ : ℝ) ^ (-ω) * (r₀ : ℝ) ^ (-ω / (ω + ε))) ^ (s : ℝ)⁻¹ *
        ((p : ℝ) ^ (ω / (ω + ε)) * (N : ℝ) ^ ω) ≤
        (tensorRank (A.kronPow s) : ℝ) ^ (s : ℝ)⁻¹ := by
    intro s hs
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    let a : ℕ := Nat.floor ((s : ℝ) * Real.log (p : ℝ) / Real.log (r₀ : ℝ))
    have ha_le : (a : ℝ) ≤ (s : ℝ) * Real.log (p : ℝ) / Real.log (r₀ : ℝ) :=
      Nat.floor_le (by positivity)
    have ha_gt : (s : ℝ) * Real.log (p : ℝ) / Real.log (r₀ : ℝ) - 1 < (a : ℝ) := by
      have := Nat.lt_floor_add_one ((s : ℝ) * Real.log (p : ℝ) / Real.log (r₀ : ℝ))
      linarith
    have hr_le_p : r₀ ^ a ≤ p ^ s := by
      have h1 : (a : ℝ) * Real.log (r₀ : ℝ) ≤ (s : ℝ) * Real.log (p : ℝ) :=
        (le_div_iff₀ hlogr₀_pos).mp ha_le
      have h2 : Real.log ((r₀ : ℝ) ^ a) ≤ Real.log ((p : ℝ) ^ s) := by
        rwa [Real.log_pow, Real.log_pow]
      have h3 : (r₀ : ℝ) ^ a ≤ (p : ℝ) ^ s :=
        (Real.log_le_log_iff (by positivity) (by positivity)).mp h2
      exact_mod_cast h3
    let q := L₀ ^ a
    have hTq_rank : HasRankLe (graphTensor F H q) (p ^ s) := by
      have h1 : tensorRank (graphTensor F H q) ≤ r₀ ^ a := by
        rw [← tensorRank_eq_of_isEquiv (graphTensor_kronPow_isEquiv F H L₀ a)]
        exact tensorRank_kronPow_le (graphTensor F H L₀) a
      exact (hasRankLe_tensorRank _).mono (h1.trans hr_le_p)
    have hres_q : IsRestriction (graphTensor F H q) (Tensor.diag F V (Fin (p ^ s))) :=
      isRestriction_diag_of_hasRankLe hTq_rank
    have hres_prod : IsRestriction
        ((graphTensor F H q).kron (graphTensor F H (N ^ s)))
        ((Tensor.diag F V (Fin (p ^ s))).kron (graphTensor F H (N ^ s))) :=
      IsRestriction.kron hres_q (IsRestriction.refl _)
    have hA_pow : IsEquiv ((Tensor.diag F V (Fin (p ^ s))).kron (graphTensor F H (N ^ s)))
        (A.kronPow s) := by
      let eP : (Fin s → Fin p) ≃ Fin (p ^ s) :=
        (Fintype.equivFin (Fin s → Fin p)).trans (finCongr (by simp))
      let eN : (Fin s → Fin N) ≃ Fin (N ^ s) :=
        (Fintype.equivFin (Fin s → Fin N)).trans (finCongr (by simp))
      let eMode : ∀ x : V, (Fin s → Fin p × (H.Incident x → Fin N)) ≃
          (Fin (p ^ s) × (H.Incident x → Fin (N ^ s))) := fun x =>
        { toFun := fun g => (eP (fun t => (g t).1), fun ie => eN (fun t => (g t).2 ie))
          invFun := fun pr t => (eP.symm pr.1 t, fun ie => eN.symm (pr.2 ie) t)
          left_inv := fun g => by funext t; exact Prod.ext (by simp) (by funext ie; simp)
          right_inv := fun ⟨k, f⟩ => by
            refine Prod.ext (by simp) (by funext ie; simp) }
      refine ⟨Equiv.refl V, eMode, fun idx => ?_⟩
      change ((Tensor.diag F V (Fin (p ^ s))).kron (graphTensor F H (N ^ s))) idx =
        (A.kronPow s) (fun i => (eMode i).symm (idx i))
      have hsymm : ∀ (i : V) (t : Fin s),
          (eMode i).symm (idx i) t = (eP.symm (idx i).1 t, fun ie => eN.symm ((idx i).2 ie) t) :=
        fun _ _ => rfl
      simp only [Tensor.kron_apply, Tensor.kronPow_apply, A, Finset.prod_mul_distrib, hsymm]
      congr 1
      · simp only [Tensor.diag]
        by_cases h : ∃ k : Fin (p ^ s), ∀ i : V, (idx i).1 = k
        · rcases h with ⟨k, hk⟩
          simp [hk]
        · have hnot : ¬ ∀ t : Fin s, ∃ j : Fin p, ∀ i : V, eP.symm (idx i).1 t = j := by
            intro hall
            choose f hf using hall
            refine h ⟨eP f, fun i => ?_⟩
            apply eP.symm.injective
            funext t
            rw [Equiv.symm_apply_apply]
            exact hf t i
          push Not at hnot
          rcases hnot with ⟨t₀, ht₀⟩
          symm
          exact (Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀])).trans (by simp [h])
      · simp only [graphTensor_apply]
        split_ifs with h
        · symm
          refine Finset.prod_eq_one fun t _ => ?_
          have ht : ∀ e : E, eN.symm ((idx (H.u e)).2 (H.incU e)) t =
              eN.symm ((idx (H.v e)).2 (H.incV e)) t := fun e => by rw [h e]
          simp [ht]
        · symm
          push Not at h
          rcases h with ⟨e, he⟩
          have hex : ∃ t : Fin s,
              eN.symm ((idx (H.u e)).2 (H.incU e)) t ≠ eN.symm ((idx (H.v e)).2 (H.incV e)) t := by
            by_contra hall; push Not at hall
            exact he (eN.symm.injective (funext hall))
          rcases hex with ⟨t₀, ht₀⟩
          refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
          have hnt : ¬ ∀ e' : E, eN.symm ((idx (H.u e')).2 (H.incU e')) t₀ =
              eN.symm ((idx (H.v e')).2 (H.incV e')) t₀ := fun hall => ht₀ (hall e)
          simp [hnt]
    have hrank_qNs : tensorRank (graphTensor F H (q * N ^ s)) ≤ tensorRank (A.kronPow s) := by
      calc tensorRank (graphTensor F H (q * N ^ s))
          = tensorRank ((graphTensor F H q).kron (graphTensor F H (N ^ s))) :=
            (tensorRank_eq_of_isEquiv (rem_length_rule F H q (N ^ s))).symm
        _ ≤ tensorRank ((Tensor.diag F V (Fin (p ^ s))).kron (graphTensor F H (N ^ s))) :=
            tensorRank_le_of_isRestriction hres_prod
        _ = tensorRank (A.kronPow s) := tensorRank_eq_of_isEquiv hA_pow
    have hqNs2 : 2 ≤ q * N ^ s := by
      have hq1 : 1 ≤ q := Nat.one_le_pow _ _ (by omega)
      have hNs2 : 2 ≤ N ^ s := hN.trans (Nat.le_self_pow (by omega) N)
      nlinarith
    have hlb_qNs : ((q * N ^ s : ℕ) : ℝ) ^ ω ≤ (tensorRank (A.kronPow s) : ℝ) :=
      (hlb (q * N ^ s) hqNs2).trans (by exact_mod_cast hrank_qNs)
    have hr₀_pow : (r₀ : ℝ) ^ (1 / (ω + ε)) ≤ (L₀ : ℝ) := by
      have h1 := Real.rpow_le_rpow hr₀_pos.le hL₀_bd (by positivity : (0 : ℝ) ≤ 1 / (ω + ε))
      rwa [← Real.rpow_mul hL₀_pos.le, mul_one_div_cancel (by linarith), Real.rpow_one] at h1
    have hq_lb : (L₀ : ℝ) ^ (-ω) * (r₀ : ℝ) ^ (-ω / (ω + ε)) * ((p : ℝ) ^ (ω / (ω + ε))) ^ s ≤
        (q : ℝ) ^ ω := by
      have ha1 : (r₀ : ℝ) ^ ((a : ℝ) + 1) > (p : ℝ) ^ s := by
        have hlog : Real.log ((p : ℝ) ^ s) < Real.log ((r₀ : ℝ) ^ ((a : ℝ) + 1)) := by
          rw [Real.log_pow, Real.log_rpow hr₀_pos]
          have := (div_lt_iff₀ hlogr₀_pos).mp (by linarith :
            (s : ℝ) * Real.log (p : ℝ) / Real.log (r₀ : ℝ) < (a : ℝ) + 1)
          linarith
        exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
      have hbase_le : ((r₀ : ℝ) ^ (1 / (ω + ε))) ^ (a : ℝ) ≤ (q : ℝ) := by
        dsimp only [q]
        rw [Nat.cast_pow, ← Real.rpow_natCast (L₀ : ℝ) a]
        exact Real.rpow_le_rpow (by positivity) hr₀_pow (Nat.cast_nonneg a)
      have hq_ge : (r₀ : ℝ) ^ ((a : ℝ) / (ω + ε)) ≤ (q : ℝ) := by
        rwa [← Real.rpow_mul hr₀_pos.le, one_div_mul_eq_div] at hbase_le
      have h1 : (r₀ : ℝ) ^ (((a : ℝ) + 1) * (ω / (ω + ε))) =
          (r₀ : ℝ) ^ ((a : ℝ) / (ω + ε) * ω) * (r₀ : ℝ) ^ (ω / (ω + ε)) := by
        rw [← Real.rpow_add hr₀_pos]; congr 1; ring
      have h2 : ((p : ℝ) ^ (ω / (ω + ε))) ^ s <
          (r₀ : ℝ) ^ ((a : ℝ) / (ω + ε) * ω) * (r₀ : ℝ) ^ (ω / (ω + ε)) := by
        rw [← h1, ← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp0.le,
          mul_comm (ω / (ω + ε)), Real.rpow_mul hp0.le, Real.rpow_natCast,
          Real.rpow_mul hr₀_pos.le]
        exact Real.rpow_lt_rpow (by positivity) ha1 (by positivity)
      have h3 : (r₀ : ℝ) ^ (-ω / (ω + ε)) * ((p : ℝ) ^ (ω / (ω + ε))) ^ s ≤
          (r₀ : ℝ) ^ ((a : ℝ) / (ω + ε) * ω) := by
        have hmul := mul_le_mul_of_nonneg_left h2.le (Real.rpow_nonneg hr₀_pos.le (-ω / (ω + ε)))
        have hcancel : (r₀ : ℝ) ^ (-ω / (ω + ε)) *
            ((r₀ : ℝ) ^ ((a : ℝ) / (ω + ε) * ω) * (r₀ : ℝ) ^ (ω / (ω + ε))) =
            (r₀ : ℝ) ^ ((a : ℝ) / (ω + ε) * ω) := by
          rw [mul_left_comm, ← Real.rpow_add hr₀_pos]
          have : -ω / (ω + ε) + ω / (ω + ε) = 0 := by ring
          rw [this, Real.rpow_zero, mul_one]
        linarith
      have h4 : (r₀ : ℝ) ^ ((a : ℝ) / (ω + ε) * ω) ≤ (q : ℝ) ^ ω := by
        rw [Real.rpow_mul hr₀_pos.le]
        exact Real.rpow_le_rpow (Real.rpow_nonneg hr₀_pos.le _) hq_ge hω0.le
      have hL₀_le1 : (L₀ : ℝ) ^ (-ω) ≤ 1 := by
        rw [Real.rpow_neg hL₀_pos.le]
        exact inv_le_one_of_one_le₀
          (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ L₀ by omega)) hω0.le)
      calc (L₀ : ℝ) ^ (-ω) * (r₀ : ℝ) ^ (-ω / (ω + ε)) * ((p : ℝ) ^ (ω / (ω + ε))) ^ s
          = (L₀ : ℝ) ^ (-ω) * ((r₀ : ℝ) ^ (-ω / (ω + ε)) * ((p : ℝ) ^ (ω / (ω + ε))) ^ s) := by
              ring
        _ ≤ 1 * ((r₀ : ℝ) ^ (-ω / (ω + ε)) * ((p : ℝ) ^ (ω / (ω + ε))) ^ s) :=
            mul_le_mul_of_nonneg_right hL₀_le1 (by positivity)
        _ = (r₀ : ℝ) ^ (-ω / (ω + ε)) * ((p : ℝ) ^ (ω / (ω + ε))) ^ s := one_mul _
        _ ≤ (q : ℝ) ^ ω := h3.trans h4
    have hprod_lb :
        ((L₀ : ℝ) ^ (-ω) * (r₀ : ℝ) ^ (-ω / (ω + ε))) *
          ((p : ℝ) ^ (ω / (ω + ε)) * (N : ℝ) ^ ω) ^ s ≤
        (tensorRank (A.kronPow s) : ℝ) := by
      calc ((L₀ : ℝ) ^ (-ω) * (r₀ : ℝ) ^ (-ω / (ω + ε))) *
            ((p : ℝ) ^ (ω / (ω + ε)) * (N : ℝ) ^ ω) ^ s
          = ((L₀ : ℝ) ^ (-ω) * (r₀ : ℝ) ^ (-ω / (ω + ε)) * ((p : ℝ) ^ (ω / (ω + ε))) ^ s) *
              ((N : ℝ) ^ ω) ^ s := by rw [mul_pow]; ring
        _ ≤ (q : ℝ) ^ ω * ((N : ℝ) ^ ω) ^ s :=
            mul_le_mul_of_nonneg_right hq_lb (by positivity)
        _ = ((q * N ^ s : ℕ) : ℝ) ^ ω := by
            push_cast
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast (N : ℝ) s, ← Real.rpow_mul hNpos.le,
              mul_comm (s : ℝ) ω, Real.rpow_mul hNpos.le, Real.rpow_natCast]
        _ ≤ (tensorRank (A.kronPow s) : ℝ) := hlb_qNs
    have hrt := Real.rpow_le_rpow (by positivity) hprod_lb (by positivity : (0 : ℝ) ≤ (s : ℝ)⁻¹)
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast _ s, ← Real.rpow_mul (by positivity),
      mul_inv_cancel₀ hs_pos.ne', Real.rpow_one] at hrt
    exact hrt
  let c₀ : ℝ := (L₀ : ℝ) ^ (-ω) * (r₀ : ℝ) ^ (-ω / (ω + ε))
  have hc₀_pos : 0 < c₀ := by positivity
  have hlhs : Tendsto (fun s : ℕ => c₀ ^ (s : ℝ)⁻¹ * ((p : ℝ) ^ (ω / (ω + ε)) * (N : ℝ) ^ ω))
      atTop (𝓝 ((p : ℝ) ^ (ω / (ω + ε)) * (N : ℝ) ^ ω)) := by
    have h1 : Tendsto (fun s : ℕ => c₀ ^ (s : ℝ)⁻¹) atTop (𝓝 1) := by
      have := ((Real.continuousAt_const_rpow hc₀_pos.ne').tendsto.comp
        tendsto_inv_atTop_zero).comp tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, Real.rpow_zero] using this
    simpa using h1.mul_const ((p : ℝ) ^ (ω / (ω + ε)) * (N : ℝ) ^ ω)
  have hle_A : (p : ℝ) ^ (ω / (ω + ε)) * (N : ℝ) ^ ω ≤ asympRank A :=
    le_of_tendsto_of_tendsto hlhs (tendsto_asympRank A)
      (Filter.eventually_atTop.mpr ⟨1, fun s hs => hstep s hs⟩)
  exact hle_A.trans hR

/-! ### Symmetrized `K_4` Asymptotic Sum Inequality (CVZ Theorem 2.1.6) -/

/-- Permuting vertex labels of a multigraph by an equivalence `σ : V ≃ V`. -/
@[expose] def FinMultigraph.relabel {V E : Type*} (σ : V ≃ V) (G : FinMultigraph V E) :
    FinMultigraph V E where
  u e := σ (G.u e)
  v e := σ (G.v e)
  loopless e h := G.loopless e (σ.injective h)

/-- Summing `G.relabel σ` over all `σ ∈ Equiv.Perm (Fin 4)` for any `m`-edge multigraph `G` on
`Fin 4` is isomorphic to `(completeGraph 4).smul (4 * m)`. -/
theorem sum_relabel_perm_fin4_isIso {m : ℕ} (G : FinMultigraph (Fin 4) (Fin m)) :
    (FinMultigraph.sum fun σ : Equiv.Perm (Fin 4) => G.relabel σ).IsIso
      ((FinMultigraph.completeGraph 4).smul (4 * m)) := by
  classical
  let E4 := {p : Fin 4 × Fin 4 // p.1 < p.2}
  let target : (Σ _ : Equiv.Perm (Fin 4), Fin m) → E4 := fun ⟨σ, e⟩ =>
    let a := σ (G.u e)
    let b := σ (G.v e)
    if h : a < b then ⟨(a, b), h⟩
    else ⟨(b, a), lt_of_le_of_ne (not_lt.mp h) (fun heq => G.loopless e (σ.injective heq.symm))⟩
  have hfiber_card : ∀ p : E4,
      (Finset.univ.filter fun x : Σ _ : Equiv.Perm (Fin 4), Fin m => target x = p).card =
        4 * m := by
    intro p
    have hpart : (Finset.univ.filter fun x : Σ _ : Equiv.Perm (Fin 4), Fin m => target x = p).card =
        ∑ e : Fin m, (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => target ⟨σ, e⟩ = p).card := by
      have hbi : (Finset.univ.filter fun x : Σ _ : Equiv.Perm (Fin 4), Fin m => target x = p) =
          Finset.univ.biUnion (fun e : Fin m =>
            (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) =>
              target ⟨σ, e⟩ = p).image (fun σ => (⟨σ, e⟩ : Σ _ : Equiv.Perm (Fin 4), Fin m))) := by
        ext ⟨σ, e⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image]
        constructor
        · intro h; exact ⟨e, σ, h, rfl⟩
        · rintro ⟨_, σ', h', hEq⟩; rw [← hEq]; exact h'
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun e _ => ?_
        exact Finset.card_image_of_injective _ (fun _ _ h => (Sigma.mk.inj h).1)
      · intro e₁ _ e₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro x h1 h2
        simp only [Finset.mem_image, Finset.mem_filter] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩
        exact hne (congrArg Sigma.snd hEq).symm
    rw [hpart]
    have heach : ∀ e : Fin m,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => target ⟨σ, e⟩ = p).card = 4 := by
      intro e
      have h2 : ∀ (u₀ v₀ a₀ b₀ : Fin 4), u₀ ≠ v₀ → a₀ ≠ b₀ →
          (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ u₀ = a₀ ∧ σ v₀ = b₀).card = 2 := by
        decide
      have hiff : ∀ σ : Equiv.Perm (Fin 4),
          target ⟨σ, e⟩ = p ↔
            (σ (G.u e) = p.1.1 ∧ σ (G.v e) = p.1.2) ∨
            (σ (G.u e) = p.1.2 ∧ σ (G.v e) = p.1.1) := by
        intro σ
        dsimp only [target]
        split_ifs with hlt
        · constructor
          · intro h
            exact Or.inl ⟨congrArg (fun q : E4 => q.1.1) h, congrArg (fun q : E4 => q.1.2) h⟩
          · rintro (⟨h1, h2'⟩ | ⟨h1, h2'⟩)
            · exact Subtype.ext (Prod.ext h1 h2')
            · exfalso; rw [h1, h2'] at hlt; exact lt_asymm p.2 hlt
        · constructor
          · intro h
            exact Or.inr ⟨congrArg (fun q : E4 => q.1.2) h, congrArg (fun q : E4 => q.1.1) h⟩
          · rintro (⟨h1, h2'⟩ | ⟨h1, h2'⟩)
            · exfalso; apply hlt; rw [h1, h2']; exact p.2
            · exact Subtype.ext (Prod.ext h2' h1)
      have hdisj : Disjoint
          (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ (G.u e) = p.1.1 ∧ σ (G.v e) = p.1.2)
          (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ (G.u e) = p.1.2 ∧
            σ (G.v e) = p.1.1) := by
        rw [Finset.disjoint_left]
        intro σ h1 h2
        exact ne_of_lt p.2 ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      have hunion : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => target ⟨σ, e⟩ = p) =
          (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ (G.u e) = p.1.1 ∧ σ (G.v e) = p.1.2) ∪
          (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ (G.u e) = p.1.2 ∧
            σ (G.v e) = p.1.1) := by
        ext σ; simp [hiff]
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        h2 (G.u e) (G.v e) p.1.1 p.1.2 (G.loopless e) (ne_of_lt p.2),
        h2 (G.u e) (G.v e) p.1.2 p.1.1 (G.loopless e) (ne_of_gt p.2)]
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  let fiberEquiv : ∀ p : E4,
      {x : Σ _ : Equiv.Perm (Fin 4), Fin m // target x = p} ≃ Fin (4 * m) := fun p =>
    (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_subtype]; exact hfiber_card p))
  let ψ : (Σ _ : Equiv.Perm (Fin 4), Fin m) ≃ Fin (4 * m) × E4 :=
    (Equiv.sigmaFiberEquiv target).symm.trans
      ((Equiv.sigmaCongrRight fiberEquiv).trans
        ((Equiv.sigmaEquivProd E4 (Fin (4 * m))).trans (Equiv.prodComm E4 (Fin (4 * m)))))
  refine ⟨Equiv.refl (Fin 4), ψ, fun ⟨σ, e⟩ => ?_⟩
  have hsnd : (ψ ⟨σ, e⟩).2 = target ⟨σ, e⟩ := rfl
  simp only [Equiv.refl_apply, FinMultigraph.sum_u, FinMultigraph.sum_v, FinMultigraph.relabel,
    FinMultigraph.smul_u, FinMultigraph.smul_v, FinMultigraph.completeGraph_u,
    FinMultigraph.completeGraph_v]
  rw [hsnd]
  dsimp only [target]
  split_ifs with hlt
  · rfl
  · exact Sym2.eq_swap

private theorem isEquiv_kronPi_perm_fin4 {F : Type*} [CommSemiring F] {m p' q : ℕ}
    (G : FinMultigraph (Fin 4) (Fin m)) :
    IsEquiv
      ((Tensor.diag F (Fin 4) (Fin (p' ^ 24))).kron
        (graphTensor F (FinMultigraph.completeGraph 4) (q ^ (4 * m))))
      (Tensor.kronPi fun σ : Equiv.Perm (Fin 4) =>
        (Tensor.diag F (Fin 4) (Fin p')).kron (graphTensor F (G.relabel σ) q)) := by
  classical
  have hcard_S4 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hgraph_sum : IsEquiv
      (graphTensor F (FinMultigraph.sum fun σ : Equiv.Perm (Fin 4) => G.relabel σ) q)
      (Tensor.kronPi fun σ : Equiv.Perm (Fin 4) => graphTensor F (G.relabel σ) q) := by
    let eInc : ∀ x : Fin 4,
        (∀ σ : Equiv.Perm (Fin 4), (G.relabel σ).Incident x → Fin q) ≃
          ((FinMultigraph.sum fun σ : Equiv.Perm (Fin 4) => G.relabel σ).Incident x → Fin q) :=
      fun x =>
        { toFun := fun f ie => f ie.1.1 ⟨ie.1.2, ie.2⟩
          invFun := fun g σ ie => g ⟨⟨σ, ie.1⟩, ie.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    refine ⟨Equiv.refl (Fin 4), eInc, fun idx => ?_⟩
    change graphTensor F (FinMultigraph.sum fun σ : Equiv.Perm (Fin 4) => G.relabel σ) q idx =
      (Tensor.kronPi fun σ : Equiv.Perm (Fin 4) => graphTensor F (G.relabel σ) q)
        (fun x => (eInc x).symm (idx x))
    have hsymm : ∀ (x : Fin 4) (σ : Equiv.Perm (Fin 4)) (ie : (G.relabel σ).Incident x),
        (eInc x).symm (idx x) σ ie = idx x ⟨⟨σ, ie.1⟩, ie.2⟩ := fun _ _ _ => rfl
    simp only [Tensor.kronPi, graphTensor_apply, hsymm]
    split_ifs with h
    · symm
      refine Finset.prod_eq_one fun σ _ => ?_
      have hσ : ∀ e : Fin m, idx ((G.relabel σ).u e) ⟨⟨σ, e⟩, Or.inl rfl⟩ =
          idx ((G.relabel σ).v e) ⟨⟨σ, e⟩, Or.inr rfl⟩ := fun e => h ⟨σ, e⟩
      simp [FinMultigraph.incU_eq, FinMultigraph.incV_eq, hσ]
    · symm
      push Not at h
      rcases h with ⟨⟨σ₀, e₀⟩, he₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ σ₀) ?_
      have hnt : ¬ ∀ e : Fin m, idx ((G.relabel σ₀).u e) ⟨⟨σ₀, e⟩, Or.inl rfl⟩ =
          idx ((G.relabel σ₀).v e) ⟨⟨σ₀, e⟩, Or.inr rfl⟩ := fun hall => he₀ (hall e₀)
      simp [FinMultigraph.incU_eq, FinMultigraph.incV_eq, hnt]
  have hK4_eq : IsEquiv (graphTensor F (FinMultigraph.completeGraph 4) (q ^ (4 * m)))
      (Tensor.kronPi fun σ : Equiv.Perm (Fin 4) => graphTensor F (G.relabel σ) q) :=
    ((rem_sum_rule F (FinMultigraph.completeGraph 4) (4 * m) q).symm).trans
      ((lem_graph_tensor_iso F (sum_relabel_perm_fin4_isIso G) q).symm.trans hgraph_sum)
  rcases hK4_eq with ⟨e, fG, hG⟩
  let eP : (Equiv.Perm (Fin 4) → Fin p') ≃ Fin (p' ^ 24) :=
    (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_fun, Fintype.card_fin, hcard_S4]))
  let f : ∀ j : Fin 4,
      (∀ σ : Equiv.Perm (Fin 4), Fin p' × ((G.relabel σ).Incident j → Fin q)) ≃
        (Fin (p' ^ 24) × ((FinMultigraph.completeGraph 4).Incident (e j) → Fin (q ^ (4 * m)))) :=
    fun j =>
      { toFun := fun g => (eP (fun σ => (g σ).1), fG j (fun σ => (g σ).2))
        invFun := fun pr σ => (eP.symm pr.1 σ, (fG j).symm pr.2 σ)
        left_inv := fun g => by funext σ; exact Prod.ext (by simp) (by simp)
        right_inv := fun ⟨k, h⟩ => Prod.ext (by simp) (by simp) }
  refine ⟨e, f, fun idx => ?_⟩
  have hsymm : ∀ (j : Fin 4) (σ : Equiv.Perm (Fin 4)),
      (f j).symm (idx (e j)) σ = (eP.symm (idx (e j)).1 σ, (fG j).symm (idx (e j)).2 σ) :=
    fun _ _ => rfl
  simp only [Tensor.kron_apply, Tensor.kronPi, Finset.prod_mul_distrib, hsymm]
  congr 1
  · simp only [Tensor.diag]
    by_cases h : ∃ k : Fin (p' ^ 24), ∀ i : Fin 4, (idx i).1 = k
    · rcases h with ⟨k, hk⟩
      simp [hk]
    · have hnot : ¬ ∀ σ : Equiv.Perm (Fin 4),
          ∃ a : Fin p', ∀ j : Fin 4, eP.symm (idx (e j)).1 σ = a := by
        intro hall
        choose a ha using hall
        refine h ⟨eP a, fun i => ?_⟩
        apply eP.symm.injective
        funext σ
        rw [Equiv.symm_apply_apply]
        have := ha σ (e.symm i)
        rw [Equiv.apply_symm_apply] at this
        exact this
      push Not at hnot
      rcases hnot with ⟨σ₀, hσ₀⟩
      symm
      exact (Finset.prod_eq_zero (Finset.mem_univ σ₀) (by simp [hσ₀])).trans (by simp [h])
  · exact hG (fun i => (idx i).2)

private theorem hasBorderRankLe_relabel_fin4 {F : Type*} [CommSemiring F] {p' q m R : ℕ}
    (G : FinMultigraph (Fin 4) (Fin m)) (σ : Equiv.Perm (Fin 4))
    (hbr : HasBorderRankLe ((Tensor.diag F (Fin 4) (Fin p')).kron (graphTensor F G q)) R) :
    HasBorderRankLe ((Tensor.diag F (Fin 4) (Fin p')).kron (graphTensor F (G.relabel σ) q)) R := by
  let eInc : ∀ x : Fin 4, G.Incident x ≃ (G.relabel σ).Incident (σ x) := fun x =>
    { toFun := fun ⟨e, he⟩ => ⟨e, by
        dsimp only [FinMultigraph.relabel]
        rcases he with h | h
        · exact Or.inl (congrArg σ h)
        · exact Or.inr (congrArg σ h)⟩
      invFun := fun ⟨e, he⟩ => ⟨e, by
        dsimp only [FinMultigraph.relabel] at he
        rcases he with h | h
        · exact Or.inl (σ.injective h)
        · exact Or.inr (σ.injective h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eM : ∀ x : Fin 4,
      (Fin p' × (G.Incident x → Fin q)) ≃ (Fin p' × ((G.relabel σ).Incident (σ x) → Fin q)) :=
    fun x =>
      Equiv.prodCongr (Equiv.refl (Fin p'))
        { toFun := fun g ie => g ((eInc x).symm ie)
          invFun := fun f ie => f (eInc x ie)
          left_inv := fun _ => by funext _; simp
          right_inv := fun _ => by funext _; simp }
  have hiso : IsEquiv
      ((Tensor.diag F (Fin 4) (Fin p')).kron (graphTensor F (G.relabel σ) q))
      ((Tensor.diag F (Fin 4) (Fin p')).kron (graphTensor F G q)) := by
    refine ⟨σ, eM, fun idx => ?_⟩
    have hfst : ∀ i : Fin 4, ((eM i).symm (idx (σ i))).1 = (idx (σ i)).1 := fun _ => rfl
    simp only [Tensor.kron_apply]
    congr 1
    · simp only [Tensor.diag, hfst]
      congr 1; apply propext
      exact ⟨fun ⟨k, hk⟩ => ⟨k, fun i => hk (σ i)⟩,
        fun ⟨k, hk⟩ => ⟨k, fun i => by
          have := hk (σ.symm i)
          rw [Equiv.apply_symm_apply] at this
          exact this⟩⟩
  exact hbr.of_isEquiv hiso

private theorem finish_K4_ineq {p p' q m R : ℕ} {τ : ℝ}
    (ha_le : p ≤ (m + 1) ^ 6 * p')
    (hineq : ((p' ^ 24 : ℕ) : ℝ) * ((q ^ (4 * m) : ℕ) : ℝ) ^ (6 * τ) ≤ ((R ^ 24 : ℕ) : ℝ)) :
    ((p : ℝ) / ((m + 1 : ℝ) ^ 6)) * (q : ℝ) ^ ((m : ℝ) * τ) ≤ (R : ℝ) := by
  have hpow24 : ((p' ^ 24 : ℕ) : ℝ) * ((q ^ (4 * m) : ℕ) : ℝ) ^ (6 * τ) =
      ((p' : ℝ) * (q : ℝ) ^ ((m : ℝ) * τ)) ^ 24 := by
    rw [mul_pow, Nat.cast_pow]
    congr 1
    rw [Nat.cast_pow, ← Real.rpow_natCast (q : ℝ) (4 * m), ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((q : ℝ) ^ _) 24, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [hpow24, Nat.cast_pow] at hineq
  have ha_bd : (p' : ℝ) * (q : ℝ) ^ ((m : ℝ) * τ) ≤ (R : ℝ) :=
    le_of_pow_le_pow_left₀ (by decide : 24 ≠ 0) (Nat.cast_nonneg R) hineq
  have hp_div : (p : ℝ) / ((m + 1 : ℝ) ^ 6) ≤ (p' : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have : (p : ℝ) ≤ ((m + 1 : ℝ) ^ 6) * (p' : ℝ) := by exact_mod_cast ha_le
    linarith
  exact (mul_le_mul_of_nonneg_right hp_div (by positivity)).trans ha_bd

private theorem pigeonhole_K4_multigraphs {F : Type*} [CommSemiring F] {p q m R : ℕ}
    (hp : 1 ≤ p) (G : Fin p → FinMultigraph (Fin 4) (Fin m))
    (hbr : HasBorderRankLe (Tensor.dsumSigma fun j : Fin p => graphTensor F (G j) q) R) :
    ∃ (p' : ℕ) (j₀ : Fin p), 1 ≤ p' ∧ p ≤ (m + 1) ^ 6 * p' ∧
      HasBorderRankLe ((Tensor.diag F (Fin 4) (Fin p')).kron (graphTensor F (G j₀) q)) R := by
  classical
  let E4 := {e : Fin 4 × Fin 4 // e.1 < e.2}
  have hE4card : Fintype.card E4 = 6 := by
    rw [card_completeGraph_edges]; decide
  let edgePair : ∀ (j : Fin p), Fin m → E4 := fun j e =>
    if h : (G j).u e < (G j).v e then ⟨((G j).u e, (G j).v e), h⟩
    else ⟨((G j).v e, (G j).u e),
      lt_of_le_of_ne (not_lt.mp h) (fun heq => (G j).loopless e heq.symm)⟩
  let mult : Fin p → (E4 → Fin (m + 1)) := fun j ep =>
    ⟨(Finset.univ.filter fun e : Fin m => edgePair j e = ep).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m))⟩
  have hcard_cod : Fintype.card (E4 → Fin (m + 1)) = (m + 1) ^ 6 := by
    rw [Fintype.card_fun, Fintype.card_fin, hE4card]
  have hsum_fib : (∑ v : E4 → Fin (m + 1), (Finset.univ.filter fun j : Fin p => mult j = v).card) =
      p := by
    have huniv : (Finset.univ.biUnion fun v : E4 → Fin (m + 1) =>
        Finset.univ.filter fun j : Fin p => mult j = v) = Finset.univ := by
      ext j; simp
    rw [← Finset.card_biUnion]
    · rw [huniv, Finset.card_univ, Fintype.card_fin]
    · intro v₁ _ v₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro j h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hex_max : ∃ v₀ : E4 → Fin (m + 1),
      p ≤ (m + 1) ^ 6 * (Finset.univ.filter fun j : Fin p => mult j = v₀).card := by
    by_contra hall
    push Not at hall
    have hlt : ∀ v : E4 → Fin (m + 1),
        (Finset.univ.filter fun j : Fin p => mult j = v).card * (m + 1) ^ 6 < p := fun v => by
      have := hall v; nlinarith
    have hsum_lt : (∑ v : E4 → Fin (m + 1),
        (Finset.univ.filter fun j : Fin p => mult j = v).card * (m + 1) ^ 6) <
        ∑ _v : E4 → Fin (m + 1), p :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ => hlt v
    rw [← Finset.sum_mul, hsum_fib, Finset.sum_const, Finset.card_univ, hcard_cod,
      smul_eq_mul, mul_comm] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨v₀, hv₀⟩ := hex_max
  let S : Finset (Fin p) := Finset.univ.filter fun j : Fin p => mult j = v₀
  let p' := S.card
  have hv₀' : p ≤ (m + 1) ^ 6 * p' := hv₀
  have hp'_pos : 1 ≤ p' := by
    by_contra h0
    have : p' = 0 := by omega
    rw [this, mul_zero] at hv₀'
    omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hp'_pos
  have hiso_S : ∀ j ∈ S, ∃ ψ : Fin m ≃ Fin m,
      ∀ e : Fin m, s((G j).u e, (G j).v e) = s((G j₀).u (ψ e), (G j₀).v (ψ e)) := by
    intro j hj
    have hm_eq : mult j = mult j₀ :=
      (Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hj₀).2.symm
    have hfib : ∀ ep : E4,
        {e : Fin m // edgePair j e = ep} ≃ {e : Fin m // edgePair j₀ e = ep} := fun ep => by
      refine Fintype.equivOfCardEq ?_
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact congrArg (fun f : E4 → Fin (m + 1) => (f ep).1) hm_eq
    let ψ : Fin m ≃ Fin m :=
      (Equiv.sigmaFiberEquiv (edgePair j)).symm.trans
        ((Equiv.sigmaCongrRight hfib).trans (Equiv.sigmaFiberEquiv (edgePair j₀)))
    refine ⟨ψ, fun e => ?_⟩
    have hep : edgePair j₀ (ψ e) = edgePair j e := (hfib (edgePair j e) ⟨e, rfl⟩).2
    dsimp only [edgePair] at hep
    have hval := congrArg Subtype.val hep
    split_ifs at hval with h1 h2 h2 <;> simp only [Prod.mk.injEq] at hval
    · rw [hval.1, hval.2]
    · rw [← hval.1, ← hval.2, Sym2.eq_swap]
    · rw [hval.1, hval.2, Sym2.eq_swap]
    · rw [hval.1, hval.2]
  let eS : Fin p' ≃ {j : Fin p // j ∈ S} :=
    ((Fintype.equivFin {j : Fin p // j ∈ S}).trans (finCongr (Fintype.card_coe S))).symm
  let fEmb : Fin p' ↪ Fin p := ⟨fun k => (eS k).1, fun a b h => eS.injective (Subtype.ext h)⟩
  have hbr_S :
      HasBorderRankLe (Tensor.dsumSigma fun k : Fin p' => graphTensor F (G (fEmb k)) q) R :=
    hbr.of_isRestriction (isRestriction_dsumSigma_comp (fun j => graphTensor F (G j) q) fEmb)
  have hEq_const : IsEquiv (Tensor.dsumSigma fun k : Fin p' => graphTensor F (G (fEmb k)) q)
      ((Tensor.diag F (Fin 4) (Fin p')).kron (graphTensor F (G j₀) q)) := by
    rw [← Tensor.dsum_const_eq_diag_kron]
    refine dsumSigma_isEquiv_dsum_of_isEquiv _ _ fun k => ?_
    obtain ⟨ψ, hE⟩ := hiso_S (eS k).1 (eS k).2
    have hE' : ∀ e : Fin m, s((G (fEmb k)).u e, (G (fEmb k)).v e) =
        s((G j₀).u (ψ e), (G j₀).v (ψ e)) := hE
    have hInc : ∀ (x : Fin 4) (e : Fin m),
        ((G (fEmb k)).u e = x ∨ (G (fEmb k)).v e = x) ↔
          ((G j₀).u (ψ e) = x ∨ (G j₀).v (ψ e) = x) := fun x e => by
      have h1 : x ∈ s((G (fEmb k)).u e, (G (fEmb k)).v e) ↔
          x ∈ s((G j₀).u (ψ e), (G j₀).v (ψ e)) := by rw [hE' e]
      simp only [Sym2.mem_iff] at h1
      tauto
    refine ⟨fun x =>
      { toFun := fun f ie => f ⟨ψ.symm ie.1, (hInc x _).mpr (by simpa using ie.2)⟩
        invFun := fun g ie => g ⟨ψ ie.1, (hInc x _).mp ie.2⟩
        left_inv := fun f => by funext ⟨e, he⟩; simp
        right_inv := fun g => by funext ⟨e, he⟩; simp }, fun idx => ?_⟩
    simp only [graphTensor_apply]
    have hiff : (∀ e : Fin m, idx ((G (fEmb k)).u e) ((G (fEmb k)).incU e) =
          idx ((G (fEmb k)).v e) ((G (fEmb k)).incV e)) ↔
        (∀ e' : Fin m,
          idx ((G j₀).u e') ⟨ψ.symm e', (hInc _ _).mpr (by simp)⟩ =
          idx ((G j₀).v e') ⟨ψ.symm e', (hInc _ _).mpr (by simp)⟩) := by
      have hlookup : ∀ (y₁ y₂ : Fin 4) (_ : y₁ = y₂) (he₁ : (G (fEmb k)).Incident y₁)
          (he₂ : (G (fEmb k)).Incident y₂), he₁.1 = he₂.1 → idx y₁ he₁ = idx y₂ he₂ := by
        rintro _ _ rfl ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ hEq; dsimp only at hEq; subst hEq; rfl
      have hstep : ∀ e : Fin m,
          (idx ((G (fEmb k)).u e) ((G (fEmb k)).incU e) =
            idx ((G (fEmb k)).v e) ((G (fEmb k)).incV e)) ↔
          (idx ((G j₀).u (ψ e)) ⟨ψ.symm (ψ e), (hInc _ _).mpr (by simp)⟩ =
            idx ((G j₀).v (ψ e)) ⟨ψ.symm (ψ e), (hInc _ _).mpr (by simp)⟩) := fun e => by
        rcases Sym2.eq_iff.mp (hE' e) with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [hlookup _ _ hu.symm _ ((G (fEmb k)).incU e) (Equiv.symm_apply_apply ψ e),
            hlookup _ _ hv.symm _ ((G (fEmb k)).incV e) (Equiv.symm_apply_apply ψ e)]
        · rw [hlookup _ _ hv.symm _ ((G (fEmb k)).incV e) (Equiv.symm_apply_apply ψ e),
            hlookup _ _ hu.symm _ ((G (fEmb k)).incU e) (Equiv.symm_apply_apply ψ e), eq_comm]
      refine ⟨fun h e' => ?_, fun h e => (hstep e).mpr (h (ψ e))⟩
      have h1 := (hstep (ψ.symm e')).mp (h (ψ.symm e'))
      have hu : (G j₀).u (ψ (ψ.symm e')) = (G j₀).u e' := congrArg (G j₀).u (ψ.apply_symm_apply e')
      have hv : (G j₀).v (ψ (ψ.symm e')) = (G j₀).v e' := congrArg (G j₀).v (ψ.apply_symm_apply e')
      have hlu := hlookup _ _ hu ⟨ψ.symm (ψ (ψ.symm e')), (hInc _ _).mpr (by simp)⟩
        ⟨ψ.symm e', (hInc _ _).mpr (by simp)⟩ (Equiv.symm_apply_apply ψ (ψ.symm e'))
      have hlv := hlookup _ _ hv ⟨ψ.symm (ψ (ψ.symm e')), (hInc _ _).mpr (by simp)⟩
        ⟨ψ.symm e', (hInc _ _).mpr (by simp)⟩ (Equiv.symm_apply_apply ψ (ψ.symm e'))
      exact hlu.symm.trans (h1.trans hlv)
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  exact ⟨p', j₀, hp'_pos, hv₀', hbr_S.of_isEquiv hEq_const.symm⟩

/-- **Symmetrized `K_4` Asymptotic Sum Inequality** (Christandl–Vrana–Zuiddam Theorem 2.1.6):
if a direct sum of `p ≥ 1` multigraph tensors `T_{G_j, q}` on `Fin 4`, each with `m ≥ 1` edges,
has border rank at most `R` (`q ≥ 2`), then
`(p / (m + 1)^6) · q^{m · τ(K_4)} ≤ R`. -/
theorem asymp_sum_ineq_K4_multigraphs {F : Type*} [Field F] {p q m R : ℕ}
    (hp : 1 ≤ p) (hq : 2 ≤ q) (hm : 1 ≤ m)
    (G : Fin p → FinMultigraph (Fin 4) (Fin m))
    (hbr : HasBorderRankLe (Tensor.dsumSigma fun j : Fin p => graphTensor F (G j) q) R) :
    ((p : ℝ) / ((m + 1 : ℝ) ^ 6)) * (q : ℝ) ^ ((m : ℝ) * cliqueEdgeExponent F 4) ≤ (R : ℝ) := by
  obtain ⟨p', j₀, hp'_pos, hv₀', hbr_p'⟩ := pigeonhole_K4_multigraphs hp G hbr
  have hbr_24 := HasBorderRankLe.kronPi fun σ : Equiv.Perm (Fin 4) =>
    hasBorderRankLe_relabel_fin4 (G j₀) σ hbr_p'
  have hcard_S4 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hR24 : (∏ _σ : Equiv.Perm (Fin 4), R) = R ^ 24 := by
    rw [Finset.prod_const, Finset.card_univ, hcard_S4]
  rw [hR24] at hbr_24
  have hbr_K4 : HasBorderRankLe
      ((Tensor.diag F (Fin 4) (Fin (p' ^ 24))).kron
        (graphTensor F (FinMultigraph.completeGraph 4) (q ^ (4 * m))))
      (R ^ 24) :=
    hbr_24.of_isEquiv (isEquiv_kronPi_perm_fin4 (G j₀))
  have hasymp_K4 : asympRank ((Tensor.diag F (Fin 4) (Fin (p' ^ 24))).kron
      (graphTensor F (FinMultigraph.completeGraph 4) (q ^ (4 * m)))) ≤ (R ^ 24 : ℕ) :=
    asympRank_le_of_hasBorderRankLe hbr_K4
  have hNE4 : Nonempty {e : Fin 4 × Fin 4 // e.1 < e.2} := ⟨⟨(0, 1), by decide⟩⟩
  have hsum24 := asymp_sum_ineq_graphTensor (F := F) (FinMultigraph.completeGraph 4)
    (Nat.one_le_pow 24 p' hp'_pos) (hq.trans (Nat.le_self_pow (by omega) q)) hasymp_K4
  have hE4card : Fintype.card {e : Fin 4 × Fin 4 // e.1 < e.2} = 6 := by
    rw [card_completeGraph_edges]; decide
  have hωK4 : graphExponent F (FinMultigraph.completeGraph 4) = 6 * cliqueEdgeExponent F 4 := by
    simp only [cliqueEdgeExponent_eq_graphEdgeExponent, graphEdgeExponent_eq_div]
    rw [hE4card]
    ring
  rw [hωK4] at hsum24
  exact finish_K4_ineq hv₀' hsum24

end Papers.arxiv_2602_11975
