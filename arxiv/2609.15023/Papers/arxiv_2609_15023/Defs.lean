module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi,
"From torpid to rapid mixing: group averaging for a weakly interacting Ising star",
arXiv:2609.15023v1, https://arxiv.org/abs/2609.15023v1.
Original paper copyright (c) 2026 Michael C. H. Choi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2609.15023/README.md.
-/

public import PaperLib.Probability.MarkovChain.GibbsAveraging
public import PaperLib.Probability.MarkovChain.RelaxationTime
public import PaperLib.Probability.StatisticalMechanics.IsingGlauber

/-!
# Model Definitions, Orbit Gibbs Averaging, and Projected Transitions for the Ising Star

Core state-space carriers, Hamiltonian, Boltzmann–Gibbs target distribution, lazified single-site
Metropolis kernel, global spin-reversal Gibbs kernel, relative-spin orbit projection, and explicit
projected Markov chain transitions for the weakly interacting Ising star (`arXiv:2609.15023v1`).

## Main declarations

- **Carriers, star geometry, and norm**: `spinConfigEquiv`, `isingStarCentre`, `isingStarLeaf`,
  `isingStarKappa`, `isingStarKappa_nonneg`, `sum_erase_abs_le_isingStarKappa`,
  `sum_lt_abs_le_half_isingStarKappa`.
- **Hamiltonian, Gibbs distribution, and Metropolis chain**: `isingStarHamiltonian`,
  `abs_isingStarHamiltonian_le`, `isingStarPartition`, `isingStarGibbs`,
  `isProbDist_isingStarGibbs`, `isingStarGibbs_ge`, `le_inf'_isingStarGibbs`,
  `isingStarMetropolis`, `half_le_isingStarMetropolis_self`,
  `isStochasticMatrix_isingStarMetropolis`, `isReversibleMeasure_isingStarMetropolis`,
  `isIrreducible_isingStarMetropolis`, `isPrimitive_isingStarMetropolis`.
- **Orbit Gibbs averaging and projected transitions**: `spinReversalMatrix`, `spinOrbitGibbs`,
  `isingStarMultAvg`, `isingStarAddAvg`, `isingStarRelSpin`, `isingStarCentreRelEquiv`,
  `isingStarRelSum`, `isingStarRelInteraction`, `isingStarLocalField`,
  `gibbsKernel_isingStarGibbs_isingStarRelSpin`, `isingStarProjDist`, `isingStarProjChain`,
  `isingStarProjChain_flip`, `isingStarProjChain_flipConfig`, `isingStarProjChain_eq_zero_of_ne`,
  `isingStarProjChain_self`, `half_le_isingStarProjChain_self`.

## Source correspondence

`torpid-to-rapid_v7.tex`:
- Section 1 (`\label{sec:intro}`, `\eqref{eq:kappa}`, `\eqref{eq:model}`, `\eqref{eq:P}`,
  `\eqref{eq:Gintro}`, lines 57–93) & Section 2.5 (lines 576–586): `spinConfigEquiv`,
  `isingStarCentre`, `isingStarLeaf`, `isingStarKappa`, `sum_lt_abs_le_half_isingStarKappa`,
  `isingStarHamiltonian`, `abs_isingStarHamiltonian_le`, `isingStarPartition`, `isingStarGibbs`,
  `isingStarGibbs_ge`, `isingStarMetropolis`, `half_le_isingStarMetropolis_self`,
  `isReversibleMeasure_isingStarMetropolis`, `isPrimitive_isingStarMetropolis`,
  `spinReversalMatrix`, `spinOrbitGibbs`, `isingStarMultAvg`, `isingStarAddAvg`.
- Section 2.1 (`\label{subsec:projection}`, `\eqref{eq:generalprojection}`, `\eqref{eq:generalG}`,
  `\eqref{eq:pbar}`, Lemma 2.1 `\label{lem:transitions}`, `\eqref{eq:projectleaf}`,
  `\eqref{eq:projectcentre}`, lines 182–248): `isingStarRelSpin`, `isingStarCentreRelEquiv`,
  `isingStarRelSum`, `isingStarRelInteraction`, `isingStarLocalField`,
  `isingStarHamiltonian_eq_neg_add_rel`, `isingStarPartition_eq_two_mul_sum`,
  `blockMass_isingStarGibbs_isingStarRelSpin`, `gibbsKernel_isingStarGibbs_isingStarRelSpin`,
  `isingStarProjDist`, `isingStarProjChain`, `isingStarProjChain_flip`,
  `isingStarProjChain_flipConfig`, `isingStarProjChain_eq_zero_of_ne`, `isingStarProjChain_self`,
  `half_le_isingStarProjChain_self`.
-/
@[expose] public section
open scoped BigOperators Matrix
open Finset Matrix ProbabilityTheory
namespace Papers.arxiv_2609_15023

/-! ### 1. Spin configurations, star geometry, and leaf interaction norm -/

section SpinCarrierAndStar
/-- Every Ising spin `isingSpin b` belongs to `{-1, 1} ⊆ ℝ`. -/
theorem isingSpin_mem_pair (b : Bool) : isingSpin b ∈ ({-1, 1} : Set ℝ) := by cases b <;> simp
/-- Canonical bijection between Boolean spin configurations `Fin d → Bool` and `{-1, +1}^d`. -/
noncomputable def spinConfigEquiv (d : ℕ) : (Fin d → Bool) ≃ (Fin d → ({-1, 1} : Set ℝ)) where
  toFun x k := ⟨isingSpin (x k), isingSpin_mem_pair (x k)⟩
  invFun y k := by classical exact decide ((y k : ℝ) = 1)
  left_inv x := by
    ext k; classical dsimp only
    rcases Bool.dichotomy (x k) with h | h <;> simp only [h, isingSpin_false, isingSpin_true] <;>
      norm_num
  right_inv y := by
    ext k; classical dsimp only; have hk := (y k).2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with hk | hk <;> [rw [hk]; rw [hk]] <;> norm_num
theorem spinConfigEquiv_def (d : ℕ) (x : Fin d → Bool) :
    spinConfigEquiv d x = fun k ↦ ⟨isingSpin (x k), isingSpin_mem_pair (x k)⟩ := rfl
@[simp, grind =] theorem spinConfigEquiv_apply (d : ℕ) (x : Fin d → Bool) (k : Fin d) :
    spinConfigEquiv d x k = ⟨isingSpin (x k), isingSpin_mem_pair (x k)⟩ := rfl
/-- Real-valued coordinate projection of `spinConfigEquiv`. -/
theorem coe_spinConfigEquiv_apply (d : ℕ) (x : Fin d → Bool) (k : Fin d) :
    (spinConfigEquiv d x k : ℝ) = isingSpin (x k) := rfl
@[simp, grind =]
theorem isingSpin_spinConfigEquiv_symm_apply (d : ℕ) (y : Fin d → ({-1, 1} : Set ℝ)) (k : Fin d) :
    isingSpin ((spinConfigEquiv d).symm y k) = (y k : ℝ) :=
  congrArg Subtype.val (congrFun ((spinConfigEquiv d).apply_symm_apply y) k)

variable {d : ℕ}
/-- Central vertex `0` of the `d`-spin Ising star (`0 < d`). -/
def isingStarCentre (hd : 0 < d) : Fin d := ⟨0, hd⟩
theorem isingStarCentre_def (hd : 0 < d) : isingStarCentre hd = ⟨0, hd⟩ := rfl
@[simp, grind =] theorem val_isingStarCentre (hd : 0 < d) : (isingStarCentre hd).1 = 0 := rfl
/-- Leaf vertex `i + 1 ∈ Fin d` indexed by `i ∈ Fin (d - 1)`. -/
def isingStarLeaf (i : Fin (d - 1)) : Fin d := ⟨i.1 + 1, by omega⟩
theorem isingStarLeaf_def (i : Fin (d - 1)) : isingStarLeaf i = ⟨i.1 + 1, by omega⟩ := rfl
@[simp, grind =] theorem val_isingStarLeaf (i : Fin (d - 1)) : (isingStarLeaf i).1 = i.1 + 1 := rfl
/-- Leaf index embedding `isingStarLeaf` is injective. -/
theorem isingStarLeaf_injective : Function.Injective (isingStarLeaf (d := d)) :=
  fun _ _ h ↦ Fin.ext (by simpa [isingStarLeaf_def] using congrArg Fin.val h)
@[simp, grind =] theorem isingStarLeaf_inj {i j : Fin (d - 1)} :
    isingStarLeaf i = isingStarLeaf j ↔ i = j := isingStarLeaf_injective.eq_iff
@[simp] theorem isingStarLeaf_ne_isingStarCentre (hd : 0 < d) (i : Fin (d - 1)) :
    isingStarLeaf i ≠ isingStarCentre hd := fun h ↦ by have := congrArg Fin.val h; simp at this
@[simp] theorem isingStarCentre_ne_isingStarLeaf (hd : 0 < d) (i : Fin (d - 1)) :
    isingStarCentre hd ≠ isingStarLeaf i := (isingStarLeaf_ne_isingStarCentre hd i).symm
/-- Every site in `Fin d` (`0 < d`) is either `isingStarCentre hd` or `isingStarLeaf i`. -/
theorem eq_isingStarCentre_or_exists_isingStarLeaf (hd : 0 < d) (k : Fin d) :
    k = isingStarCentre hd ∨ ∃ i : Fin (d - 1), k = isingStarLeaf i := by
  by_cases hk : k.1 = 0; · exact Or.inl (Fin.ext hk)
  · exact Or.inr ⟨⟨k.1 - 1, by omega⟩, Fin.ext (by simp [isingStarLeaf_def]; omega)⟩
/-- Decomposition of any sum over `Fin d` (`0 < d`) into the star centre and the `d - 1` leaves. -/
theorem sum_fin_eq_isingStarCentre_add_sum_isingStarLeaf {M : Type*} [AddCommMonoid M]
    (hd : 0 < d) (f : Fin d → M) :
    (∑ k : Fin d, f k) = f (isingStarCentre hd) + ∑ i : Fin (d - 1), f (isingStarLeaf i) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (isingStarCentre hd))]; congr 1
  refine (Finset.sum_bij (fun i _ ↦ isingStarLeaf i)
    (fun i _ ↦ Finset.mem_erase.mpr ⟨isingStarLeaf_ne_isingStarCentre hd i, Finset.mem_univ _⟩)
    (fun _ _ _ _ hij ↦ isingStarLeaf_injective hij) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)).symm
  rcases eq_isingStarCentre_or_exists_isingStarLeaf hd k with rfl | ⟨i, rfl⟩
  · exact absurd rfl (Finset.mem_erase.mp hk).1
  · exact ⟨i, Finset.mem_univ i, rfl⟩
end SpinCarrierAndStar

section KappaNorm
variable {m : ℕ}
private lemma two_mul_sum_filter_lt_eq_sum_erase (F : Fin m → Fin m → ℝ)
    (hF : ∀ i j, F i j = F j i) :
    2 * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), F i j =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, F i j := by
  have hswap : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), F i j) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (· < i), F i j := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hF j i]
  have hsplit : ∀ i : Fin m,
      (∑ j ∈ Finset.univ.filter (i < ·), F i j) + (∑ j ∈ Finset.univ.filter (· < i), F i j) =
        ∑ j ∈ Finset.univ.erase i, F i j := fun i ↦ by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      true_and]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.ne') (fun h2 ↦ h2.ne), fun hne ↦ hne.lt_or_gt.symm⟩
  calc 2 * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), F i j
      = (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), F i j) +
          (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (· < i), F i j) := by linarith [hswap]
    _ = ∑ i : Fin m, ((∑ j ∈ Finset.univ.filter (i < ·), F i j) +
          (∑ j ∈ Finset.univ.filter (· < i), F i j)) := Finset.sum_add_distrib.symm
    _ = ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, F i j := Finset.sum_congr rfl fun i _ ↦ hsplit i
/-- Maximum off-diagonal absolute row sum $\kappa = \max_i \sum_{j \ne i} |K_{i,j}|$. -/
noncomputable def isingStarKappa (K : Matrix (Fin m) (Fin m) ℝ) : ℝ := if hm : 0 < m then
    Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ ∑ j ∈ Finset.univ.erase i, |K i j|)
  else 0
theorem isingStarKappa_def (K : Matrix (Fin m) (Fin m) ℝ) :
    isingStarKappa K = if hm : 0 < m then
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ ∑ j ∈ Finset.univ.erase i, |K i j|)
    else 0 := rfl
/-- Evaluation of `isingStarKappa` when `0 < m`. -/
theorem isingStarKappa_of_pos (hm : 0 < m) (K : Matrix (Fin m) (Fin m) ℝ) :
    isingStarKappa K = Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun i ↦ ∑ j ∈ Finset.univ.erase i, |K i j|) := by simp [isingStarKappa_def, hm]
@[simp, grind =] theorem isingStarKappa_zero : isingStarKappa (0 : Matrix (Fin m) (Fin m) ℝ) = 0 :=
  by rw [isingStarKappa_def]; split_ifs with hm
     · simp only [Matrix.zero_apply, abs_zero, Finset.sum_const_zero]; exact Finset.sup'_const _ 0
     · rfl
/-- The maximum off-diagonal absolute row sum `isingStarKappa K` is nonnegative. -/
theorem isingStarKappa_nonneg (K : Matrix (Fin m) (Fin m) ℝ) : 0 ≤ isingStarKappa K := by
  rw [isingStarKappa_def]; split_ifs with hm
  · exact (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
      (Finset.le_sup' (fun i : Fin m ↦ ∑ j ∈ Finset.univ.erase i, |K i j|)
        (Finset.mem_univ ⟨0, hm⟩))
  · exact le_rfl
/-- Every off-diagonal absolute row sum of $K$ is bounded above by `isingStarKappa K`. -/
theorem sum_erase_abs_le_isingStarKappa (K : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    (∑ j ∈ Finset.univ.erase i, |K i j|) ≤ isingStarKappa K := by
  rw [isingStarKappa_of_pos i.pos]
  exact Finset.le_sup' (fun k : Fin m ↦ ∑ j ∈ Finset.univ.erase k, |K k j|) (Finset.mem_univ i)
/-- Spin-weighted off-diagonal row sum $|\sum_{j \ne i} K_{i,j} z_j|$ is at most `isingStarKappa K`.
-/
theorem abs_sum_erase_mul_isingSpin_le_isingStarKappa (K : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin m → Bool) (i : Fin m) :
    |∑ j ∈ Finset.univ.erase i, K i j * isingSpin (z j)| ≤ isingStarKappa K := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [show (∑ j ∈ Finset.univ.erase i, |K i j * isingSpin (z j)|) =
      ∑ j ∈ Finset.univ.erase i, |K i j| from
    Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_isingSpin, mul_one]]
  exact sum_erase_abs_le_isingStarKappa K i
/-- For symmetric $K \in \mathbb{R}^{m \times m}$, $\sum_{i < j} |K_{i,j}| \le m\,\kappa(K) / 2$. -/
theorem sum_lt_abs_le_half_isingStarKappa {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.IsSymm) :
    (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), |K i j|) ≤ (m : ℝ) * isingStarKappa K / 2 := by
  have h2 := two_mul_sum_filter_lt_eq_sum_erase (fun i j ↦ |K i j|) (fun i j ↦ by rw [hK.apply j i])
  have hle : (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, |K i j|) ≤ (m : ℝ) * isingStarKappa K :=
    (Finset.sum_le_sum fun i _ ↦ sum_erase_abs_le_isingStarKappa K i).trans_eq (by simp)
  linarith
end KappaNorm

/-! ### 2. Hamiltonian, Boltzmann–Gibbs distribution, and lazified Metropolis kernel -/

section HamiltonianAndGibbs
variable {d : ℕ}
/-- Hamiltonian $H(x) = -x_0 \sum_{i=1}^{d-1} x_i - \sum_{1 \le i < j \le d-1} K_{i,j} x_i x_j$
(`0` when `d = 0`). -/
noncomputable def isingStarHamiltonian (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
    (x : Fin d → Bool) : ℝ := if hd : 0 < d then
    -isingSpin (x ⟨0, hd⟩) * (∑ i : Fin (d - 1), isingSpin (x ⟨i.1 + 1, by omega⟩)) -
      ∑ i : Fin (d - 1), ∑ j ∈ Finset.univ.filter (i < ·),
        K i j * isingSpin (x ⟨i.1 + 1, by omega⟩) * isingSpin (x ⟨j.1 + 1, by omega⟩) else 0
theorem isingStarHamiltonian_def (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) (x : Fin d → Bool) :
    isingStarHamiltonian K x = if hd : 0 < d then
      -isingSpin (x ⟨0, hd⟩) * (∑ i : Fin (d - 1), isingSpin (x ⟨i.1 + 1, by omega⟩)) -
        ∑ i : Fin (d - 1), ∑ j ∈ Finset.univ.filter (i < ·),
          K i j * isingSpin (x ⟨i.1 + 1, by omega⟩) * isingSpin (x ⟨j.1 + 1, by omega⟩)
    else 0 := rfl
/-- Evaluation of `isingStarHamiltonian` for `0 < d`. -/
theorem isingStarHamiltonian_of_pos (hd : 0 < d) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
    (x : Fin d → Bool) : isingStarHamiltonian K x =
      -isingSpin (x (isingStarCentre hd)) * (∑ i : Fin (d - 1), isingSpin (x (isingStarLeaf i))) -
        ∑ i : Fin (d - 1), ∑ j ∈ Finset.univ.filter (i < ·),
          K i j * isingSpin (x (isingStarLeaf i)) * isingSpin (x (isingStarLeaf j)) := by
  simp [isingStarHamiltonian_def, hd, isingStarCentre_def, isingStarLeaf_def]
/-- Global spin reversal preserves `isingStarHamiltonian`: $H(-x) = H(x)$. -/
@[simp, grind =] theorem isingStarHamiltonian_flipConfig (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
    (x : Fin d → Bool) : isingStarHamiltonian K (flipConfig x) = isingStarHamiltonian K x := by
  rw [isingStarHamiltonian_def, isingStarHamiltonian_def]; split_ifs with hd
  · simp only [flipConfig_apply, isingSpin_not, Finset.sum_neg_distrib]; congr 1; · ring
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rfl
/-- Symmetric zero-diagonal double-sum formula for `isingStarHamiltonian` (`0 < d`). -/
theorem isingStarHamiltonian_eq_half_sum (hd : 0 < d) {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ}
    (hK_symm : K.IsSymm) (hK_diag : ∀ i, K i i = 0) (x : Fin d → Bool) :
    isingStarHamiltonian K x =
      -isingSpin (x (isingStarCentre hd)) * (∑ i : Fin (d - 1), isingSpin (x (isingStarLeaf i))) -
        (1 / 2 : ℝ) * ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
          K i j * isingSpin (x (isingStarLeaf i)) * isingSpin (x (isingStarLeaf j)) := by
  rw [isingStarHamiltonian_of_pos hd]
  have h2 := two_mul_sum_filter_lt_eq_sum_erase
    (fun i j ↦ K i j * isingSpin (x (isingStarLeaf i)) * isingSpin (x (isingStarLeaf j)))
    (fun i j ↦ by rw [hK_symm.apply j i]; ring)
  have hfull : (∑ i : Fin (d - 1), ∑ j ∈ Finset.univ.erase i,
        K i j * isingSpin (x (isingStarLeaf i)) * isingSpin (x (isingStarLeaf j))) =
      ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
        K i j * isingSpin (x (isingStarLeaf i)) * isingSpin (x (isingStarLeaf j)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hK_diag i, zero_mul, zero_mul, zero_add]
  linarith
/-- Uniform energy bound $|H(x)| \le (d - 1)(1 + \kappa(K) / 2)$ for `0 < d` and symmetric `K`. -/
theorem abs_isingStarHamiltonian_le (hd : 0 < d) {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ}
    (hK_symm : K.IsSymm) (x : Fin d → Bool) :
    |isingStarHamiltonian K x| ≤ (d - 1 : ℝ) * (1 + isingStarKappa K / 2) := by
  set S := isingSpin (x (isingStarCentre hd)) * ∑ i : Fin (d - 1), isingSpin (x (isingStarLeaf i))
  set V := ∑ i : Fin (d - 1), ∑ j ∈ Finset.univ.filter (i < ·),
    K i j * isingSpin (x (isingStarLeaf i)) * isingSpin (x (isingStarLeaf j))
  rw [isingStarHamiltonian_of_pos hd, show -isingSpin (x (isingStarCentre hd)) *
      (∑ i : Fin (d - 1), isingSpin (x (isingStarLeaf i))) - V = -(S + V) by
      dsimp only [S]; ring, abs_neg]
  have h1 : |S| ≤ ((d - 1 : ℕ) : ℝ) := by
    dsimp only [S]; rw [abs_mul, abs_isingSpin, one_mul]
    exact (abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_isingSpin])
  have h2 : |V| ≤ ((d - 1 : ℕ) : ℝ) * isingStarKappa K / 2 := by
    refine (abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _).trans ?_)
    rw [show (∑ i : Fin (d - 1), ∑ j ∈ Finset.univ.filter (i < ·),
          |K i j * isingSpin (x (isingStarLeaf i)) * isingSpin (x (isingStarLeaf j))|) =
        ∑ i : Fin (d - 1), ∑ j ∈ Finset.univ.filter (i < ·), |K i j| from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, mul_one]]
    exact sum_lt_abs_le_half_isingStarKappa hK_symm
  have hcast : ((d - 1 : ℕ) : ℝ) = (d - 1 : ℝ) := by rw [Nat.cast_sub hd, Nat.cast_one]
  rw [hcast] at h1 h2; linarith [abs_add_le S V]

section GibbsDefs
variable (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
/-- Partition function $\mathcal{Z}_\beta = \sum_{x \in \{-1, +1\}^d} e^{-\beta H(x)}$. -/
noncomputable def isingStarPartition : ℝ :=
  ∑ x : Fin d → Bool, Real.exp (-β * isingStarHamiltonian K x)
theorem isingStarPartition_def :
    isingStarPartition β K = ∑ x : Fin d → Bool, Real.exp (-β * isingStarHamiltonian K x) := rfl
/-- The Ising star partition function $\mathcal{Z}_\beta$ is strictly positive. -/
theorem isingStarPartition_pos : 0 < isingStarPartition β K :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
/-- Boltzmann–Gibbs target distribution $\pi_\beta(x) = e^{-\beta H(x)} / \mathcal{Z}_\beta$. -/
noncomputable def isingStarGibbs (x : Fin d → Bool) : ℝ :=
  Real.exp (-β * isingStarHamiltonian K x) / isingStarPartition β K
theorem isingStarGibbs_def (x : Fin d → Bool) :
    isingStarGibbs β K x = Real.exp (-β * isingStarHamiltonian K x) / isingStarPartition β K := rfl
/-- Every configuration has strictly positive Gibbs probability $\pi_\beta(x) > 0$. -/
theorem isingStarGibbs_pos (x : Fin d → Bool) : 0 < isingStarGibbs β K x :=
  div_pos (Real.exp_pos _) (isingStarPartition_pos β K)
/-- Every configuration has nonnegative Gibbs probability $\pi_\beta(x) \ge 0$. -/
theorem isingStarGibbs_nonneg (x : Fin d → Bool) : 0 ≤ isingStarGibbs β K x :=
  (isingStarGibbs_pos β K x).le
/-- The Gibbs probabilities `isingStarGibbs β K` sum to $1$. -/
theorem sum_isingStarGibbs_eq_one : (∑ x : Fin d → Bool, isingStarGibbs β K x) = 1 := by
  simp only [isingStarGibbs_def, ← Finset.sum_div, ← isingStarPartition_def]
  exact div_self (isingStarPartition_pos β K).ne'
/-- `isingStarGibbs β K` is a probability distribution on `Fin d → Bool`. -/
theorem isProbDist_isingStarGibbs : IsProbDist (isingStarGibbs β K) :=
  isProbDist_iff.mpr ⟨isingStarGibbs_nonneg β K, sum_isingStarGibbs_eq_one β K⟩
/-- Global spin reversal preserves the Gibbs distribution: $\pi_\beta(-x) = \pi_\beta(x)$. -/
@[simp, grind =] theorem isingStarGibbs_flipConfig (x : Fin d → Bool) :
    isingStarGibbs β K (flipConfig x) = isingStarGibbs β K x := by simp [isingStarGibbs_def]
end GibbsDefs

/-- Uniform lower bound $\pi_\beta(x) \ge 2^{-d} e^{-\beta(2 + \kappa(K))(d - 1)}$ (`0 < d`,
`0 ≤ β`, symmetric `K`). -/
theorem isingStarGibbs_ge (hd : 0 < d) {β : ℝ} (hβ : 0 ≤ β)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm) (x : Fin d → Bool) :
    (2 : ℝ) ^ (-(d : ℝ)) * Real.exp (-β * (2 + isingStarKappa K) * (d - 1 : ℝ)) ≤
      isingStarGibbs β K x := by
  set M : ℝ := (d - 1 : ℝ) * (1 + isingStarKappa K / 2)
  have hnum : Real.exp (-β * M) ≤ Real.exp (-β * isingStarHamiltonian K x) := by
    rw [Real.exp_le_exp]
    have hx : isingStarHamiltonian K x ≤ M :=
      (abs_le.mp (abs_isingStarHamiltonian_le hd hK_symm x)).2
    nlinarith
  have hZ : isingStarPartition β K ≤ (2 : ℝ) ^ d * Real.exp (β * M) := by
    rw [isingStarPartition_def]
    refine (Finset.sum_le_sum (g := fun _ ↦ Real.exp (β * M)) fun y _ ↦ ?_).trans_eq
      (by simp [Finset.card_univ, nsmul_eq_mul])
    rw [Real.exp_le_exp]
    have hy : -M ≤ isingStarHamiltonian K y :=
      (abs_le.mp (abs_isingStarHamiltonian_le hd hK_symm y)).1
    nlinarith
  rw [isingStarGibbs_def, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  calc ((2 : ℝ) ^ d)⁻¹ * Real.exp (-β * (2 + isingStarKappa K) * (d - 1 : ℝ))
      = Real.exp (-β * M) / ((2 : ℝ) ^ d * Real.exp (β * M)) := by
        rw [show -β * (2 + isingStarKappa K) * (d - 1 : ℝ) = -β * M - β * M by
          dsimp only [M]; ring, Real.exp_sub]; ring
    _ ≤ Real.exp (-β * M) / isingStarPartition β K :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (isingStarPartition_pos β K) hZ
    _ ≤ Real.exp (-β * isingStarHamiltonian K x) / isingStarPartition β K :=
        div_le_div_of_nonneg_right hnum (isingStarPartition_pos β K).le
/-- Minimum stationary mass lower bound $\pi_{\beta,\min} \ge 2^{-d} e^{-\beta(2+\kappa)(d-1)}$. -/
theorem le_inf'_isingStarGibbs (hd : 0 < d) {β : ℝ} (hβ : 0 ≤ β)
    {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ} (hK_symm : K.IsSymm) :
    (2 : ℝ) ^ (-(d : ℝ)) * Real.exp (-β * (2 + isingStarKappa K) * (d - 1 : ℝ)) ≤
      Finset.univ.inf' Finset.univ_nonempty (isingStarGibbs β K) :=
  Finset.le_inf' _ _ fun x _ ↦ isingStarGibbs_ge hd hβ hK_symm x
end HamiltonianAndGibbs

section MetropolisKernel
private lemma flipConfig_injective {V : Type*} : Function.Injective (flipConfig (ι := V)) :=
  Function.Involutive.injective flipConfig_flipConfig
private lemma flipConfig_ne_self_of_pos {d : ℕ} (hd : 0 < d) (x : Fin d → Bool) :
    flipConfig x ≠ x := fun h ↦ by
  have h0 := congrFun h ⟨0, hd⟩; rw [flipConfig_apply] at h0; cases x ⟨0, hd⟩ <;> simp_all
private lemma flipConfig_isingFlipSite {V : Type*} [DecidableEq V] (x : V → Bool) (k : V) :
    flipConfig (isingFlipSite x k) = isingFlipSite (flipConfig x) k := by
  ext j; by_cases hjk : j = k; · subst hjk; simp
  · simp [hjk]
private lemma hammingDist_flipConfig_isingFlipSite {d : ℕ} (x : Fin d → Bool) (k : Fin d) :
    hammingDist x (flipConfig (isingFlipSite x k)) = d - 1 := by
  have hfilt : Finset.univ.filter (fun j : Fin d ↦ x j ≠ flipConfig (isingFlipSite x k) j) =
      Finset.univ.erase k := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    by_cases hjk : j = k; · subst hjk; simp
    · simp only [hjk, not_false_eq_true, and_true, flipConfig_apply, isingFlipSite_ne x hjk]
      cases x j <;> decide
  dsimp only [hammingDist]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]

section MetropolisGeneral
variable {d : ℕ} (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
/-- Lazified single-site Metropolis transition matrix $P_\beta$ on `Fin d → Bool`. -/
noncomputable def isingStarMetropolis : Matrix (Fin d → Bool) (Fin d → Bool) ℝ :=
  Matrix.of fun x y ↦ if x = y then 1 - ∑ k : Fin d, (1 / (2 * (d : ℝ))) * min 1
      (Real.exp (-β * (isingStarHamiltonian K (isingFlipSite x k) - isingStarHamiltonian K x)))
    else if ∃ k : Fin d, y = isingFlipSite x k then (1 / (2 * (d : ℝ))) * min 1
      (Real.exp (-β * (isingStarHamiltonian K y - isingStarHamiltonian K x))) else 0
theorem isingStarMetropolis_def :
    isingStarMetropolis β K = Matrix.of fun x y ↦ if x = y then 1 - ∑ k : Fin d,
        (1 / (2 * (d : ℝ))) * min 1 (Real.exp (-β *
          (isingStarHamiltonian K (isingFlipSite x k) - isingStarHamiltonian K x)))
      else if ∃ k : Fin d, y = isingFlipSite x k then (1 / (2 * (d : ℝ))) * min 1
        (Real.exp (-β * (isingStarHamiltonian K y - isingStarHamiltonian K x))) else 0 := rfl
theorem isingStarMetropolis_apply (x y : Fin d → Bool) :
    isingStarMetropolis β K x y = if x = y then 1 - ∑ k : Fin d, (1 / (2 * (d : ℝ))) * min 1
        (Real.exp (-β * (isingStarHamiltonian K (isingFlipSite x k) - isingStarHamiltonian K x)))
      else if ∃ k : Fin d, y = isingFlipSite x k then (1 / (2 * (d : ℝ))) * min 1
        (Real.exp (-β * (isingStarHamiltonian K y - isingStarHamiltonian K x))) else 0 := rfl
/-- Single-site flip transition entry $P_\beta(x, x^{(k)})$ of `isingStarMetropolis`. -/
@[simp, grind =] theorem isingStarMetropolis_flip (x : Fin d → Bool) (k : Fin d) :
    isingStarMetropolis β K x (isingFlipSite x k) = (1 / (2 * (d : ℝ))) * min 1 (Real.exp (-β *
        (isingStarHamiltonian K (isingFlipSite x k) - isingStarHamiltonian K x))) := by
  have hex : ∃ j : Fin d, isingFlipSite x k = isingFlipSite x j := ⟨k, rfl⟩
  simp [isingStarMetropolis_apply, (isingFlipSite_ne_self x k).symm, hex]
/-- Every single-site flip transition entry of `isingStarMetropolis` is strictly positive. -/
theorem isingStarMetropolis_flip_pos (x : Fin d → Bool) (k : Fin d) :
    0 < isingStarMetropolis β K x (isingFlipSite x k) := by
  rw [isingStarMetropolis_flip]; have hd : (0 : ℝ) < d := Nat.cast_pos.mpr k.pos
  exact mul_pos (by positivity) (lt_min zero_lt_one (Real.exp_pos _))
/-- Diagonal holding probability $P_\beta(x, x) = 1 - \sum_{k=0}^{d-1} P_\beta(x, x^{(k)})$. -/
theorem isingStarMetropolis_self (x : Fin d → Bool) : isingStarMetropolis β K x x =
    1 - ∑ k : Fin d, isingStarMetropolis β K x (isingFlipSite x k) := by
  conv_lhs => rw [isingStarMetropolis_apply]; simp only [↓reduceIte]
  simp only [isingStarMetropolis_flip]
/-- Off-diagonal entries of `isingStarMetropolis` vanish outside single-site spin flips. -/
theorem isingStarMetropolis_eq_zero_of_ne {x y : Fin d → Bool} (hxy : x ≠ y)
    (hflip : ∀ k : Fin d, y ≠ isingFlipSite x k) : isingStarMetropolis β K x y = 0 := by
  have hex : ¬ ∃ k : Fin d, y = isingFlipSite x k := fun ⟨k, hk⟩ ↦ hflip k hk
  simp [isingStarMetropolis_apply, hxy, hex]
/-- `isingStarMetropolis β K` satisfies detailed balance with respect to `isingStarGibbs β K`. -/
theorem isReversibleMeasure_isingStarMetropolis :
    IsReversibleMeasure (isingStarMetropolis β K) (isingStarGibbs β K) := by
  rw [isReversibleMeasure_iff]; intro x y; by_cases hxy : x = y; · subst hxy; rfl
  · by_cases hex : ∃ k : Fin d, y = isingFlipSite x k
    · obtain ⟨k, rfl⟩ := hex
      have hback : isingStarMetropolis β K (isingFlipSite x k) x = (1 / (2 * (d : ℝ))) * min 1
          (Real.exp (-β * (isingStarHamiltonian K x -
            isingStarHamiltonian K (isingFlipSite x k)))) := by
        simpa [isingFlipSite_isingFlipSite] using isingStarMetropolis_flip β K (isingFlipSite x k) k
      rw [isingStarMetropolis_flip, hback, isingStarGibbs_def, isingStarGibbs_def]
      set a := -β * isingStarHamiltonian K x
      set b := -β * isingStarHamiltonian K (isingFlipSite x k)
      have hexp : Real.exp a * min 1 (Real.exp (b - a)) = Real.exp b * min 1 (Real.exp (a - b)) :=
        by rw [mul_min_of_nonneg _ _ (Real.exp_pos a).le, mul_one, ← Real.exp_add, add_sub_cancel,
          min_comm, mul_min_of_nonneg _ _ (Real.exp_pos b).le, mul_one, ← Real.exp_add,
          add_sub_cancel]
      rw [show -β * (isingStarHamiltonian K (isingFlipSite x k) - isingStarHamiltonian K x) =
          b - a by dsimp only [a, b]; ring,
        show -β * (isingStarHamiltonian K x - isingStarHamiltonian K (isingFlipSite x k)) =
          a - b by dsimp only [a, b]; ring]
      linear_combination ((1 / (2 * (d : ℝ))) / isingStarPartition β K) * hexp
    · rw [isingStarMetropolis_eq_zero_of_ne β K hxy (fun k hk ↦ hex ⟨k, hk⟩),
        isingStarMetropolis_eq_zero_of_ne β K (Ne.symm hxy)
          (fun k hk ↦ hex ⟨k, by rw [hk, isingFlipSite_isingFlipSite]⟩), mul_zero, mul_zero]
/-- Spin-reversal equivariance of the Metropolis kernel: $P_\beta(-x, -y) = P_\beta(x, y)$. -/
@[simp, grind =] theorem isingStarMetropolis_flipConfig (x y : Fin d → Bool) :
    isingStarMetropolis β K (flipConfig x) (flipConfig y) = isingStarMetropolis β K x y := by
  simp only [isingStarMetropolis_apply, flipConfig_injective.eq_iff, ← flipConfig_isingFlipSite,
    isingStarHamiltonian_flipConfig]
end MetropolisGeneral

section MetropolisPos
variable {d : ℕ} (hd : 0 < d) (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
include hd
/-- Laziness of `isingStarMetropolis`: $P_\beta(x, x) \ge 1 / 2$ whenever $0 < d$. -/
theorem half_le_isingStarMetropolis_self (x : Fin d → Bool) :
    (1 / 2 : ℝ) ≤ isingStarMetropolis β K x x := by
  simp only [isingStarMetropolis_apply, ↓reduceIte]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsum : (∑ k : Fin d, (1 / (2 * (d : ℝ))) * min 1 (Real.exp (-β *
      (isingStarHamiltonian K (isingFlipSite x k) - isingStarHamiltonian K x)))) ≤ 1 / 2 := by
    refine (Finset.sum_le_sum fun _ _ ↦ mul_le_of_le_one_right (by positivity)
      (min_le_left _ _)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne']
  linarith
/-- For `0 < d`, `isingStarMetropolis β K` is row-stochastic. -/
theorem isStochasticMatrix_isingStarMetropolis : IsStochasticMatrix (isingStarMetropolis β K) := by
  rw [isStochasticMatrix_iff]; refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · by_cases hxy : x = y; · subst hxy; linarith [half_le_isingStarMetropolis_self hd β K x]
    · by_cases hex : ∃ k : Fin d, y = isingFlipSite x k
      · obtain ⟨k, rfl⟩ := hex; exact (isingStarMetropolis_flip_pos β K x k).le
      · rw [isingStarMetropolis_eq_zero_of_ne β K hxy (fun k hk ↦ hex ⟨k, hk⟩)]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), isingStarMetropolis_self]
    have himg : (∑ y ∈ Finset.univ.erase x, isingStarMetropolis β K x y) =
        ∑ y ∈ Finset.univ.image (isingFlipSite x), isingStarMetropolis β K x y :=
      (Finset.sum_subset (fun y hy ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_erase.mpr ⟨isingFlipSite_ne_self x k, Finset.mem_univ _⟩)
        (fun y hy hnot ↦ isingStarMetropolis_eq_zero_of_ne β K (Ne.symm (Finset.mem_erase.mp hy).1)
          fun k hk ↦ hnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩))).symm
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ isingFlipSite_injective_site h)]; ring
/-- For `0 < d`, `isingStarGibbs β K` is stationary for `isingStarMetropolis β K`. -/
theorem isStationaryMeasure_isingStarMetropolis :
    IsStationaryMeasure (isingStarMetropolis β K) (isingStarGibbs β K) :=
  (isReversibleMeasure_isingStarMetropolis β K).isStationaryMeasure
    (isStochasticMatrix_isingStarMetropolis hd β K)
private lemma pow_isingStarMetropolis_foldl_pos : ∀ (l : List (Fin d)) (x : Fin d → Bool),
    0 < (isingStarMetropolis β K ^ l.length) x (l.foldl isingFlipSite x)
  | [], _ => by simp
  | k :: tl, x => by
    have h1 : 0 < (isingStarMetropolis β K ^ 1) x (isingFlipSite x k) := by
      rw [pow_one]; exact isingStarMetropolis_flip_pos β K x k
    simpa [List.length_cons, Nat.add_comm] using Matrix.pow_apply_add_pos_of_pos
      (isStochasticMatrix_isingStarMetropolis hd β K).nonneg h1
      (pow_isingStarMetropolis_foldl_pos tl (isingFlipSite x k))
private lemma pow_isingStarMetropolis_diag_pos (x : Fin d → Bool) :
    ∀ n : ℕ, 0 < (isingStarMetropolis β K ^ n) x x
  | 0 => by simp
  | n + 1 => Matrix.pow_apply_add_pos_of_pos (isStochasticMatrix_isingStarMetropolis hd β K).nonneg
      (pow_isingStarMetropolis_diag_pos x n)
      (by rw [pow_one]; linarith [half_le_isingStarMetropolis_self hd β K x])
/-- For `0 < d`, the Metropolis transition matrix `isingStarMetropolis β K` is irreducible. -/
theorem isIrreducible_isingStarMetropolis : (isingStarMetropolis β K).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_forall_hasAccess
    (isStochasticMatrix_isingStarMetropolis hd β K).nonneg]; intro x y; by_cases hxy : x = y
  · subst hxy; exact Matrix.hasAccess_of_pos
      (by linarith [half_le_isingStarMetropolis_self hd β K x])
  · obtain ⟨p, hp⟩ := exists_isingFlipSite_path x y
    have hpos := pow_isingStarMetropolis_foldl_pos hd β K (List.ofFn p) x; rw [hp] at hpos
    exact ⟨(List.ofFn p).length, by
      rw [List.length_ofFn]; exact Nat.one_le_iff_ne_zero.mpr (hammingDist_ne_zero.mpr hxy), hpos⟩
/-- For `0 < d`, `isingStarMetropolis β K` is aperiodic. -/
theorem isAperiodic_isingStarMetropolis : (isingStarMetropolis β K).IsAperiodic :=
  (Matrix.isAperiodic_iff _).mpr fun x ↦ ⟨0, fun k _ ↦ pow_isingStarMetropolis_diag_pos hd β K x k⟩
/-- For `0 < d`, `isingStarMetropolis β K` is primitive. -/
theorem isPrimitive_isingStarMetropolis : (isingStarMetropolis β K).IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mpr
    ⟨isIrreducible_isingStarMetropolis hd β K, isAperiodic_isingStarMetropolis hd β K⟩
end MetropolisPos

section MetropolisThree
variable {d : ℕ} (hd : 3 ≤ d) (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
include hd
/-- When $d \ge 3$, no single-site Metropolis move reverses all spins: $P_\beta(x, -x) = 0$. -/
theorem isingStarMetropolis_flipConfig_right_eq_zero (x : Fin d → Bool) :
    isingStarMetropolis β K x (flipConfig x) = 0 := by
  refine isingStarMetropolis_eq_zero_of_ne β K (flipConfig_ne_self_of_pos (by omega) x).symm
    fun k hk ↦ by
      have h1 := hammingDist_flipConfig x
      rw [Fintype.card_fin, hk, hammingDist_isingFlipSite_self] at h1; omega
/-- When $d \ge 3$, $P_\beta(x, -x^{(k)}) = 0$ for every coordinate $k \in \mathrm{Fin}\,d$. -/
theorem isingStarMetropolis_flipConfig_isingFlipSite_eq_zero (x : Fin d → Bool) (k : Fin d) :
    isingStarMetropolis β K x (flipConfig (isingFlipSite x k)) = 0 := by
  have hdist := hammingDist_flipConfig_isingFlipSite x k
  refine isingStarMetropolis_eq_zero_of_ne β K
    (fun hxy ↦ by rw [← hxy, hammingDist_self] at hdist; omega)
    (fun j hj ↦ by rw [hj, hammingDist_isingFlipSite_self] at hdist; omega)
end MetropolisThree
end MetropolisKernel

/-! ### 3. Spin-reversal kernel, relative-spin projection, and projected transitions -/

section SpinOrbitAndProjection
/-- Global spin-reversal permutation matrix $R(x, y) = \mathbf{1}_{\{y = -x\}}$. -/
def spinReversalMatrix (d : ℕ) : Matrix (Fin d → Bool) (Fin d → Bool) ℝ :=
  Matrix.of fun x y ↦ if y = flipConfig x then 1 else 0
theorem spinReversalMatrix_def (d : ℕ) :
    spinReversalMatrix d = Matrix.of fun x y ↦ if y = flipConfig x then 1 else 0 := rfl
@[simp, grind =] theorem spinReversalMatrix_apply (d : ℕ) (x y : Fin d → Bool) :
    spinReversalMatrix d x y = if y = flipConfig x then 1 else 0 := rfl
@[simp, grind =] theorem spinReversalMatrix_mulVec (d : ℕ) (f : (Fin d → Bool) → ℝ)
    (x : Fin d → Bool) : (spinReversalMatrix d *ᵥ f) x = f (flipConfig x) := by
  simp [Matrix.mulVec, dotProduct, spinReversalMatrix_apply]
/-- `spinReversalMatrix d` is symmetric. -/
theorem isSymm_spinReversalMatrix (d : ℕ) : (spinReversalMatrix d).IsSymm := by
  ext x y; simp only [Matrix.transpose_apply, spinReversalMatrix_apply]
  have hiff : (x = flipConfig y) ↔ (y = flipConfig x) :=
    ⟨fun h ↦ by rw [h, flipConfig_flipConfig], fun h ↦ by rw [h, flipConfig_flipConfig]⟩
  simp [hiff]
@[simp, grind =] theorem spinReversalMatrix_mul_self (d : ℕ) :
    spinReversalMatrix d * spinReversalMatrix d = 1 := by
  ext x y; rw [Matrix.mul_apply, Fintype.sum_eq_single (flipConfig x)
    (fun z hz ↦ by simp [spinReversalMatrix_apply, hz])]
  simp [spinReversalMatrix_apply, Matrix.one_apply, eq_comm]
/-- `spinReversalMatrix d` is row-stochastic. -/
theorem isStochasticMatrix_spinReversalMatrix (d : ℕ) :
    IsStochasticMatrix (spinReversalMatrix d) := (isStochasticMatrix_iff _).mpr
  ⟨fun x y ↦ by rw [spinReversalMatrix_apply]; split_ifs <;> positivity,
    fun x ↦ by simp [spinReversalMatrix_apply]⟩

/-- Spin-orbit averaging kernel $G = \frac{1}{2}(I + R)$ drawing uniformly from $\{x, -x\}$. -/
noncomputable def spinOrbitGibbs (d : ℕ) : Matrix (Fin d → Bool) (Fin d → Bool) ℝ :=
  (1 / 2 : ℝ) • (1 + spinReversalMatrix d)
theorem spinOrbitGibbs_def (d : ℕ) :
    spinOrbitGibbs d = (1 / 2 : ℝ) • (1 + spinReversalMatrix d) := rfl
@[simp, grind =] theorem spinOrbitGibbs_apply (d : ℕ) (x y : Fin d → Bool) :
    spinOrbitGibbs d x y =
      (1 / 2 : ℝ) * ((if x = y then 1 else 0) + if y = flipConfig x then 1 else 0) := by
  simp [spinOrbitGibbs_def, Matrix.one_apply]
/-- Diagonal entry $G(x, x) = 1 / 2$ of `spinOrbitGibbs d` when `0 < d`. -/
theorem spinOrbitGibbs_self {d : ℕ} (hd : 0 < d) (x : Fin d → Bool) :
    spinOrbitGibbs d x x = 1 / 2 := by
  simp [spinOrbitGibbs_apply, (flipConfig_ne_self_of_pos hd x).symm]
/-- Spin-reversal entry $G(x, -x) = 1 / 2$ of `spinOrbitGibbs d` when `0 < d`. -/
theorem spinOrbitGibbs_flipConfig {d : ℕ} (hd : 0 < d) (x : Fin d → Bool) :
    spinOrbitGibbs d x (flipConfig x) = 1 / 2 := by
  simp [spinOrbitGibbs_apply, (flipConfig_ne_self_of_pos hd x).symm]
/-- Off-orbit entries of `spinOrbitGibbs d` vanish. -/
theorem spinOrbitGibbs_eq_zero_of_ne {d : ℕ} {x y : Fin d → Bool} (h1 : y ≠ x)
    (h2 : y ≠ flipConfig x) : spinOrbitGibbs d x y = 0 := by
  simp [spinOrbitGibbs_apply, Ne.symm h1, h2]
/-- `spinOrbitGibbs d` is row-stochastic. -/
theorem isStochasticMatrix_spinOrbitGibbs (d : ℕ) : IsStochasticMatrix (spinOrbitGibbs d) := by
  rw [spinOrbitGibbs_def, ← Matrix.lazyChain_def]
  exact Matrix.isStochasticMatrix_lazyChain (isStochasticMatrix_spinReversalMatrix d)
@[simp, grind =] theorem spinOrbitGibbs_mul_self (d : ℕ) :
    spinOrbitGibbs d * spinOrbitGibbs d = spinOrbitGibbs d := by
  ext x y; simp only [spinOrbitGibbs_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, spinReversalMatrix_mul_self,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring

variable {d : ℕ}
/-- Multiplicatively group-averaged Metropolis kernel $G P_\beta G$. -/
noncomputable def isingStarMultAvg (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    Matrix (Fin d → Bool) (Fin d → Bool) ℝ :=
  spinOrbitGibbs d * isingStarMetropolis β K * spinOrbitGibbs d
theorem isingStarMultAvg_def (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    isingStarMultAvg β K = spinOrbitGibbs d * isingStarMetropolis β K * spinOrbitGibbs d := rfl
/-- Additively group-averaged Metropolis kernel $\frac{1}{2}(P_\beta + G)$. -/
noncomputable def isingStarAddAvg (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    Matrix (Fin d → Bool) (Fin d → Bool) ℝ :=
  (1 / 2 : ℝ) • (isingStarMetropolis β K + spinOrbitGibbs d)
theorem isingStarAddAvg_def (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) :
    isingStarAddAvg β K = (1 / 2 : ℝ) • (isingStarMetropolis β K + spinOrbitGibbs d) := rfl

/-- Relative-spin projection $z_i = x_0 x_i$ (`x ⟨0, hd⟩ == x ⟨i.1 + 1, _⟩`). -/
def isingStarRelSpin (x : Fin d → Bool) : Fin (d - 1) → Bool :=
  fun i ↦ if hd : 0 < d then (x ⟨0, hd⟩ == x ⟨i.1 + 1, by omega⟩) else false
theorem isingStarRelSpin_def (x : Fin d → Bool) : isingStarRelSpin x =
    fun i ↦ if hd : 0 < d then (x ⟨0, hd⟩ == x ⟨i.1 + 1, by omega⟩) else false := rfl
/-- Coordinatewise evaluation of `isingStarRelSpin` for `0 < d`. -/
theorem isingStarRelSpin_apply_of_pos (hd : 0 < d) (x : Fin d → Bool) (i : Fin (d - 1)) :
    isingStarRelSpin x i = (x (isingStarCentre hd) == x (isingStarLeaf i)) := by
  simp [isingStarRelSpin_def, hd, isingStarCentre_def, isingStarLeaf_def]
/-- Product formula for relative spins: `isingSpin (isingStarRelSpin x i) = x_0 * x_{i+1}`. -/
theorem isingSpin_isingStarRelSpin (hd : 0 < d) (x : Fin d → Bool) (i : Fin (d - 1)) :
    isingSpin (isingStarRelSpin x i) =
      isingSpin (x ⟨0, hd⟩) * isingSpin (x ⟨i.1 + 1, by omega⟩) := by
  rw [isingStarRelSpin_apply_of_pos hd]; dsimp only [isingStarCentre, isingStarLeaf]
  cases x ⟨0, hd⟩ <;> cases x ⟨i.1 + 1, by omega⟩ <;> norm_num
@[simp, grind =] theorem isingStarRelSpin_flipConfig (x : Fin d → Bool) :
    isingStarRelSpin (flipConfig x) = isingStarRelSpin x := by
  ext i; simp only [isingStarRelSpin_def, flipConfig_apply]; split_ifs with hd
  · cases x ⟨0, hd⟩ <;> cases x ⟨i.1 + 1, by omega⟩ <;> rfl
  · rfl
@[simp, grind =] theorem isingStarRelSpin_isingFlipSite_centre (hd : 0 < d) (x : Fin d → Bool) :
    isingStarRelSpin (isingFlipSite x (isingStarCentre hd)) = flipConfig (isingStarRelSpin x) := by
  ext i; rw [isingStarRelSpin_apply_of_pos hd, flipConfig_apply, isingStarRelSpin_apply_of_pos hd,
    isingFlipSite_same, isingFlipSite_ne x (isingStarLeaf_ne_isingStarCentre hd i)]
  cases x (isingStarCentre hd) <;> cases x (isingStarLeaf i) <;> rfl
@[simp, grind =] theorem isingStarRelSpin_isingFlipSite_leaf (x : Fin d → Bool) (i : Fin (d - 1)) :
    isingStarRelSpin (isingFlipSite x (isingStarLeaf i)) =
      isingFlipSite (isingStarRelSpin x) i := by
  have hd : 0 < d := by have := i.isLt; omega
  ext j; rw [isingStarRelSpin_apply_of_pos hd,
    isingFlipSite_ne x (isingStarCentre_ne_isingStarLeaf hd i)]
  by_cases hji : j = i
  · subst hji; rw [isingFlipSite_same, isingFlipSite_same, isingStarRelSpin_apply_of_pos hd]
    cases x (isingStarCentre hd) <;> cases x (isingStarLeaf j) <;> rfl
  · rw [isingFlipSite_ne x (fun h ↦ hji (isingStarLeaf_injective h)), isingFlipSite_ne _ hji,
      isingStarRelSpin_apply_of_pos hd]

/-- Canonical bijection `x ↦ (x_0, z)` between `Fin d → Bool` and `Bool × (Fin (d - 1) → Bool)`. -/
def isingStarCentreRelEquiv (hd : 0 < d) : (Fin d → Bool) ≃ Bool × (Fin (d - 1) → Bool) where
  toFun x := (x ⟨0, hd⟩, isingStarRelSpin x)
  invFun p k := if hk : k.1 = 0 then p.1 else (p.1 == p.2 ⟨k.1 - 1, by omega⟩)
  left_inv x := by
    ext k; dsimp only; split_ifs with hk; · exact congrArg x (Fin.ext hk).symm
    · have hrel : isingStarRelSpin x ⟨k.1 - 1, by omega⟩ = (x ⟨0, hd⟩ == x k) := by
        rw [isingStarRelSpin_apply_of_pos hd]; congr 2
        exact Fin.ext (by rw [val_isingStarLeaf]; dsimp only; omega)
      rw [hrel]; cases x ⟨0, hd⟩ <;> cases x k <;> rfl
  right_inv p := by
    rcases p with ⟨b, z⟩; refine Prod.ext rfl (funext fun i ↦ ?_); dsimp only
    rw [isingStarRelSpin_apply_of_pos hd]; dsimp only [isingStarCentre, isingStarLeaf]
    have hne : ¬ (i.1 + 1 = 0) := Nat.succ_ne_zero i.1
    simp only [hne, ↓reduceDIte, add_tsub_cancel_right]; cases b <;> cases z i <;> rfl
theorem isingStarCentreRelEquiv_def (hd : 0 < d) (x : Fin d → Bool) :
    isingStarCentreRelEquiv hd x = (x ⟨0, hd⟩, isingStarRelSpin x) := rfl
@[simp, grind =] theorem isingStarCentreRelEquiv_apply (hd : 0 < d) (x : Fin d → Bool) :
    isingStarCentreRelEquiv hd x = (x ⟨0, hd⟩, isingStarRelSpin x) := rfl
@[simp, grind =] theorem isingStarRelSpin_isingStarCentreRelEquiv_symm (hd : 0 < d) (b : Bool)
    (z : Fin (d - 1) → Bool) :
    isingStarRelSpin ((isingStarCentreRelEquiv hd).symm (b, z)) = z :=
  congrArg Prod.snd ((isingStarCentreRelEquiv hd).apply_symm_apply (b, z))
/-- For `0 < d`, `isingStarRelSpin` is surjective. -/
theorem surjective_isingStarRelSpin (hd : 0 < d) :
    Function.Surjective (isingStarRelSpin (d := d)) := fun z ↦
  ⟨(isingStarCentreRelEquiv hd).symm (true, z),
    isingStarRelSpin_isingStarCentreRelEquiv_symm hd true z⟩
/-- For `0 < d`, `isingStarRelSpin x = isingStarRelSpin y` iff `y ∈ {x, -x}`. -/
theorem isingStarRelSpin_eq_iff (hd : 0 < d) (x y : Fin d → Bool) :
    isingStarRelSpin x = isingStarRelSpin y ↔ y = x ∨ y = flipConfig x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun hy ↦ hy ▸ rfl)
    (fun hy ↦ hy ▸ (isingStarRelSpin_flipConfig x).symm)⟩
  by_cases h0 : y ⟨0, hd⟩ = x ⟨0, hd⟩
  · exact Or.inl <| (isingStarCentreRelEquiv hd).injective <| Prod.ext h0 h.symm
  · have h0' : y ⟨0, hd⟩ = flipConfig x ⟨0, hd⟩ := by
      rw [flipConfig_apply]; cases hx : x ⟨0, hd⟩ <;> cases hy : y ⟨0, hd⟩ <;> simp_all
    exact Or.inr <| (isingStarCentreRelEquiv hd).injective <|
      Prod.ext h0' (h.symm.trans (isingStarRelSpin_flipConfig x).symm)
private lemma sum_ite_isingStarRelSpin_eq (hd : 0 < d) (F : (Fin d → Bool) → ℝ)
    (x₀ : Fin d → Bool) :
    (∑ x : Fin d → Bool, if isingStarRelSpin x = isingStarRelSpin x₀ then F x else 0) =
      F x₀ + F (flipConfig x₀) := by
  have hfilt : Finset.univ.filter (fun x : Fin d → Bool ↦
        isingStarRelSpin x = isingStarRelSpin x₀) = {x₀, flipConfig x₀} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]; rw [eq_comm, isingStarRelSpin_eq_iff hd x₀ x]
  rw [← Finset.sum_filter, hfilt, Finset.sum_pair (flipConfig_ne_self_of_pos hd x₀).symm]
end SpinOrbitAndProjection

section RelativeObservables
variable {m : ℕ}
/-- Relative-spin magnetization $S(z) = \sum_{i=1}^m z_i$. -/
def isingStarRelSum (z : Fin m → Bool) : ℝ := ∑ i : Fin m, isingSpin (z i)
theorem isingStarRelSum_def (z : Fin m → Bool) :
    isingStarRelSum z = ∑ i : Fin m, isingSpin (z i) := rfl
@[simp, grind =] theorem isingStarRelSum_flipConfig (z : Fin m → Bool) :
    isingStarRelSum (flipConfig z) = -isingStarRelSum z := by
  simp [isingStarRelSum_def, Finset.sum_neg_distrib]
/-- Single-site flip increment $S(z^{(i)}) - S(z) = -2 z_i$. -/
theorem isingStarRelSum_isingFlipSite_sub (z : Fin m → Bool) (i : Fin m) :
    isingStarRelSum (isingFlipSite z i) - isingStarRelSum z = -2 * isingSpin (z i) := by
  rw [isingStarRelSum_def, isingStarRelSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j ↦ isingSpin (z j)) (Finset.mem_univ i),
    isingFlipSite_same, isingSpin_not, show (∑ j ∈ Finset.univ.erase i,
      isingSpin (isingFlipSite z i j)) = ∑ j ∈ Finset.univ.erase i, isingSpin (z j) from
      Finset.sum_congr rfl fun j hj ↦ by rw [isingFlipSite_ne z (Finset.mem_erase.mp hj).1]]; ring

/-- Relative-spin leaf interaction $V(z) = \sum_{1 \le i < j \le m} K_{i,j} z_i z_j$. -/
def isingStarRelInteraction (K : Matrix (Fin m) (Fin m) ℝ) (z : Fin m → Bool) : ℝ :=
  ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), K i j * isingSpin (z i) * isingSpin (z j)
theorem isingStarRelInteraction_def (K : Matrix (Fin m) (Fin m) ℝ) (z : Fin m → Bool) :
    isingStarRelInteraction K z = ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
      K i j * isingSpin (z i) * isingSpin (z j) := rfl
@[simp, grind =] theorem isingStarRelInteraction_flipConfig (K : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin m → Bool) : isingStarRelInteraction K (flipConfig z) = isingStarRelInteraction K z :=
  by simp only [isingStarRelInteraction_def, flipConfig_apply, isingSpin_not]
     exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Zero-diagonal symmetric double-sum formula $V(z) = \frac{1}{2}\sum_{i,j} K_{i,j}z_i z_j$. -/
theorem isingStarRelInteraction_eq_half_sum {K : Matrix (Fin m) (Fin m) ℝ} (hK_symm : K.IsSymm)
    (hK_diag : ∀ i, K i i = 0) (z : Fin m → Bool) : isingStarRelInteraction K z =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, K i j * isingSpin (z i) * isingSpin (z j) := by
  rw [isingStarRelInteraction_def]
  have h2 := two_mul_sum_filter_lt_eq_sum_erase
    (fun i j ↦ K i j * isingSpin (z i) * isingSpin (z j))
    (fun i j ↦ by rw [hK_symm.apply j i]; ring)
  have hfull : (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, K i j * isingSpin (z i) * isingSpin (z j)) =
      ∑ i : Fin m, ∑ j : Fin m, K i j * isingSpin (z i) * isingSpin (z j) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hK_diag i, zero_mul, zero_mul, zero_add]
  linarith
/-- Flip increment $V(z^{(i)}) - V(z) = -2 z_i \sum_{j \ne i} K_{i,j} z_j$ for symmetric `K`. -/
theorem isingStarRelInteraction_isingFlipSite_sub {K : Matrix (Fin m) (Fin m) ℝ}
    (hK_symm : K.IsSymm) (z : Fin m → Bool) (i : Fin m) :
    isingStarRelInteraction K (isingFlipSite z i) - isingStarRelInteraction K z =
      -2 * isingSpin (z i) * ∑ j ∈ Finset.univ.erase i, K i j * isingSpin (z j) := by
  have h1 := two_mul_sum_filter_lt_eq_sum_erase
    (fun a b ↦ K a b * isingSpin (isingFlipSite z i a) * isingSpin (isingFlipSite z i b))
    (fun a b ↦ by rw [hK_symm.apply b a]; ring)
  have h2 := two_mul_sum_filter_lt_eq_sum_erase
    (fun a b ↦ K a b * isingSpin (z a) * isingSpin (z b))
    (fun a b ↦ by rw [hK_symm.apply b a]; ring)
  rw [← isingStarRelInteraction_def] at h1 h2
  set D : Fin m → Fin m → ℝ := fun a b ↦
    K a b * isingSpin (isingFlipSite z i a) * isingSpin (isingFlipSite z i b) -
      K a b * isingSpin (z a) * isingSpin (z b)
  have hsub : (∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
        K a b * isingSpin (isingFlipSite z i a) * isingSpin (isingFlipSite z i b)) -
      (∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, K a b * isingSpin (z a) * isingSpin (z b)) =
      ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, D a b := by simp_rw [D, Finset.sum_sub_distrib]
  have hD : (∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, D a b) =
      -4 * isingSpin (z i) * ∑ j ∈ Finset.univ.erase i, K i j * isingSpin (z j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrow : (∑ b ∈ Finset.univ.erase i, D i b) =
        -2 * isingSpin (z i) * ∑ j ∈ Finset.univ.erase i, K i j * isingSpin (z j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_; dsimp only [D]
      rw [isingFlipSite_same, isingSpin_not, isingFlipSite_ne z (Finset.mem_erase.mp hj).1]; ring
    have hcol : (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase a, D a b) =
        -2 * isingSpin (z i) * ∑ j ∈ Finset.univ.erase i, K i j * isingSpin (z j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hai : a ≠ i := (Finset.mem_erase.mp ha).1; rw [Finset.sum_eq_single i]
      · dsimp only [D]
        rw [isingFlipSite_ne z hai, isingFlipSite_same, isingSpin_not, hK_symm.apply i a]; ring
      · intro b _ hbi; dsimp only [D]; rw [isingFlipSite_ne z hai, isingFlipSite_ne z hbi, sub_self]
      · intro hi; exact absurd (Finset.mem_erase.mpr ⟨hai.symm, Finset.mem_univ i⟩) hi
    rw [hrow, hcol]; ring
  linarith

/-- Effective local field $h_i(z_{-i}) = 1 + \sum_{j \ne i} K_{i,j} z_j$ on relative spin $i$. -/
def isingStarLocalField (K : Matrix (Fin m) (Fin m) ℝ) (z : Fin m → Bool) (i : Fin m) : ℝ :=
  1 + ∑ j ∈ Finset.univ.erase i, K i j * isingSpin (z j)
theorem isingStarLocalField_def (K : Matrix (Fin m) (Fin m) ℝ) (z : Fin m → Bool) (i : Fin m) :
    isingStarLocalField K z i = 1 + ∑ j ∈ Finset.univ.erase i, K i j * isingSpin (z j) := rfl
/-- Uniform lower bound $h_i(z_{-i}) \ge 1 - \kappa(K)$ on the local field. -/
theorem one_sub_isingStarKappa_le_isingStarLocalField (K : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin m → Bool) (i : Fin m) : 1 - isingStarKappa K ≤ isingStarLocalField K z i := by
  rw [isingStarLocalField_def]
  linarith [(abs_le.mp (abs_sum_erase_mul_isingSpin_le_isingStarKappa K z i)).1]
/-- Combined flip increment $[S(z^{(i)}) + V(z^{(i)})] - [S(z) + V(z)] = -2 z_i h_i(z_{-i})$. -/
theorem isingStarRelSum_add_relInteraction_isingFlipSite_sub {K : Matrix (Fin m) (Fin m) ℝ}
    (hK_symm : K.IsSymm) (z : Fin m → Bool) (i : Fin m) :
    (isingStarRelSum (isingFlipSite z i) + isingStarRelInteraction K (isingFlipSite z i)) -
      (isingStarRelSum z + isingStarRelInteraction K z) =
      -2 * isingSpin (z i) * isingStarLocalField K z i := by
  rw [isingStarLocalField_def]; linarith [isingStarRelSum_isingFlipSite_sub z i,
    isingStarRelInteraction_isingFlipSite_sub hK_symm z i]
end RelativeObservables

section ProjectedChain
section ProjDefs
variable {d : ℕ} (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
/-- Projected stationary distribution $\overline{\pi_\beta}$ on `Fin (d - 1) → Bool`. -/
noncomputable def isingStarProjDist : (Fin (d - 1) → Bool) → ℝ :=
  blockMass (isingStarGibbs β K) isingStarRelSpin
theorem isingStarProjDist_def :
    isingStarProjDist β K = blockMass (isingStarGibbs β K) isingStarRelSpin := rfl
/-- `isingStarProjDist β K` is a probability distribution on `Fin (d - 1) → Bool`. -/
theorem isProbDist_isingStarProjDist : IsProbDist (isingStarProjDist β K) :=
  isProbDist_blockMass (isProbDist_isingStarGibbs β K) isingStarRelSpin
/-- Projection Markov chain $\overline{P_\beta}$ on `Fin (d - 1) → Bool`. -/
noncomputable def isingStarProjChain : Matrix (Fin (d - 1) → Bool) (Fin (d - 1) → Bool) ℝ :=
  projChain (isingStarGibbs β K) isingStarRelSpin (isingStarMetropolis β K)
theorem isingStarProjChain_def : isingStarProjChain β K =
    projChain (isingStarGibbs β K) isingStarRelSpin (isingStarMetropolis β K) := rfl
end ProjDefs

section ProjPos
variable {d : ℕ} (hd : 0 < d) (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
include hd
/-- For `0 < d`, $H(x) = -[S(z) + V(z)]$ where $z = \mathrm{isingStarRelSpin}(x)$. -/
theorem isingStarHamiltonian_eq_neg_add_rel (x : Fin d → Bool) : isingStarHamiltonian K x =
    -(isingStarRelSum (isingStarRelSpin x) + isingStarRelInteraction K (isingStarRelSpin x)) := by
  rw [isingStarHamiltonian_def, isingStarRelSum_def, isingStarRelInteraction_def]
  simp only [hd, ↓reduceDIte]
  have h1 : -isingSpin (x ⟨0, hd⟩) * (∑ i : Fin (d - 1), isingSpin (x ⟨i.1 + 1, by omega⟩)) =
      -∑ i : Fin (d - 1), isingSpin (isingStarRelSpin x i) := by
    rw [neg_mul, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (isingSpin_isingStarRelSpin hd x i).symm
  have h2 : (∑ i : Fin (d - 1), ∑ j ∈ Finset.univ.filter (i < ·),
        K i j * isingSpin (x ⟨i.1 + 1, by omega⟩) * isingSpin (x ⟨j.1 + 1, by omega⟩)) =
      ∑ i : Fin (d - 1), ∑ j ∈ Finset.univ.filter (i < ·),
        K i j * isingSpin (isingStarRelSpin x i) * isingSpin (isingStarRelSpin x j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [isingSpin_isingStarRelSpin hd x i, isingSpin_isingStarRelSpin hd x j]
      linear_combination -K i j * isingSpin (x ⟨i.1 + 1, by omega⟩) *
        isingSpin (x ⟨j.1 + 1, by omega⟩) * isingSpin_sq (x ⟨0, hd⟩)
  linarith
/-- Partition function formula $\mathcal{Z}_\beta = 2 \sum_z e^{\beta [S(z) + V(z)]}$ (`0 < d`). -/
theorem isingStarPartition_eq_two_mul_sum : isingStarPartition β K = 2 * ∑ z : Fin (d - 1) → Bool,
    Real.exp (β * (isingStarRelSum z + isingStarRelInteraction K z)) := by
  rw [isingStarPartition_def, ← Equiv.sum_comp (isingStarCentreRelEquiv hd).symm,
    Fintype.sum_prod_type]
  have hneg (z : Fin (d - 1) → Bool) : -β * -(isingStarRelSum z + isingStarRelInteraction K z) =
    β * (isingStarRelSum z + isingStarRelInteraction K z) := by ring
  simp only [Fintype.sum_bool, isingStarHamiltonian_eq_neg_add_rel hd,
    isingStarRelSpin_isingStarCentreRelEquiv_symm, hneg]; ring
/-- Orbit block mass $\overline{\pi_\beta}(z) = 2 e^{\beta [S(z) + V(z)]} / \mathcal{Z}_\beta$. -/
theorem blockMass_isingStarGibbs_isingStarRelSpin (z : Fin (d - 1) → Bool) :
    blockMass (isingStarGibbs β K) isingStarRelSpin z =
      2 * Real.exp (β * (isingStarRelSum z + isingStarRelInteraction K z)) /
        isingStarPartition β K := by
  obtain ⟨x₀, rfl⟩ := surjective_isingStarRelSpin hd z
  rw [blockMass_def, sum_ite_isingStarRelSpin_eq hd, isingStarGibbs_flipConfig,
    isingStarGibbs_def, isingStarHamiltonian_eq_neg_add_rel hd]; ring_nf
/-- Explicit formula for `isingStarProjDist β K z` (`0 < d`). -/
theorem isingStarProjDist_apply (z : Fin (d - 1) → Bool) : isingStarProjDist β K z =
    2 * Real.exp (β * (isingStarRelSum z + isingStarRelInteraction K z)) /
      isingStarPartition β K := blockMass_isingStarGibbs_isingStarRelSpin hd β K z
/-- Orbit block mass in terms of any representative: $\overline{\pi_\beta}(z) = 2 \pi_\beta(x)$. -/
theorem blockMass_isingStarGibbs_isingStarRelSpin_apply (x : Fin d → Bool) :
    blockMass (isingStarGibbs β K) isingStarRelSpin (isingStarRelSpin x) =
      2 * isingStarGibbs β K x := by
  rw [blockMass_def, sum_ite_isingStarRelSpin_eq hd, isingStarGibbs_flipConfig]; ring
/-- Every entry of `isingStarProjDist β K` is strictly positive when `0 < d`. -/
theorem isingStarProjDist_pos (z : Fin (d - 1) → Bool) : 0 < isingStarProjDist β K z :=
  blockMass_pos (isingStarGibbs_pos β K) (surjective_isingStarRelSpin hd) z
/-- For `0 < d`, `gibbsKernel (isingStarGibbs β K) isingStarRelSpin = spinOrbitGibbs d`. -/
theorem gibbsKernel_isingStarGibbs_isingStarRelSpin :
    gibbsKernel (isingStarGibbs β K) isingStarRelSpin = spinOrbitGibbs d := by
  ext x y
  have hrel : (isingStarRelSpin y = isingStarRelSpin x) ↔ (y = x ∨ y = flipConfig x) := by
    rw [eq_comm, isingStarRelSpin_eq_iff hd x y]
  simp only [gibbsKernel_apply, hrel, blockMass_isingStarGibbs_isingStarRelSpin_apply hd]
  have hπx : isingStarGibbs β K x ≠ 0 := (isingStarGibbs_pos β K x).ne'
  rcases eq_or_ne y x with rfl | hyx
  · simp only [true_or, ↓reduceIte, spinOrbitGibbs_self hd]; field_simp [hπx]
  · rcases eq_or_ne y (flipConfig x) with rfl | hyf
    · simp only [or_true, ↓reduceIte, isingStarGibbs_flipConfig, spinOrbitGibbs_flipConfig hd]
      field_simp [hπx]
    · simp [hyx, Ne.symm hyx, hyf]
/-- For `0 < d`, `isingStarMultAvg β K` equals the partition Gibbs average $G P_\beta G$. -/
theorem isingStarMultAvg_eq_gibbsAvg : isingStarMultAvg β K =
    gibbsKernel (isingStarGibbs β K) isingStarRelSpin * isingStarMetropolis β K *
      gibbsKernel (isingStarGibbs β K) isingStarRelSpin := by
  rw [isingStarMultAvg_def, gibbsKernel_isingStarGibbs_isingStarRelSpin hd]
/-- Lumpability (`0 < d`): $\overline{P_\beta}(z, w) = P_\beta(x_0, y_0) + P_\beta(x_0, -y_0)$ for
any representatives $x_0 \in O_z$ and $y_0 \in O_w$. -/
theorem isingStarProjChain_isingStarRelSpin (x₀ y₀ : Fin d → Bool) :
    isingStarProjChain β K (isingStarRelSpin x₀) (isingStarRelSpin y₀) =
      isingStarMetropolis β K x₀ y₀ + isingStarMetropolis β K x₀ (flipConfig y₀) := by
  rw [isingStarProjChain_def, projChain_apply, blockMass_isingStarGibbs_isingStarRelSpin_apply hd]
  have hinner : ∀ x : Fin d → Bool, (∑ y : Fin d → Bool,
        if isingStarRelSpin x = isingStarRelSpin x₀ ∧ isingStarRelSpin y = isingStarRelSpin y₀ then
          isingStarGibbs β K x * isingStarMetropolis β K x y else 0) =
      if isingStarRelSpin x = isingStarRelSpin x₀ then
        isingStarGibbs β K x * (isingStarMetropolis β K x y₀ +
          isingStarMetropolis β K x (flipConfig y₀)) else 0 := fun x ↦ by
    by_cases hx : isingStarRelSpin x = isingStarRelSpin x₀
    · simp only [hx, true_and, ↓reduceIte]
      linarith [sum_ite_isingStarRelSpin_eq hd
        (fun y ↦ isingStarGibbs β K x * isingStarMetropolis β K x y) y₀]
    · simp [hx]
  simp_rw [hinner]; rw [sum_ite_isingStarRelSpin_eq hd]
  have h1 : isingStarMetropolis β K (flipConfig x₀) y₀ =
      isingStarMetropolis β K x₀ (flipConfig y₀) := by
    conv_lhs => rw [← flipConfig_flipConfig y₀]
    exact isingStarMetropolis_flipConfig β K x₀ (flipConfig y₀)
  rw [isingStarGibbs_flipConfig, h1, isingStarMetropolis_flipConfig]
  have hπ : isingStarGibbs β K x₀ ≠ 0 := (isingStarGibbs_pos β K x₀).ne'; field_simp [hπ]; ring
/-- For `0 < d`, `isingStarProjChain β K` is row-stochastic. -/
theorem isStochasticMatrix_isingStarProjChain : IsStochasticMatrix (isingStarProjChain β K) :=
  isStochasticMatrix_projChain (isStochasticMatrix_isingStarMetropolis hd β K)
    (isingStarGibbs_pos β K) (surjective_isingStarRelSpin hd)
/-- For `0 < d`, `isingStarProjChain β K` is reversible with respect to `isingStarProjDist β K`. -/
theorem isReversibleMeasure_isingStarProjChain :
    IsReversibleMeasure (isingStarProjChain β K) (isingStarProjDist β K) :=
  isReversibleMeasure_projChain (isReversibleMeasure_isingStarMetropolis β K)
    (isingStarGibbs_pos β K) (surjective_isingStarRelSpin hd)
/-- For `0 < d`, `isingStarProjDist β K` is stationary for `isingStarProjChain β K`. -/
theorem isStationaryMeasure_isingStarProjChain :
    IsStationaryMeasure (isingStarProjChain β K) (isingStarProjDist β K) :=
  isStationaryMeasure_projChain (isStationaryMeasure_isingStarMetropolis hd β K)
    (isingStarGibbs_pos β K) (surjective_isingStarRelSpin hd)
/-- Laziness of the projection chain (`0 < d`): $\overline{P_\beta}(z, z) \ge 1 / 2$. -/
theorem half_le_isingStarProjChain_self (z : Fin (d - 1) → Bool) :
    (1 / 2 : ℝ) ≤ isingStarProjChain β K z z := by
  obtain ⟨x₀, rfl⟩ := surjective_isingStarRelSpin hd z; rw [isingStarProjChain_isingStarRelSpin hd]
  linarith [half_le_isingStarMetropolis_self hd β K x₀,
    (isStochasticMatrix_isingStarMetropolis hd β K).nonneg x₀ (flipConfig x₀)]
end ProjPos

section ProjTransitions
variable {d : ℕ}
/-- Leaf-flip transition of the projection chain (`3 ≤ d`, symmetric `K`):
$\overline{P_\beta}(z, z^{(i)}) = \frac{1}{2d} \min\{1, e^{-2 \beta z_i h_i(z_{-i})}\}$. -/
theorem isingStarProjChain_flip (hd : 3 ≤ d) {K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ}
    (hK_symm : K.IsSymm) (β : ℝ) (z : Fin (d - 1) → Bool) (i : Fin (d - 1)) :
    isingStarProjChain β K z (isingFlipSite z i) = (1 / (2 * (d : ℝ))) *
      min 1 (Real.exp (-2 * β * isingSpin (z i) * isingStarLocalField K z i)) := by
  have hd0 : 0 < d := by omega
  obtain ⟨x₀, rfl⟩ := surjective_isingStarRelSpin hd0 z
  rw [← isingStarRelSpin_isingFlipSite_leaf x₀ i, isingStarProjChain_isingStarRelSpin hd0,
    isingStarMetropolis_flipConfig_isingFlipSite_eq_zero hd, add_zero, isingStarMetropolis_flip,
    isingStarHamiltonian_eq_neg_add_rel hd0, isingStarHamiltonian_eq_neg_add_rel hd0,
    isingStarRelSpin_isingFlipSite_leaf]; congr 2; congr 1
  linear_combination
    β * isingStarRelSum_add_relInteraction_isingFlipSite_sub hK_symm (isingStarRelSpin x₀) i
/-- Centre-flip transition of the projection chain (`3 ≤ d`):
$\overline{P_\beta}(z, -z) = \frac{1}{2d} \min\{1, e^{-2 \beta S(z)}\}$. -/
theorem isingStarProjChain_flipConfig (hd : 3 ≤ d) (β : ℝ)
    (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) (z : Fin (d - 1) → Bool) :
    isingStarProjChain β K z (flipConfig z) =
      (1 / (2 * (d : ℝ))) * min 1 (Real.exp (-2 * β * isingStarRelSum z)) := by
  have hd0 : 0 < d := by omega
  obtain ⟨x₀, rfl⟩ := surjective_isingStarRelSpin hd0 z
  rw [← isingStarRelSpin_isingFlipSite_centre hd0 x₀, isingStarProjChain_isingStarRelSpin hd0,
    isingStarMetropolis_flipConfig_isingFlipSite_eq_zero hd, add_zero, isingStarMetropolis_flip,
    isingStarHamiltonian_eq_neg_add_rel hd0, isingStarHamiltonian_eq_neg_add_rel hd0,
    isingStarRelSpin_isingFlipSite_centre hd0, isingStarRelSum_flipConfig,
    isingStarRelInteraction_flipConfig]; congr 2; congr 1; ring
/-- Off-diagonal entries of `isingStarProjChain β K` vanish outside $\{z^{(i)}\}_i \cup \{-z\}$. -/
theorem isingStarProjChain_eq_zero_of_ne (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
    {z w : Fin (d - 1) → Bool} (hwz : w ≠ z) (hleaf : ∀ i : Fin (d - 1), w ≠ isingFlipSite z i)
    (hflip : w ≠ flipConfig z) : isingStarProjChain β K z w = 0 := by
  by_cases hd : 0 < d
  · obtain ⟨x₀, rfl⟩ := surjective_isingStarRelSpin hd z
    obtain ⟨y₀, rfl⟩ := surjective_isingStarRelSpin hd w
    have hzero : ∀ y : Fin d → Bool, isingStarRelSpin y = isingStarRelSpin y₀ →
        isingStarMetropolis β K x₀ y = 0 := fun y hy ↦
      isingStarMetropolis_eq_zero_of_ne β K (fun hxy ↦ hwz (hy.symm.trans (hxy ▸ rfl))) fun k hk ↦
        by rcases eq_isingStarCentre_or_exists_isingStarLeaf hd k with rfl | ⟨i, rfl⟩
           · exact hflip (hy.symm.trans (hk ▸ isingStarRelSpin_isingFlipSite_centre hd x₀))
           · exact hleaf i (hy.symm.trans (hk ▸ isingStarRelSpin_isingFlipSite_leaf x₀ i))
    rw [isingStarProjChain_isingStarRelSpin hd, hzero y₀ rfl,
      hzero (flipConfig y₀) (isingStarRelSpin_flipConfig y₀), add_zero]
  · have hd0 : d = 0 := by omega
    subst hd0; exact absurd (funext fun i ↦ Fin.elim0 i) hwz
/-- Diagonal entry of `isingStarProjChain β K` (`3 ≤ d`), completing each row to $1$. -/
theorem isingStarProjChain_self (hd : 3 ≤ d) (β : ℝ) (K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
    (z : Fin (d - 1) → Bool) : isingStarProjChain β K z z =
      1 - (∑ i : Fin (d - 1), isingStarProjChain β K z (isingFlipSite z i)) -
        isingStarProjChain β K z (flipConfig z) := by
  have hrow := (isStochasticMatrix_isingStarProjChain (by omega) β K).row_sum z
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at hrow
  have hfz : flipConfig z ≠ z := fun h ↦ by
    have h1 := hammingDist_flipConfig z; rw [Fintype.card_fin, h, hammingDist_self] at h1; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hfz, Finset.mem_univ _⟩)] at hrow
  have himg : (∑ w ∈ (Finset.univ.erase z).erase (flipConfig z), isingStarProjChain β K z w) =
      ∑ w ∈ Finset.univ.image (isingFlipSite z), isingStarProjChain β K z w :=
    (Finset.sum_subset (fun w hw ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
        have hne : isingFlipSite z i ≠ flipConfig z := fun h ↦ by
          have h1 := hammingDist_flipConfig z
          rw [Fintype.card_fin, ← h, hammingDist_isingFlipSite_self] at h1; omega
        exact Finset.mem_erase.mpr
          ⟨hne, Finset.mem_erase.mpr ⟨isingFlipSite_ne_self z i, Finset.mem_univ _⟩⟩)
      (fun w hw hnot ↦ by
        have hw1 := Finset.mem_erase.mp hw; have hw2 := Finset.mem_erase.mp hw1.2
        exact isingStarProjChain_eq_zero_of_ne β K hw2.1
          (fun i hi ↦ hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)) hw1.1)).symm
  rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ isingFlipSite_injective_site h)] at hrow; linarith
end ProjTransitions
end ProjectedChain
end Papers.arxiv_2609_15023
