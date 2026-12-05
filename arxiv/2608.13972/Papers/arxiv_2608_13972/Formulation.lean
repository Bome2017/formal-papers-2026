module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Hirai, "Horospherically convex
   optimization for fractional subspace packing and its applications", arXiv:2608.13972,
   https://arxiv.org/abs/2608.13972. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13972.BuildingBusemann
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Order.Bounds.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional Subspace Packing LP and Horospherically Convex Formulation (§3.1)

Formalizes Section 3.1 (`main.tex:668-797`) and the primal/dual LPs `(1.1)`–`(1.2)` of Hiroshi
Hirai, *Horospherically convex optimization for fractional subspace packing and its applications*
(`arXiv:2608.13972`).

## Main definitions

* `Papers.arxiv_2608_13972.IsPrimalFeasible`: feasibility for weighted/capacitated LP `(3.1)`.
* `Papers.arxiv_2608_13972.IsDualFeasible`: feasibility for dual LP `(3.2)` with `Finsupp` `λ`.
* `Papers.arxiv_2608_13972.tauStar`: optimal value `τ*_{c, u}` of `(3.1)` and `(3.2)`.
* `Papers.arxiv_2608_13972.busemannObj`: Busemann objective of `(3.9)` on `B(K^n)`.
* `Papers.arxiv_2608_13972.dualFinsuppOfRep`: recovery of `λ` from `(p, X)` via `(3.6)`.

## Main results

* `Papers.arxiv_2608_13972.exists_primal_dual_opt`: strong LP duality for `(3.1)` and `(3.2)`.
* `Papers.arxiv_2608_13972.exists_flag_support_opt_dual`: **Lemma 3.1** (flag-support optimal
  dual via Gröflin–Hoffman uncrossing).
* `Papers.arxiv_2608_13972.clampBox_dual_feasible`: **Lemma 3.2** (box clamping in `[0, c_max]`).
* `Papers.arxiv_2608_13972.theorem_busemann_lp`: **Theorem 3.3** (`eqn:Busemann_LP`).
-/

public section

namespace Papers.arxiv_2608_13972

open Submodule Finset Matrix EuclideanBuilding

/-! ### Primal and dual LPs `(1.1)`, `(1.2)`, `(3.1)`, `(3.2)` -/

section LPFormulation

variable {K : Type*} [Field K] {n m : ℕ}

/-- Primal feasibility for the weighted, capacitated fractional subspace packing LP `(3.1)`
(`eqn:weighted`, `main.tex:681-685`). -/
@[expose]
def IsPrimalFeasible (S : Fin m → Submodule K (Fin n → K)) (u : Fin m → ℝ)
    (x : Fin m → ℝ) : Prop :=
  (∀ X : Submodule K (Fin n → K),
    ∑ k : Fin m, x k * (Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) : ℝ) ≤
      (Module.finrank K X : ℝ)) ∧
  (∀ k : Fin m, 0 ≤ x k ∧ x k ≤ u k)

/-- Unweighted, uncapacitated primal feasibility `(1.1)` (`eqn:fractional_subspace_packing`,
`main.tex:139-143`). -/
@[expose]
def IsUnweightedPrimalFeasible (S : Fin m → Submodule K (Fin n → K)) (x : Fin m → ℝ) : Prop :=
  (∀ X : Submodule K (Fin n → K),
    ∑ k : Fin m, x k * (Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) : ℝ) ≤
      (Module.finrank K X : ℝ)) ∧
  (∀ k : Fin m, 0 ≤ x k)

/-- When every `S_k ≠ ⊥`, `(1.1)` implies `x_k ≤ 1` (`main.tex:676-677`), so `(1.1)` coincides
with `(3.1)` at `u = 1`. -/
theorem isUnweightedPrimalFeasible_iff {S : Fin m → Submodule K (Fin n → K)}
    (hS : ∀ k, S k ≠ ⊥) (x : Fin m → ℝ) :
    IsUnweightedPrimalFeasible S x ↔ IsPrimalFeasible S (fun _ => 1) x := by
  constructor
  · rintro ⟨hX, hx0⟩
    refine ⟨hX, fun k => ⟨hx0 k, ?_⟩⟩
    have hdim_pos : (0 : ℝ) < (Module.finrank K (S k) : ℝ) := by
      have hne : ∃ v : S k, v ≠ 0 := by
        obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hS k)
        exact ⟨⟨v, hvS⟩, fun h => hv0 (congrArg Subtype.val h)⟩
      have hpos : 0 < Module.finrank K (S k) := Module.finrank_pos_iff_exists_ne_zero.mpr hne
      exact_mod_cast hpos
    have hSk := hX (S k)
    have hle : x k * (Module.finrank K (S k) : ℝ) ≤ (Module.finrank K (S k) : ℝ) := by
      have hterm : x k * (Module.finrank K (S k ⊓ S k : Submodule K (Fin n → K)) : ℝ) ≤
          ∑ j : Fin m, x j * (Module.finrank K (S j ⊓ S k : Submodule K (Fin n → K)) : ℝ) :=
        Finset.single_le_sum
          (f := fun j => x j * (Module.finrank K (S j ⊓ S k : Submodule K (Fin n → K)) : ℝ))
          (fun j _ => mul_nonneg (hx0 j) (Nat.cast_nonneg _)) (Finset.mem_univ k)
      rw [inf_idem] at hterm
      exact hterm.trans hSk
    nlinarith
  · rintro ⟨hX, hx⟩
    exact ⟨hX, fun k => (hx k).1⟩

/-- Primal objective `∑ k, c k * x k`. -/
@[expose]
def primalObj (c x : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, c k * x k

theorem primalObj_eq_sum (c x : Fin m → ℝ) :
    primalObj c x = ∑ k : Fin m, c k * x k := rfl

/-- Dual feasibility for the weighted, capacitated fractional hitting subspace LP `(3.2)`
(`eqn:dual_weighted`, `main.tex:687-691`), with finitely supported `λ : S(K^n) →₀ ℝ`. -/
@[expose]
def IsDualFeasible (S : Fin m → Submodule K (Fin n → K)) (c : Fin m → ℝ)
    (lam : Submodule K (Fin n → K) →₀ ℝ) (y : Fin m → ℝ) : Prop :=
  (∀ X, 0 ≤ lam X) ∧
  (∀ k, 0 ≤ y k) ∧
  (∀ k : Fin m, c k ≤
    (∑ X ∈ lam.support, (Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) : ℝ) * lam X) + y k)

/-- Dual feasibility for the unweighted fractional hitting subspace LP `(1.2)`
(`eqn:fractional_hitting_subpace`, `main.tex:164-169`). -/
@[expose]
def IsFractionalHittingSubspace (S : Fin m → Submodule K (Fin n → K))
    (lam : Submodule K (Fin n → K) →₀ ℝ) : Prop :=
  (∀ X, 0 ≤ lam X) ∧
  (∀ k : Fin m, 1 ≤
    ∑ X ∈ lam.support, (Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) : ℝ) * lam X)

/-- Dual objective `∑ X ∈ supp λ, λ(X) dim X + ∑ k, u_k y_k`. -/
@[expose]
noncomputable def dualObj (u : Fin m → ℝ)
    (lam : Submodule K (Fin n → K) →₀ ℝ) (y : Fin m → ℝ) : ℝ :=
  (∑ X ∈ lam.support, lam X * (Module.finrank K X : ℝ)) + ∑ k : Fin m, u k * y k

theorem dualObj_eq_add (u : Fin m → ℝ)
    (lam : Submodule K (Fin n → K) →₀ ℝ) (y : Fin m → ℝ) :
    dualObj u lam y =
      (∑ X ∈ lam.support, lam X * (Module.finrank K X : ℝ)) + ∑ k : Fin m, u k * y k := rfl

/-- Hitting-subspace objective `∑ X ∈ supp λ, λ(X) dim X`. -/
@[expose]
noncomputable def hittingObj (lam : Submodule K (Fin n → K) →₀ ℝ) : ℝ :=
  ∑ X ∈ lam.support, lam X * (Module.finrank K X : ℝ)

theorem hittingObj_eq_sum (lam : Submodule K (Fin n → K) →₀ ℝ) :
    hittingObj lam = ∑ X ∈ lam.support, lam X * (Module.finrank K X : ℝ) := rfl

/-- Weak duality between `(3.1)` and `(3.2)`. -/
theorem weak_duality {S : Fin m → Submodule K (Fin n → K)} {c u x y : Fin m → ℝ}
    {lam : Submodule K (Fin n → K) →₀ ℝ}
    (hx : IsPrimalFeasible S u x) (hd : IsDualFeasible S c lam y) :
    primalObj c x ≤ dualObj u lam y := by
  obtain ⟨hX, hx0u⟩ := hx
  obtain ⟨hlam0, hy0, hcov⟩ := hd
  calc primalObj c x
      = ∑ k : Fin m, c k * x k := rfl
    _ ≤ ∑ k : Fin m, ((∑ X ∈ lam.support,
          (Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) : ℝ) * lam X) + y k) * x k := by
        refine Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (hcov k) (hx0u k).1
    _ = (∑ X ∈ lam.support, lam X * (∑ k : Fin m,
          x k * (Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) : ℝ))) +
        ∑ k : Fin m, y k * x k := by
        simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (∑ X ∈ lam.support, lam X * (Module.finrank K X : ℝ)) + ∑ k : Fin m, u k * y k := by
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum fun X _ =>
            mul_le_mul_of_nonneg_left (hX X) (hlam0 X)
        · refine Finset.sum_le_sum fun k _ => by
            have h1 := mul_le_mul_of_nonneg_left (hx0u k).2 (hy0 k)
            linarith
    _ = dualObj u lam y := rfl

/-! #### Finite-pattern quotient LP and strong duality -/

/-- The finite coefficient pattern `(dim X, dim(S_1 ∩ X), …, dim(S_m ∩ X)) ∈ {0, …, n}^{m+1}`
(`eqn:coefficient_vector`, `main.tex:176-178`). -/
private noncomputable def dimPattern (S : Fin m → Submodule K (Fin n → K))
    (X : Submodule K (Fin n → K)) : Fin (m + 1) → Fin (n + 1) :=
  Fin.cases
    ⟨Module.finrank K X,
      Nat.lt_succ_of_le (by simpa [Module.finrank_pi] using Submodule.finrank_le X)⟩
    (fun k => ⟨Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)),
      Nat.lt_succ_of_le (by simpa [Module.finrank_pi] using
        Submodule.finrank_le (S k ⊓ X : Submodule K (Fin n → K)))⟩)

private theorem dimPattern_zero (S : Fin m → Submodule K (Fin n → K))
    (X : Submodule K (Fin n → K)) :
    (dimPattern S X 0).val = Module.finrank K X := by
  simp [dimPattern]

private theorem dimPattern_succ (S : Fin m → Submodule K (Fin n → K))
    (X : Submodule K (Fin n → K)) (k : Fin m) :
    (dimPattern S X k.succ).val = Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) := by
  simp [dimPattern]

private theorem finsupp_sum_apply {ι α : Type*} {s : Finset ι} (f : ι → α →₀ ℝ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  refine Finset.induction_on s (by simp) fun i s hi ih => ?_
  rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

/-- **Strong LP duality** for `(3.1)` and `(3.2)` (`main.tex:173-178`, `main.tex:692-693`):
whenever `0 ≤ u`, both `(3.1)` and `(3.2)` attain their optimal values and are equal. -/
theorem exists_primal_dual_opt (S : Fin m → Submodule K (Fin n → K))
    (c u : Fin m → ℝ) (hu : ∀ k, 0 ≤ u k) :
    ∃ v : ℝ,
      IsGreatest (primalObj c '' {x | IsPrimalFeasible S u x}) v ∧
      IsLeast ((fun p : (Submodule K (Fin n → K) →₀ ℝ) × (Fin m → ℝ) => dualObj u p.1 p.2) ''
        {p | IsDualFeasible S c p.1 p.2}) v := by
  classical
  let ι := {pat : Fin (m + 1) → Fin (n + 1) // pat ∈ Set.range (dimPattern S)}
  let rep : ι → Submodule K (Fin n → K) := fun p => p.2.choose
  have hrep : ∀ p : ι, dimPattern S (rep p) = p.1 := fun p => p.2.choose_spec
  have hrep_inj : Function.Injective rep := by
    intro p₁ p₂ h
    apply Subtype.ext
    rw [← hrep p₁, ← hrep p₂, h]
  let A : Matrix (ι ⊕ Fin m) (Fin m) ℝ := Matrix.of fun row k =>
    match row with
    | Sum.inl p => ((p.1 k.succ).val : ℝ)
    | Sum.inr j => if j = k then 1 else 0
  let b : ι ⊕ Fin m → ℝ := fun row =>
    match row with
    | Sum.inl p => ((p.1 0).val : ℝ)
    | Sum.inr j => u j
  have hprimal_iff : ∀ x : Fin m → ℝ, (0 ≤ x ∧ A *ᵥ x ≤ b) ↔ IsPrimalFeasible S u x := by
    intro x
    constructor
    · rintro ⟨hx0, hAx⟩
      refine ⟨fun X => ?_, fun k => ⟨hx0 k, ?_⟩⟩
      · let p : ι := ⟨dimPattern S X, ⟨X, rfl⟩⟩
        have hrow := hAx (Sum.inl p)
        simp only [Matrix.mulVec, dotProduct, A, b, Matrix.of_apply, p, dimPattern_zero,
          dimPattern_succ] at hrow
        simpa [mul_comm] using hrow
      · have hrow := hAx (Sum.inr k)
        simp only [Matrix.mulVec, dotProduct, A, b, Matrix.of_apply] at hrow
        simpa using hrow
    · rintro ⟨hX, hx0u⟩
      refine ⟨fun k => (hx0u k).1, fun row => ?_⟩
      cases row with
      | inl p =>
        have h1 := hX (rep p)
        have h0 : Module.finrank K (rep p) = (p.1 0).val := by
          rw [← dimPattern_zero S (rep p), hrep p]
        have hs : ∀ k, Module.finrank K (S k ⊓ rep p : Submodule K (Fin n → K)) =
            (p.1 k.succ).val := fun k => by
          rw [← dimPattern_succ S (rep p) k, hrep p]
        simp only [Matrix.mulVec, dotProduct, A, b, Matrix.of_apply]
        simpa [h0, hs, mul_comm] using h1
      | inr j =>
        simp only [Matrix.mulVec, dotProduct, A, b, Matrix.of_apply]
        simpa using (hx0u j).2
  have hP : ∃ x : Fin m → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b :=
    ⟨0, (hprimal_iff 0).mpr ⟨fun X => by simp, fun k => ⟨le_rfl, hu k⟩⟩⟩
  have hD : ∃ w : ι ⊕ Fin m → ℝ, 0 ≤ w ∧ c ≤ w ᵥ* A := by
    refine ⟨fun r => match r with | Sum.inl _ => 0 | Sum.inr j => max (c j) 0, ?_, ?_⟩
    · intro r; cases r <;> simp
    · intro k
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply, zero_mul,
        Finset.sum_const_zero, zero_add]
      simp
  obtain ⟨v, hvP, hvD⟩ := Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A b c hP hD
  refine ⟨v, ?_, ?_⟩
  · have hset : primalObj c '' {x | IsPrimalFeasible S u x} =
        (c ⬝ᵥ ·) '' {x | 0 ≤ x ∧ A *ᵥ x ≤ b} := by
      ext r
      simp only [Set.mem_image, Set.mem_ofPred_eq, hprimal_iff]
      rfl
    rw [hset]
    exact hvP
  · obtain ⟨⟨wOpt, ⟨hw0, hwc⟩, hwval⟩, _⟩ := hvD
    dsimp only at hwval
    let lamOpt : Submodule K (Fin n → K) →₀ ℝ :=
      ∑ p : ι, Finsupp.single (rep p) (wOpt (Sum.inl p))
    let yOpt : Fin m → ℝ := fun k => wOpt (Sum.inr k)
    have hlam_apply : ∀ X, lamOpt X =
        if h : ∃ p : ι, rep p = X then wOpt (Sum.inl h.choose) else 0 := by
      intro X
      rw [finsupp_sum_apply]
      split_ifs with h
      · rw [Finset.sum_eq_single h.choose]
        · simp [h.choose_spec]
        · intro p _ hp
          have hne : rep p ≠ X := fun heq => hp (hrep_inj (heq.trans h.choose_spec.symm))
          simp [hne]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · refine Finset.sum_eq_zero fun p _ => ?_
        have hne : rep p ≠ X := fun heq => h ⟨p, heq⟩
        simp [hne]
    have hlam_supp : lamOpt.support ⊆ Finset.univ.image rep := by
      intro X hX
      rw [Finsupp.mem_support_iff, hlam_apply] at hX
      by_cases h : ∃ p : ι, rep p = X
      · exact Finset.mem_image.mpr ⟨h.choose, Finset.mem_univ _, h.choose_spec⟩
      · simp [h] at hX
    have hsum_lam : ∀ g : Submodule K (Fin n → K) → ℝ,
        ∑ X ∈ lamOpt.support, lamOpt X * g X = ∑ p : ι, wOpt (Sum.inl p) * g (rep p) := by
      intro g
      rw [Finset.sum_subset hlam_supp (fun X _ hX => by
        rw [Finsupp.notMem_support_iff.mp hX, zero_mul])]
      rw [Finset.sum_image (fun p₁ _ p₂ _ h => hrep_inj h)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hlam_apply]
      have hex : ∃ q : ι, rep q = rep p := ⟨p, rfl⟩
      simp only [hex, ↓reduceDIte, hrep_inj hex.choose_spec]
    have hd_feas : IsDualFeasible S c lamOpt yOpt := by
      refine ⟨fun X => ?_, fun k => hw0 (Sum.inr k), fun k => ?_⟩
      · rw [hlam_apply]; split_ifs with h
        · exact hw0 (Sum.inl h.choose)
        · exact le_rfl
      · have h1 := hwc k
        simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply] at h1
        have h2 : ∑ X ∈ lamOpt.support,
            (Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) : ℝ) * lamOpt X =
            ∑ p : ι, wOpt (Sum.inl p) * ((p.1 k.succ).val : ℝ) := by
          simp_rw [mul_comm (Module.finrank _ _ : ℝ) (lamOpt _)]
          rw [hsum_lam]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← dimPattern_succ S (rep p) k, hrep p]
        rw [h2]
        simpa [yOpt] using h1
    have hd_val : dualObj u lamOpt yOpt = v := by
      unfold dualObj
      rw [hsum_lam]
      have h1 : (∑ p : ι, wOpt (Sum.inl p) * (Module.finrank K (rep p) : ℝ)) +
          ∑ k : Fin m, u k * yOpt k = wOpt ⬝ᵥ b := by
        simp only [dotProduct, Fintype.sum_sum_type, b, yOpt]
        congr 1
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [← dimPattern_zero S (rep p), hrep p]
        · refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, hwval]
    refine ⟨⟨(lamOpt, yOpt), hd_feas, hd_val⟩, ?_⟩
    rintro _ ⟨⟨lam, y⟩, hfeas, rfl⟩
    obtain ⟨xOpt, hxOpt, hxVal⟩ := hvP.1
    rw [← hxVal]
    exact weak_duality ((hprimal_iff xOpt).mp hxOpt) hfeas

/-- Optimal value `τ*_{c, u}` of the weighted fractional subspace packing/hitting LP
(`main.tex:693`), defined as the supremum of primal objectives. -/
noncomputable def tauStar (S : Fin m → Submodule K (Fin n → K))
    (c u : Fin m → ℝ) : ℝ :=
  sSup (primalObj c '' {x | IsPrimalFeasible S u x})

/-- Optimal value `τ*` of the unweighted fractional subspace packing/hitting LP `(1.1)`–`(1.2)`
(`main.tex:179`). -/
@[expose]
noncomputable def tauStarUnweighted (S : Fin m → Submodule K (Fin n → K)) : ℝ :=
  tauStar S (fun _ => 1) (fun _ => 1)

theorem tauStarUnweighted_eq_tauStar (S : Fin m → Submodule K (Fin n → K)) :
    tauStarUnweighted S = tauStar S (fun _ => 1) (fun _ => 1) := rfl

theorem tauStar_isGreatest_primal (S : Fin m → Submodule K (Fin n → K))
    (c u : Fin m → ℝ) (hu : ∀ k, 0 ≤ u k) :
    IsGreatest (primalObj c '' {x | IsPrimalFeasible S u x}) (tauStar S c u) := by
  obtain ⟨v, hvP, _⟩ := exists_primal_dual_opt S c u hu
  have hv : tauStar S c u = v := hvP.csSup_eq
  rwa [hv]

theorem tauStar_isLeast_dual (S : Fin m → Submodule K (Fin n → K))
    (c u : Fin m → ℝ) (hu : ∀ k, 0 ≤ u k) :
    IsLeast ((fun p : (Submodule K (Fin n → K) →₀ ℝ) × (Fin m → ℝ) => dualObj u p.1 p.2) ''
      {p | IsDualFeasible S c p.1 p.2}) (tauStar S c u) := by
  obtain ⟨v, hvP, hvD⟩ := exists_primal_dual_opt S c u hu
  have hv : tauStar S c u = v := hvP.csSup_eq
  rwa [hv]

theorem primalObj_le_tauStar {S : Fin m → Submodule K (Fin n → K)} {c u x : Fin m → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hx : IsPrimalFeasible S u x) :
    primalObj c x ≤ tauStar S c u :=
  (tauStar_isGreatest_primal S c u hu).2 ⟨x, hx, rfl⟩

theorem tauStar_le_dualObj {S : Fin m → Submodule K (Fin n → K)} {c u y : Fin m → ℝ}
    {lam : Submodule K (Fin n → K) →₀ ℝ} (hu : ∀ k, 0 ≤ u k)
    (hd : IsDualFeasible S c lam y) :
    tauStar S c u ≤ dualObj u lam y :=
  (tauStar_isLeast_dual S c u hu).2 ⟨(lam, y), hd, rfl⟩

theorem tauStar_nonneg {S : Fin m → Submodule K (Fin n → K)} {c u : Fin m → ℝ}
    (hu : ∀ k, 0 ≤ u k) : 0 ≤ tauStar S c u := by
  have h0 : IsPrimalFeasible S u 0 := ⟨fun X => by simp, fun k => ⟨le_rfl, hu k⟩⟩
  have hle := primalObj_le_tauStar (c := c) hu h0
  simpa [primalObj] using hle

/-! ### Lemma 3.1: Flag-support optimal dual via Gröflin–Hoffman uncrossing -/

/-- Quadratic-dimension potential `∑ X ∈ supp λ, λ(X) (dim X)²` for Lemma 3.1 (`main.tex:709`). -/
private noncomputable def quadDimPotential (lam : Submodule K (Fin n → K) →₀ ℝ) : ℝ :=
  ∑ X ∈ lam.support, lam X * (Module.finrank K X : ℝ) ^ 2

/-- **Lemma 3.1** (`main.tex:702-721`, Gröflin–Hoffman uncrossing):
there exists an optimal dual solution `(λ, y)` to `(3.2)` whose support `λ.support` is a chain
(flag) of nonzero subspaces of `K^n`. -/
theorem exists_flag_support_opt_dual (S : Fin m → Submodule K (Fin n → K))
    (c u : Fin m → ℝ) (hu : ∀ k, 0 ≤ u k) :
    ∃ (lam : Submodule K (Fin n → K) →₀ ℝ) (y : Fin m → ℝ),
      IsDualFeasible S c lam y ∧
      dualObj u lam y = tauStar S c u ∧
      IsChain (· ≤ ·) (lam.support : Set (Submodule K (Fin n → K))) ∧
      (⊥ : Submodule K (Fin n → K)) ∉ lam.support := by
  classical
  let ι := {pat : Fin (m + 1) → Fin (n + 1) // pat ∈ Set.range (dimPattern S)}
  let rep : ι → Submodule K (Fin n → K) := fun p => p.2.choose
  have hrep : ∀ p : ι, dimPattern S (rep p) = p.1 := fun p => p.2.choose_spec
  have hrep_inj : Function.Injective rep := by
    intro p₁ p₂ h; apply Subtype.ext; rw [← hrep p₁, ← hrep p₂, h]
  set τ := tauStar S c u
  let Row := (ι ⊕ Fin m) ⊕ Fin m ⊕ Unit
  let M : Matrix Row (ι ⊕ Fin m) ℝ := Matrix.of fun row col =>
    match row with
    | Sum.inl r => if r = col then -1 else 0
    | Sum.inr (Sum.inl k) =>
      match col with
      | Sum.inl p => -((p.1 k.succ).val : ℝ)
      | Sum.inr j => if j = k then -1 else 0
    | Sum.inr (Sum.inr ()) =>
      match col with
      | Sum.inl p => ((p.1 0).val : ℝ)
      | Sum.inr j => u j
  let rhs : Row → ℝ := fun row =>
    match row with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl k) => -c k
    | Sum.inr (Sum.inr ()) => τ
  let obj : ι ⊕ Fin m → ℝ := fun col =>
    match col with
    | Sum.inl p => ((p.1 0).val : ℝ) ^ 2
    | Sum.inr _ => 0
  have hM_iff : ∀ w : ι ⊕ Fin m → ℝ, M *ᵥ w ≤ rhs ↔
      (∀ r, 0 ≤ w r) ∧
      (∀ k : Fin m, c k ≤ (∑ p : ι, ((p.1 k.succ).val : ℝ) * w (Sum.inl p)) + w (Sum.inr k)) ∧
      ((∑ p : ι, w (Sum.inl p) * ((p.1 0).val : ℝ)) + ∑ k : Fin m, u k * w (Sum.inr k) ≤ τ) := by
    intro w
    constructor
    · intro hle
      refine ⟨fun r => ?_, fun k => ?_, ?_⟩
      · have h1 := hle (Sum.inl r)
        simp only [Matrix.mulVec, dotProduct, M, rhs, Matrix.of_apply] at h1
        have hsum : ∑ col : ι ⊕ Fin m, (if r = col then (-1 : ℝ) else 0) * w col = -w r := by
          rw [Finset.sum_eq_single r]
          · simp
          · intro col _ hne; simp [Ne.symm hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        linarith
      · have h1 := hle (Sum.inr (Sum.inl k))
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M, rhs, Matrix.of_apply] at h1
        have hsum2 : ∑ j : Fin m, (if j = k then (-1 : ℝ) else 0) * w (Sum.inr j) =
            -w (Sum.inr k) := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp only [neg_mul, Finset.sum_neg_distrib, hsum2] at h1
        linarith
      · have h1 := hle (Sum.inr (Sum.inr ()))
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M, rhs, Matrix.of_apply] at h1
        have hcomm : ∑ p : ι, ((p.1 0).val : ℝ) * w (Sum.inl p) =
            ∑ p : ι, w (Sum.inl p) * ((p.1 0).val : ℝ) :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        linarith
    · rintro ⟨hw0, hcov, hobj⟩ row
      cases row with
      | inl r =>
        simp only [Matrix.mulVec, dotProduct, M, rhs, Matrix.of_apply]
        have hsum : ∑ col : ι ⊕ Fin m, (if r = col then (-1 : ℝ) else 0) * w col = -w r := by
          rw [Finset.sum_eq_single r]
          · simp
          · intro col _ hne; simp [Ne.symm hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        linarith [hw0 r]
      | inr rest =>
        cases rest with
        | inl k =>
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M, rhs, Matrix.of_apply]
          have hsum2 : ∑ j : Fin m, (if j = k then (-1 : ℝ) else 0) * w (Sum.inr j) =
              -w (Sum.inr k) := by
            rw [Finset.sum_eq_single k]
            · simp
            · intro j _ hne; simp [hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          simp only [neg_mul, Finset.sum_neg_distrib, hsum2]
          linarith [hcov k]
        | inr u0 =>
          cases u0
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M, rhs, Matrix.of_apply]
          have hcomm : ∑ p : ι, ((p.1 0).val : ℝ) * w (Sum.inl p) =
              ∑ p : ι, w (Sum.inl p) * ((p.1 0).val : ℝ) :=
            Finset.sum_congr rfl fun _ _ => mul_comm _ _
          linarith
  let proj : (Submodule K (Fin n → K) →₀ ℝ) → (Fin m → ℝ) → (ι ⊕ Fin m → ℝ) :=
    fun lam y col =>
      match col with
      | Sum.inl p => ∑ X ∈ lam.support.filter (fun X => dimPattern S X = p.1), lam X
      | Sum.inr k => y k
  have hproj_sum : ∀ (lam : Submodule K (Fin n → K) →₀ ℝ) (y : Fin m → ℝ)
      (g : (Fin (m + 1) → Fin (n + 1)) → ℝ),
      ∑ p : ι, proj lam y (Sum.inl p) * g p.1 = ∑ X ∈ lam.support, lam X * g (dimPattern S X) := by
    intro lam y g
    simp only [proj, Finset.sum_mul]
    have hrew : ∀ p : ι, ∑ X ∈ lam.support.filter (fun X => dimPattern S X = p.1), lam X * g p.1 =
        ∑ X ∈ lam.support.filter (fun X => dimPattern S X = p.1), lam X * g (dimPattern S X) :=
      fun p => Finset.sum_congr rfl fun X hX => by rw [(Finset.mem_filter.mp hX).2]
    simp_rw [hrew]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun X _ => rfl
      ext X
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨p, hX, _⟩; exact hX
      · intro hX; exact ⟨⟨dimPattern S X, ⟨X, rfl⟩⟩, hX, rfl⟩
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro X h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact hne (Subtype.ext (e1.symm.trans e2))
  have hproj_feas : ∀ (lam : Submodule K (Fin n → K) →₀ ℝ) (y : Fin m → ℝ),
      IsDualFeasible S c lam y → dualObj u lam y = τ → M *ᵥ proj lam y ≤ rhs := by
    intro lam y ⟨hlam0, hy0, hcov⟩ hval
    rw [hM_iff]
    refine ⟨fun r => ?_, fun k => ?_, ?_⟩
    · cases r with
      | inl p => exact Finset.sum_nonneg fun X _ => hlam0 X
      | inr k => exact hy0 k
    · have h1 := hproj_sum lam y (fun pat => ((pat k.succ).val : ℝ))
      have h2 : ∑ p : ι, ((p.1 k.succ).val : ℝ) * proj lam y (Sum.inl p) =
          ∑ X ∈ lam.support,
            (Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) : ℝ) * lam X := by
        calc ∑ p : ι, ((p.1 k.succ).val : ℝ) * proj lam y (Sum.inl p)
            = ∑ p : ι, proj lam y (Sum.inl p) * ((p.1 k.succ).val : ℝ) :=
              Finset.sum_congr rfl fun _ _ => mul_comm _ _
          _ = ∑ X ∈ lam.support, lam X * ((dimPattern S X k.succ).val : ℝ) := h1
          _ = _ := Finset.sum_congr rfl fun X _ => by rw [dimPattern_succ, mul_comm]
      rw [h2]; exact hcov k
    · have h1 := hproj_sum lam y (fun pat => ((pat 0).val : ℝ))
      simp only [dimPattern_zero] at h1
      rw [h1]
      exact hval.le
  have hproj_obj : ∀ (lam : Submodule K (Fin n → K) →₀ ℝ) (y : Fin m → ℝ),
      obj ⬝ᵥ proj lam y = quadDimPotential lam := by
    intro lam y
    simp only [dotProduct, Fintype.sum_sum_type, obj, zero_mul, Finset.sum_const_zero, add_zero]
    calc ∑ p : ι, ((p.1 0).val : ℝ) ^ 2 * proj lam y (Sum.inl p)
        = ∑ p : ι, proj lam y (Sum.inl p) * ((p.1 0).val : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = ∑ X ∈ lam.support, lam X * ((dimPattern S X 0).val : ℝ) ^ 2 :=
          hproj_sum lam y (fun pat => ((pat 0).val : ℝ) ^ 2)
      _ = quadDimPotential lam := by simp [quadDimPotential, dimPattern_zero]
  obtain ⟨⟨lam₀, y₀⟩, hd₀, hval₀⟩ := (tauStar_isLeast_dual S c u hu).1
  have hP_ne : ∃ w, M *ᵥ w ≤ rhs := ⟨proj lam₀ y₀, hproj_feas lam₀ y₀ hd₀ hval₀⟩
  have hbdd : BddAbove ((obj ⬝ᵥ ·) '' {w | M *ᵥ w ≤ rhs}) := by
    refine ⟨(n : ℝ) * τ, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hw0, -, hobj⟩ := (hM_iff w).mp hw
    have h1 : obj ⬝ᵥ w ≤ (n : ℝ) * ∑ p : ι, w (Sum.inl p) * ((p.1 0).val : ℝ) := by
      simp only [dotProduct, Fintype.sum_sum_type, obj, zero_mul, Finset.sum_const_zero, add_zero,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      have hle_n : ((p.1 0).val : ℝ) ≤ (n : ℝ) := by
        have := Nat.lt_succ_iff.mp (p.1 0).isLt
        exact_mod_cast this
      have hw_nn : 0 ≤ w (Sum.inl p) := hw0 (Sum.inl p)
      have hp_nn : (0 : ℝ) ≤ ((p.1 0).val : ℝ) := Nat.cast_nonneg _
      have hsq : ((p.1 0).val : ℝ) ^ 2 ≤ (n : ℝ) * ((p.1 0).val : ℝ) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hsq hw_nn]
    have h2 : ∑ p : ι, w (Sum.inl p) * ((p.1 0).val : ℝ) ≤ τ := by
      have hu_nn : 0 ≤ ∑ k : Fin m, u k * w (Sum.inr k) :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hu k) (hw0 (Sum.inr k))
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n))
  obtain ⟨wOpt, hwOpt, hmax⟩ := Matrix.exists_isGreatest_of_bddAbove M rhs obj hP_ne hbdd
  obtain ⟨hw0, hwcov, hwobj⟩ := (hM_iff wOpt).mp hwOpt
  let lamOpt : Submodule K (Fin n → K) →₀ ℝ :=
    ∑ p : ι, if (p.1 0).val = 0 then 0 else Finsupp.single (rep p) (wOpt (Sum.inl p))
  let yOpt : Fin m → ℝ := fun k => wOpt (Sum.inr k)
  have hlam_apply : ∀ X, lamOpt X =
      if h : ∃ p : ι, rep p = X then
        if (h.choose.1 0).val = 0 then 0 else wOpt (Sum.inl h.choose)
      else 0 := by
    intro X
    rw [finsupp_sum_apply]
    split_ifs with h h0
    · refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp : p = h.choose
      · subst hp; simp [h0]
      · split_ifs
        · simp
        · have hne : rep p ≠ X := fun heq => hp (hrep_inj (heq.trans h.choose_spec.symm))
          simp [hne]
    · rw [Finset.sum_eq_single h.choose]
      · simp [h0, h.choose_spec]
      · intro p _ hp
        split_ifs
        · simp
        · have hne : rep p ≠ X := fun heq => hp (hrep_inj (heq.trans h.choose_spec.symm))
          simp [hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero fun p _ => ?_
      split_ifs
      · simp
      · have hne : rep p ≠ X := fun heq => h ⟨p, heq⟩
        simp [hne]
  have hlam_supp : lamOpt.support ⊆ Finset.univ.image rep := by
    intro X hX
    rw [Finsupp.mem_support_iff, hlam_apply] at hX
    by_cases h : ∃ p : ι, rep p = X
    · exact Finset.mem_image.mpr ⟨h.choose, Finset.mem_univ _, h.choose_spec⟩
    · simp [h] at hX
  have hbot_not_mem : (⊥ : Submodule K (Fin n → K)) ∉ lamOpt.support := by
    rw [Finsupp.notMem_support_iff, hlam_apply]
    split_ifs with h h0
    · rfl
    · exfalso
      have hdim0 : (h.choose.1 0).val = 0 := by
        rw [← hrep h.choose, dimPattern_zero, h.choose_spec, finrank_bot]
      exact h0 hdim0
    · rfl
  have hsum_lam_zero : ∀ g : Submodule K (Fin n → K) → ℝ,
      (∀ X : Submodule K (Fin n → K), Module.finrank K X = 0 → g X = 0) →
      ∑ X ∈ lamOpt.support, lamOpt X * g X = ∑ p : ι, wOpt (Sum.inl p) * g (rep p) := by
    intro g hg0
    rw [Finset.sum_subset hlam_supp (fun X _ hX => by
      rw [Finsupp.notMem_support_iff.mp hX, zero_mul])]
    rw [Finset.sum_image (fun p₁ _ p₂ _ h => hrep_inj h)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hlam_apply]
    have hex : ∃ q : ι, rep q = rep p := ⟨p, rfl⟩
    simp only [hex, ↓reduceDIte, hrep_inj hex.choose_spec]
    split_ifs with h0
    · have hdim : Module.finrank K (rep p) = 0 := by
        rw [← dimPattern_zero S (rep p), hrep p, h0]
      simp [hg0 (rep p) hdim]
    · rfl
  have hd_feas : IsDualFeasible S c lamOpt yOpt := by
    refine ⟨fun X => ?_, fun k => hw0 (Sum.inr k), fun k => ?_⟩
    · rw [hlam_apply]; split_ifs with h h0
      · exact le_rfl
      · exact hw0 (Sum.inl h.choose)
      · exact le_rfl
    · have h1 := hsum_lam_zero
        (fun X => (Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) : ℝ))
        (fun X h0 => by
          have hle : Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) ≤ Module.finrank K X :=
            Submodule.finrank_mono inf_le_right
          have : Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) = 0 := by omega
          simp [this])
      have h2 : ∑ X ∈ lamOpt.support,
          (Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) : ℝ) * lamOpt X =
          ∑ p : ι, ((p.1 k.succ).val : ℝ) * wOpt (Sum.inl p) := by
        simp_rw [mul_comm (Module.finrank _ _ : ℝ) (lamOpt _)]
        rw [h1]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← dimPattern_succ S (rep p) k, hrep p, mul_comm]
      rw [h2]
      exact hwcov k
  have hd_val : dualObj u lamOpt yOpt = τ := by
    have hle : dualObj u lamOpt yOpt ≤ τ := by
      unfold dualObj
      rw [hsum_lam_zero (fun X => (Module.finrank K X : ℝ)) (fun X h0 => by simp [h0])]
      have h1 : ∑ p : ι, wOpt (Sum.inl p) * (Module.finrank K (rep p) : ℝ) =
          ∑ p : ι, wOpt (Sum.inl p) * ((p.1 0).val : ℝ) :=
        Finset.sum_congr rfl fun p _ => by rw [← dimPattern_zero S (rep p), hrep p]
      rw [h1]; exact hwobj
    exact le_antisymm hle (tauStar_le_dualObj hu hd_feas)
  have hpot_eq : quadDimPotential lamOpt = obj ⬝ᵥ wOpt := by
    unfold quadDimPotential
    rw [hsum_lam_zero (fun X => (Module.finrank K X : ℝ) ^ 2) (fun X h0 => by simp [h0])]
    simp only [dotProduct, Fintype.sum_sum_type, obj, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← dimPattern_zero S (rep p), hrep p, mul_comm]
  have hchain : IsChain (· ≤ ·) (lamOpt.support : Set (Submodule K (Fin n → K))) := by
    intro X hX Y hY hne
    by_contra hnot
    push Not at hnot
    obtain ⟨hXY, hYX⟩ := hnot
    have hX_pos : 0 < lamOpt X := lt_of_le_of_ne (hd_feas.1 X)
      (Ne.symm (Finsupp.mem_support_iff.mp hX))
    have hY_pos : 0 < lamOpt Y := lt_of_le_of_ne (hd_feas.1 Y)
      (Ne.symm (Finsupp.mem_support_iff.mp hY))
    let ε : ℝ := min (lamOpt X) (lamOpt Y)
    have hε_pos : 0 < ε := lt_min hX_pos hY_pos
    let lam' : Submodule K (Fin n → K) →₀ ℝ :=
      lamOpt - Finsupp.single X ε - Finsupp.single Y ε +
        Finsupp.single (X ⊓ Y) ε + Finsupp.single (X ⊔ Y) ε
    have hlam'_nonneg : ∀ Z, 0 ≤ lam' Z := by
      intro Z
      simp only [lam', Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply]
      have h1 : 0 ≤ (if X ⊓ Y = Z then ε else 0) := by split_ifs <;> linarith
      have h2 : 0 ≤ (if X ⊔ Y = Z then ε else 0) := by split_ifs <;> linarith
      by_cases eX : X = Z
      · subst eX
        have eY : Y ≠ X := Ne.symm hne
        simp only [↓reduceIte, eY]
        have hεX : ε ≤ lamOpt X := min_le_left _ _
        linarith
      · by_cases eY : Y = Z
        · subst eY
          simp only [eX, ↓reduceIte]
          have hεY : ε ≤ lamOpt Y := min_le_right _ _
          linarith
        · simp only [eX, eY, ↓reduceIte, sub_zero]
          linarith [hd_feas.1 Z]
    have hsum_lam' : ∀ g : Submodule K (Fin n → K) → ℝ,
        ∑ Z ∈ lam'.support, lam' Z * g Z =
          (∑ Z ∈ lamOpt.support, lamOpt Z * g Z) +
            ε * (g (X ⊓ Y) + g (X ⊔ Y) - g X - g Y) := by
      intro g
      let U : Finset (Submodule K (Fin n → K)) :=
        lamOpt.support ∪ {X, Y, X ⊓ Y, X ⊔ Y}
      have hsub1 : lam'.support ⊆ U := by
        intro Z hZ
        by_contra hnotU
        have h1 : Z ∉ lamOpt.support := fun h => hnotU (Finset.mem_union_left _ h)
        have h2 : Z ∉ ({X, Y, X ⊓ Y, X ⊔ Y} : Finset _) :=
          fun h => hnotU (Finset.mem_union_right _ h)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
        have hzero : lam' Z = 0 := by
          simp only [lam', Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply,
            Finsupp.notMem_support_iff.mp h1]
          simp [Ne.symm h2.1, Ne.symm h2.2.1, Ne.symm h2.2.2.1, Ne.symm h2.2.2.2]
        exact (Finsupp.mem_support_iff.mp hZ) hzero
      have hsub2 : lamOpt.support ⊆ U := Finset.subset_union_left
      rw [Finset.sum_subset hsub1 (fun Z _ hZ => by
        rw [Finsupp.notMem_support_iff.mp hZ, zero_mul])]
      rw [Finset.sum_subset hsub2 (fun Z _ hZ => by
        rw [Finsupp.notMem_support_iff.mp hZ, zero_mul])]
      simp only [lam', Finsupp.add_apply, Finsupp.sub_apply, add_mul, sub_mul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hsingle : ∀ W ∈ U, ∑ Z ∈ U, (Finsupp.single W ε) Z * g Z = ε * g W := fun W hW => by
        rw [Finset.sum_eq_single W]
        · simp
        · intro Z _ hZW; simp [Ne.symm hZW]
        · intro h; exact (h hW).elim
      have hXU : X ∈ U := Finset.mem_union_right _ (by simp)
      have hYU : Y ∈ U := Finset.mem_union_right _ (by simp)
      have hIU : X ⊓ Y ∈ U := Finset.mem_union_right _ (by simp)
      have hSU : X ⊔ Y ∈ U := Finset.mem_union_right _ (by simp)
      rw [hsingle X hXU, hsingle Y hYU, hsingle (X ⊓ Y) hIU, hsingle (X ⊔ Y) hSU]
      ring
    have hd'_feas : IsDualFeasible S c lam' yOpt := by
      refine ⟨hlam'_nonneg, hd_feas.2.1, fun k => ?_⟩
      have h1 := hsum_lam' (fun Z => (Module.finrank K (S k ⊓ Z : Submodule K (Fin n → K)) : ℝ))
      simp_rw [mul_comm (Module.finrank _ _ : ℝ) (lam' _)]
      rw [h1]
      have hsup : (Module.finrank K (S k ⊓ X : Submodule K (Fin n → K)) : ℝ) +
          (Module.finrank K (S k ⊓ Y : Submodule K (Fin n → K)) : ℝ) ≤
          (Module.finrank K (S k ⊓ (X ⊓ Y) : Submodule K (Fin n → K)) : ℝ) +
          (Module.finrank K (S k ⊓ (X ⊔ Y) : Submodule K (Fin n → K)) : ℝ) := by
        exact_mod_cast finrank_inf_add_finrank_inf_le (S k) X Y
      have hcov_k := hd_feas.2.2 k
      simp_rw [mul_comm (Module.finrank _ _ : ℝ) (lamOpt _)] at hcov_k
      nlinarith
    have hd'_val : dualObj u lam' yOpt = τ := by
      unfold dualObj
      rw [hsum_lam' (fun Z => (Module.finrank K Z : ℝ))]
      have hmod : (Module.finrank K (X ⊓ Y : Submodule K (Fin n → K)) : ℝ) +
          (Module.finrank K (X ⊔ Y : Submodule K (Fin n → K)) : ℝ) =
          (Module.finrank K X : ℝ) + (Module.finrank K Y : ℝ) := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq X Y
        have h' : Module.finrank K (X ⊓ Y : Submodule K (Fin n → K)) +
            Module.finrank K (X ⊔ Y : Submodule K (Fin n → K)) =
            Module.finrank K X + Module.finrank K Y := by omega
        exact_mod_cast h'
      have hsub0 : (Module.finrank K (X ⊓ Y : Submodule K (Fin n → K)) : ℝ) +
          (Module.finrank K (X ⊔ Y : Submodule K (Fin n → K)) : ℝ) -
          (Module.finrank K X : ℝ) - (Module.finrank K Y : ℝ) = 0 := by linarith
      rw [hsub0, mul_zero, add_zero]
      exact hd_val
    have hpot_gt : quadDimPotential lamOpt < quadDimPotential lam' := by
      unfold quadDimPotential
      rw [hsum_lam' (fun Z => (Module.finrank K Z : ℝ) ^ 2)]
      have hlt : (Module.finrank K X : ℝ) ^ 2 + (Module.finrank K Y : ℝ) ^ 2 <
          (Module.finrank K (X ⊓ Y : Submodule K (Fin n → K)) : ℝ) ^ 2 +
          (Module.finrank K (X ⊔ Y : Submodule K (Fin n → K)) : ℝ) ^ 2 := by
        exact_mod_cast finrank_sq_add_finrank_sq_lt hXY hYX
      nlinarith
    have hproj_le : quadDimPotential lam' ≤ quadDimPotential lamOpt := by
      rw [← hproj_obj lam' yOpt, hpot_eq]
      exact hmax.2 ⟨proj lam' yOpt, hproj_feas lam' yOpt hd'_feas hd'_val, rfl⟩
    linarith
  exact ⟨lamOpt, yOpt, hd_feas, hd_val, hchain, hbot_not_mem⟩

/-! ### Lemma 3.2 (Box clamping) and Theorem 3.3 (Busemann LP formulation) -/

/-- Forward-difference identity derived from `sum_vecDelta_ge`. -/
private theorem vecDelta_eq_sub_of_lt {p : Fin n → ℝ} {i : Fin n} (h : i.val + 1 < n) :
    vecDelta p i = p i - p ⟨i.val + 1, h⟩ := by
  have h1 := sum_vecDelta_ge p i
  have h2 := sum_vecDelta_ge p ⟨i.val + 1, h⟩
  have hsplit : Finset.univ.filter (fun j : Fin n => i ≤ j) =
      insert i (Finset.univ.filter (fun j : Fin n => (⟨i.val + 1, h⟩ : Fin n) ≤ j)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_def, Fin.ext_iff]
    omega
  have hni : i ∉ Finset.univ.filter (fun j : Fin n => (⟨i.val + 1, h⟩ : Fin n) ≤ j) := by
    simp [Fin.le_def]
  rw [hsplit, Finset.sum_insert hni, h2] at h1
  linarith

private theorem vecDelta_eq_self_of_last {p : Fin n → ℝ} {i : Fin n} (h : ¬ i.val + 1 < n) :
    vecDelta p i = p i := by
  have h1 := sum_vecDelta_ge p i
  have hsing : Finset.univ.filter (fun j : Fin n => i ≤ j) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.le_def, Fin.ext_iff]
    omega
  rw [hsing, Finset.sum_singleton] at h1
  exact h1

/-- The horospherically convex objective `b_{-K^n}(x) + ∑ k, u_k max(0, c_k + b_{S_k}(x))` of
`(3.9)` (`eqn:Busemann_LP`, `main.tex:793`). -/
@[expose]
noncomputable def busemannObj (S : Fin m → Submodule K (Fin n → K))
    (c u : Fin m → ℝ) (x : EuclideanBuilding K n) : ℝ :=
  busemannNegTop K n x + ∑ k : Fin m, u k * max 0 (c k + busemannSubspace (S k) x)

theorem busemannObj_eq_add (S : Fin m → Submodule K (Fin n → K))
    (c u : Fin m → ℝ) (x : EuclideanBuilding K n) :
    busemannObj S c u x =
      busemannNegTop K n x + ∑ k : Fin m, u k * max 0 (c k + busemannSubspace (S k) x) := rfl

/-- Recover a finitely supported dual measure `λ` (`eqn:recover`, `main.tex:759`) from a
representative `(p, X)` in `B(K^n)`: `λ(X_{i+1}) = p_i - p_{i+1}` (`p_n := 0`). -/
noncomputable def dualFinsuppOfRep (r : BuildingRep K n) :
    Submodule K (Fin n → K) →₀ ℝ :=
  ∑ i : Fin n, Finsupp.single (r.flag.subspace i.succ) (vecDelta r.vec i)

private theorem dualFinsuppOfRep_apply_eq (r : BuildingRep K n) (X : Submodule K (Fin n → K)) :
    dualFinsuppOfRep r X =
      if h : ∃ i : Fin n, r.flag.subspace i.succ = X then vecDelta r.vec h.choose else 0 := by
  classical
  rw [dualFinsuppOfRep, finsupp_sum_apply]
  have hinj : Function.Injective (fun i : Fin n => r.flag.subspace i.succ) := by
    intro i j heq
    dsimp only at heq
    have h1 := r.flag.finrank_eq i.succ
    have h2 := r.flag.finrank_eq j.succ
    rw [heq] at h1
    have hval : i.val + 1 = j.val + 1 := by
      simpa [Fin.val_succ] using h1.symm.trans h2
    exact Fin.ext (by omega)
  split_ifs with h
  · rw [Finset.sum_eq_single h.choose]
    · simp [h.choose_spec]
    · intro i _ hi
      have hne : r.flag.subspace i.succ ≠ X := fun heq => hi (hinj (heq.trans h.choose_spec.symm))
      simp [hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hne : r.flag.subspace i.succ ≠ X := fun heq => h ⟨i, heq⟩
    simp [hne]

theorem dualFinsuppOfRep_sum (r : BuildingRep K n) (g : Submodule K (Fin n → K) → ℝ) :
    ∑ X ∈ (dualFinsuppOfRep r).support, dualFinsuppOfRep r X * g X =
      ∑ i : Fin n, vecDelta r.vec i * g (r.flag.subspace i.succ) := by
  classical
  have hinj : Function.Injective (fun i : Fin n => r.flag.subspace i.succ) := by
    intro i j heq
    dsimp only at heq
    have h1 := r.flag.finrank_eq i.succ
    have h2 := r.flag.finrank_eq j.succ
    rw [heq] at h1
    have hval : i.val + 1 = j.val + 1 := by simpa [Fin.val_succ] using h1.symm.trans h2
    exact Fin.ext (by omega)
  have hsupp : (dualFinsuppOfRep r).support ⊆
      Finset.univ.image (fun i : Fin n => r.flag.subspace i.succ) := by
    intro X hX
    rw [Finsupp.mem_support_iff, dualFinsuppOfRep_apply_eq] at hX
    by_cases h : ∃ i : Fin n, r.flag.subspace i.succ = X
    · exact Finset.mem_image.mpr ⟨h.choose, Finset.mem_univ _, h.choose_spec⟩
    · simp [h] at hX
  rw [Finset.sum_subset hsupp (fun X _ hX => by rw [Finsupp.notMem_support_iff.mp hX, zero_mul])]
  rw [Finset.sum_image (fun i _ j _ h => hinj h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dualFinsuppOfRep_apply_eq]
  have hex : ∃ j : Fin n, r.flag.subspace j.succ = r.flag.subspace i.succ := ⟨i, rfl⟩
  simp only [hex, ↓reduceDIte, hinj hex.choose_spec]

theorem dualFinsuppOfRep_nonneg {r : BuildingRep K n} (hr0 : ∀ i, 0 ≤ r.vec i)
    (X : Submodule K (Fin n → K)) : 0 ≤ dualFinsuppOfRep r X := by
  classical
  rw [dualFinsuppOfRep_apply_eq]
  split_ifs with h
  · by_cases hlt : h.choose.val + 1 < n
    · exact vecDelta_nonneg_of_antitone r.antitone hlt
    · rw [vecDelta_eq_self_of_last hlt]; exact hr0 _
  · exact le_rfl

theorem dualFinsuppOfRep_hittingObj (r : BuildingRep K n) :
    hittingObj (dualFinsuppOfRep r) = ∑ i : Fin n, r.vec i := by
  unfold hittingObj
  rw [dualFinsuppOfRep_sum]
  have h1 : ∑ i : Fin n, vecDelta r.vec i * (Module.finrank K (r.flag.subspace i.succ) : ℝ) =
      ∑ i : Fin n, vecDelta r.vec i * ((i.val + 1 : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun i _ => by rw [r.flag.finrank_eq i.succ]; simp
  rw [h1]
  have h2 := sum_vecDelta_mul r.vec (g := fun j : Fin (n + 1) => (j.val : ℝ)) (by simp)
  have h3 : ∑ i : Fin n, r.vec i * ((i.succ.val : ℝ) - (i.castSucc.val : ℝ)) =
      ∑ i : Fin n, r.vec i := by
    refine Finset.sum_congr rfl fun i _ => by
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
  have h4 : ∑ i : Fin n, vecDelta r.vec i * ((i.val + 1 : ℕ) : ℝ) =
      ∑ i : Fin n, vecDelta r.vec i * (i.succ.val : ℝ) := by
    refine Finset.sum_congr rfl fun i _ => by simp
  rw [h4, h2, h3]

theorem dualFinsuppOfRep_support_chain (r : BuildingRep K n) :
    ∀ X ∈ (dualFinsuppOfRep r).support, ∀ Y ∈ (dualFinsuppOfRep r).support, X ≤ Y ∨ Y ≤ X := by
  intro X hX Y hY
  have hmem : ∀ Z ∈ (dualFinsuppOfRep r).support, ∃ i : Fin n, r.flag.subspace i.succ = Z := by
    intro Z hZ
    rw [Finsupp.mem_support_iff, dualFinsuppOfRep_apply_eq] at hZ
    by_contra hnone
    simp [hnone] at hZ
  obtain ⟨i, rfl⟩ := hmem X hX
  obtain ⟨j, rfl⟩ := hmem Y hY
  rcases le_total i.succ j.succ with hij | hji
  · left; exact r.flag.strictMono.monotone hij
  · right; exact r.flag.strictMono.monotone hji

theorem dualFinsuppOfRep_subspace (S : Submodule K (Fin n → K)) (r : BuildingRep K n) :
    ∑ X ∈ (dualFinsuppOfRep r).support,
        (Module.finrank K (S ⊓ X : Submodule K (Fin n → K)) : ℝ) * dualFinsuppOfRep r X =
      subspacePairing S (mk r) := by
  simp_rw [mul_comm (Module.finrank _ _ : ℝ) (dualFinsuppOfRep r _)]
  rw [dualFinsuppOfRep_sum]
  have h0 : (Module.finrank K (S ⊓ r.flag.subspace 0 : Submodule K (Fin n → K)) : ℝ) = 0 := by
    rw [r.flag.subspace_zero, inf_bot_eq, finrank_bot, Nat.cast_zero]
  have h1 := sum_vecDelta_mul r.vec
    (g := fun j : Fin (n + 1) =>
      (Module.finrank K (S ⊓ r.flag.subspace j : Submodule K (Fin n → K)) : ℝ)) h0
  rw [h1, subspacePairing_mk, repSubspacePairing_eq_sum_diff]

/-- **Lemma 3.2** (`main.tex:776-779`):
clamping `p` to `min(c_max 1, p)` preserves feasibility in `(3.7)` and does not increase `∑ p_i`. -/
theorem clampBox_dual_feasible {S : Fin m → Submodule K (Fin n → K)} {c : Fin m → ℝ}
    {c_max : ℝ} (hc_max0 : 0 ≤ c_max) (hc_le : ∀ k, c k ≤ c_max)
    {x : EuclideanBuilding K n} (hx0 : ∀ i, 0 ≤ x.vec i)
    {y : Fin m → ℝ} (hy0 : ∀ k, 0 ≤ y k)
    (hfeas : ∀ k, c k ≤ subspacePairing (S k) x + y k) :
    clampBox c_max x ∈ buildingBox K n c_max ∧
    busemannNegTop K n (clampBox c_max x) ≤ busemannNegTop K n x ∧
    (∀ k, c k ≤ subspacePairing (S k) (clampBox c_max x) + y k) := by
  refine ⟨clampBox_mem_buildingBox hc_max0 x, ?_, ?_⟩
  · rw [busemannNegTop_eq, busemannNegTop_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [clampBox_vec, max_eq_right (hx0 i)]
    exact min_le_right _ _
  · intro k
    induction x using EuclideanBuilding.ind with
    | h r =>
      have hr0 : ∀ i, 0 ≤ r.vec i := fun i => by simpa [vec_mk] using hx0 i
      have hclamp_eq : subspacePairing (S k) (clampBox c_max (mk r)) =
          ∑ i : Fin n, min c_max (r.vec i) *
            ((Module.finrank K (S k ⊓ r.flag.subspace i.succ : Submodule K (Fin n → K)) : ℝ) -
             (Module.finrank K (S k ⊓ r.flag.subspace i.castSucc : Submodule K (Fin n → K)) :
                ℝ)) := by
        rw [clampBox_mk, ofPair_eq, subspacePairing_mk, repSubspacePairing_eq_sum_diff]
        refine Finset.sum_congr rfl fun i _ => by dsimp only; rw [max_eq_right (hr0 i)]
      have hdiff_01 : ∀ i : Fin n,
          let d : ℝ :=
            (Module.finrank K (S k ⊓ r.flag.subspace i.succ : Submodule K (Fin n → K)) : ℝ) -
            (Module.finrank K (S k ⊓ r.flag.subspace i.castSucc : Submodule K (Fin n → K)) : ℝ)
          d = 0 ∨ d = 1 := fun i => by
        have hmono : S k ⊓ r.flag.subspace i.castSucc ≤ S k ⊓ r.flag.subspace i.succ :=
          inf_le_inf_left _ (r.flag.strictMono (Fin.castSucc_lt_succ (i := i))).le
        have hle1 : Module.finrank K (S k ⊓ r.flag.subspace i.castSucc : Submodule K (Fin n → K)) ≤
            Module.finrank K (S k ⊓ r.flag.subspace i.succ : Submodule K (Fin n → K)) :=
          Submodule.finrank_mono hmono
        have hle2 : Module.finrank K (S k ⊓ r.flag.subspace i.succ : Submodule K (Fin n → K)) ≤
            Module.finrank K (S k ⊓ r.flag.subspace i.castSucc : Submodule K (Fin n → K)) + 1 := by
          have hsub := Submodule.finrank_sup_add_finrank_inf_eq (S k) (r.flag.subspace i.succ)
          have hsub' := Submodule.finrank_sup_add_finrank_inf_eq (S k) (r.flag.subspace i.castSucc)
          have hsup_mono : S k ⊔ r.flag.subspace i.castSucc ≤ S k ⊔ r.flag.subspace i.succ :=
            sup_le_sup_left (r.flag.strictMono (Fin.castSucc_lt_succ (i := i))).le _
          have hsup_le :
              Module.finrank K (S k ⊔ r.flag.subspace i.castSucc : Submodule K (Fin n → K)) ≤
              Module.finrank K (S k ⊔ r.flag.subspace i.succ : Submodule K (Fin n → K)) :=
            Submodule.finrank_mono hsup_mono
          have h1 := r.flag.finrank_eq i.succ
          have h2 := r.flag.finrank_eq i.castSucc
          simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
          omega
        have hnat : Module.finrank K (S k ⊓ r.flag.subspace i.succ : Submodule K (Fin n → K)) =
            Module.finrank K (S k ⊓ r.flag.subspace i.castSucc : Submodule K (Fin n → K)) ∨
            Module.finrank K (S k ⊓ r.flag.subspace i.succ : Submodule K (Fin n → K)) =
            Module.finrank K (S k ⊓ r.flag.subspace i.castSucc : Submodule K (Fin n → K)) + 1 := by
          omega
        rcases hnat with heq | hsucc
        · left; simp [heq]
        · right; rw [hsucc]; push_cast; ring
      by_cases hex : ∃ i : Fin n, c_max ≤ r.vec i ∧
          (Module.finrank K (S k ⊓ r.flag.subspace i.succ : Submodule K (Fin n → K)) : ℝ) -
          (Module.finrank K (S k ⊓ r.flag.subspace i.castSucc : Submodule K (Fin n → K)) : ℝ) = 1
      · obtain ⟨i₀, hi₀_ge, hi₀_d⟩ := hex
        have hterm : c_max ≤ subspacePairing (S k) (clampBox c_max (mk r)) := by
          rw [hclamp_eq]
          have hle := Finset.single_le_sum (s := Finset.univ)
            (f := fun i : Fin n => min c_max (r.vec i) *
              ((Module.finrank K (S k ⊓ r.flag.subspace i.succ : Submodule K (Fin n → K)) : ℝ) -
               (Module.finrank K (S k ⊓ r.flag.subspace i.castSucc : Submodule K (Fin n → K)) :
                  ℝ)))
            (fun i _ => by
              have hmin_nn : 0 ≤ min c_max (r.vec i) := le_min hc_max0 (hr0 i)
              rcases hdiff_01 i with hd | hd <;> rw [hd] <;> positivity)
            (Finset.mem_univ i₀)
          rw [min_eq_left hi₀_ge, hi₀_d, mul_one] at hle
          exact hle
        linarith [hc_le k, hy0 k]
      · push Not at hex
        have heq_pair : subspacePairing (S k) (clampBox c_max (mk r)) =
            subspacePairing (S k) (mk r) := by
          rw [hclamp_eq, subspacePairing_mk, repSubspacePairing_eq_sum_diff]
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases hdiff_01 i with hd | hd
          · simp [hd]
          · have hlt : r.vec i < c_max := by
              by_contra hge
              exact hex i (not_lt.mp hge) hd
            rw [min_eq_right hlt.le]
        rw [heq_pair]
        exact hfeas k

/-- Lower bound half of Theorem 3.3: every nonnegative point `x ∈ B(K^n)` has
`τ*_{c, u} ≤ busemannObj S c u x`. -/
theorem tauStar_le_busemannObj {S : Fin m → Submodule K (Fin n → K)} {c u : Fin m → ℝ}
    (hu : ∀ k, 0 ≤ u k) {x : EuclideanBuilding K n} (hx0 : ∀ i, 0 ≤ x.vec i) :
    tauStar S c u ≤ busemannObj S c u x := by
  induction x using EuclideanBuilding.ind with
  | h r =>
    have hr0 : ∀ i, 0 ≤ r.vec i := fun i => by simpa [vec_mk] using hx0 i
    let y : Fin m → ℝ := fun k => max 0 (c k + busemannSubspace (S k) (mk r))
    have hd : IsDualFeasible S c (dualFinsuppOfRep r) y := by
      refine ⟨dualFinsuppOfRep_nonneg hr0, fun k => le_max_left 0 _, fun k => ?_⟩
      rw [dualFinsuppOfRep_subspace]
      have h1 : c k + busemannSubspace (S k) (mk r) ≤ y k := le_max_right _ _
      rw [busemannSubspace_eq] at h1
      linarith
    have hobj : dualObj u (dualFinsuppOfRep r) y = busemannObj S c u (mk r) := by
      unfold dualObj busemannObj
      rw [busemannNegTop_eq, vec_mk]
      have hh : ∑ X ∈ (dualFinsuppOfRep r).support,
          dualFinsuppOfRep r X * (Module.finrank K X : ℝ) = ∑ i : Fin n, r.vec i :=
        dualFinsuppOfRep_hittingObj r
      rw [hh]
    rw [← hobj]
    exact tauStar_le_dualObj hu hd

/-- **Theorem 3.3** (`eqn:Busemann_LP`, `main.tex:790-797`):
whenever `0 ≤ u`, `0 ≤ c_max`, and `∀ k, c k ≤ c_max`, the optimal value `τ*_{c, u}` equals
the attained minimum of the horospherically convex Busemann objective
`b_{-K^n}(x) + ∑ k, u_k max(0, c_k + b_{S_k}(x))` over the box `[0, c_max K^n]`. -/
theorem theorem_busemann_lp (S : Fin m → Submodule K (Fin n → K)) (c u : Fin m → ℝ)
    {c_max : ℝ} (hc_max0 : 0 ≤ c_max) (hc_le : ∀ k, c k ≤ c_max) (hu : ∀ k, 0 ≤ u k) :
    IsLeast (busemannObj S c u '' buildingBox K n c_max) (tauStar S c u) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨lam, y, hd, hval, hchain, hbot⟩ := exists_flag_support_opt_dual S c u hu
    obtain ⟨F, hF⟩ := CompleteFlag.exists_of_chain lam.support hchain
    let w : Fin n → ℝ := fun i => lam (F.subspace i.succ)
    have hw0 : ∀ i, 0 ≤ w i := fun i => hd.1 _
    let p : Fin n → ℝ := fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j), w j
    have hp_anti : Antitone p := by
      intro i₁ i₂ hle
      dsimp only [p]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => hw0 j)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact le_trans hle hj
    have hp0 : ∀ i, 0 ≤ p i := fun i => Finset.sum_nonneg fun j _ => hw0 j
    have hdelta : ∀ i : Fin n, vecDelta p i = w i := by
      intro i
      by_cases h : i.val + 1 < n
      · rw [vecDelta_eq_sub_of_lt h]
        have hsplit : Finset.univ.filter (fun j : Fin n => i ≤ j) =
            insert i (Finset.univ.filter (fun j : Fin n => (⟨i.val + 1, h⟩ : Fin n) ≤ j)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_def, Fin.ext_iff]
          omega
        have hni : i ∉ Finset.univ.filter (fun j : Fin n => (⟨i.val + 1, h⟩ : Fin n) ≤ j) := by
          simp [Fin.le_def]
        dsimp only [p]
        rw [hsplit, Finset.sum_insert hni]
        ring
      · rw [vecDelta_eq_self_of_last h]
        have hsing : Finset.univ.filter (fun j : Fin n => i ≤ j) = {i} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.le_def, Fin.ext_iff]
          omega
        dsimp only [p]
        rw [hsing, Finset.sum_singleton]
    let r : BuildingRep K n := ⟨p, hp_anti, F⟩
    have hlam_eq : lam = dualFinsuppOfRep r := by
      ext X
      rw [dualFinsuppOfRep_apply_eq]
      split_ifs with h
      · set i := h.choose
        have hi : F.subspace i.succ = X := h.choose_spec
        rw [hdelta i, ← hi]
      · by_contra hne
        have hX_mem : X ∈ lam.support := Finsupp.mem_support_iff.mpr hne
        obtain ⟨j, hj⟩ := hF X hX_mem
        cases j using Fin.cases with
        | zero =>
          rw [F.subspace_zero] at hj
          exact hbot (hj ▸ hX_mem)
        | succ i => exact h ⟨i, hj⟩
    have hx_feas : ∀ k, c k ≤ subspacePairing (S k) (mk r) + y k := fun k => by
      have hk := hd.2.2 k
      rwa [hlam_eq, dualFinsuppOfRep_subspace] at hk
    have hx_val : busemannNegTop K n (mk r) + ∑ k : Fin m, u k * y k = tauStar S c u := by
      rw [busemannNegTop_eq, vec_mk, ← dualFinsuppOfRep_hittingObj r]
      simpa [dualObj, hittingObj, hlam_eq] using hval
    obtain ⟨hmem_box, hneg_le, hclamp_feas⟩ :=
      clampBox_dual_feasible hc_max0 hc_le (x := mk r) (fun i => by simpa [vec_mk] using hp0 i)
        hd.2.1 hx_feas
    refine ⟨clampBox c_max (mk r), hmem_box, ?_⟩
    have hle : busemannObj S c u (clampBox c_max (mk r)) ≤ tauStar S c u := by
      unfold busemannObj
      have hsum_le :
          ∑ k : Fin m, u k * max 0 (c k + busemannSubspace (S k) (clampBox c_max (mk r))) ≤
          ∑ k : Fin m, u k * y k := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hu k)
        rw [max_le_iff]
        refine ⟨hd.2.1 k, ?_⟩
        rw [busemannSubspace_eq]
        linarith [hclamp_feas k]
      linarith
    have hge := tauStar_le_busemannObj (S := S) (c := c) hu (fun i => (hmem_box i).1)
    exact le_antisymm hle hge
  · rintro _ ⟨x, hx, rfl⟩
    exact tauStar_le_busemannObj hu fun i => (hx i).1

end LPFormulation

end Papers.arxiv_2608_13972
