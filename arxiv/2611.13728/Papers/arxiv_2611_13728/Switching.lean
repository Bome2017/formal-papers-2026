module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Zinchenko, "Two Types of Cards in
   Kelly-Ulam Conjecture", arXiv:2611.13728 (v1), https://arxiv.org/abs/2611.13728v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13728.Identities
public import Papers.arxiv_2611_13728.Modules

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Two Types of Cards in the Kelly–Ulam Conjecture: Switching Graph and Eigenvalue Exclusion

This module formalizes Section 6.2 (Switching graph `𝒯`: `l6.5`, `l6.6`, `l6.7`, `t6.8`) and
Section 7 (Absence of an eigenvalue `θ`: `l7.1`, `t7.2`) of Max Zinchenko, *Two Types of Cards
in Kelly-Ulam Conjecture* (`arXiv:2611.13728v1`).

## Main declarations

* `Papers.arxiv_2611_13728.restrictLow`, `restrictHigh`: restrictions of `V → ℚ` to low and
  high vertices.
* `Papers.arxiv_2611_13728.lemma6_5`: block matrix eigenvector identities (`l6.5`).
* `Papers.arxiv_2611_13728.lemma6_6_a`, `lemma6_6_b`: matrix energy identities (`l6.6`).
* `Papers.arxiv_2611_13728.Counterexample.switchingGraph`: switching graph `𝒯`.
* `Papers.arxiv_2611_13728.lemma6_7`, `lemma6_7_reachable`: constancy of `g` along edges and
  components of `𝒯` (`l6.7`).
* `Papers.arxiv_2611_13728.switchingGraph_connected`: connectedness of `𝒯` (`t6.8`).
* `Papers.arxiv_2611_13728.k1_le_k0_of_theta_nonpos`: `k₁ ≤ k₀` when `θ ≤ 0`.
* `Papers.arxiv_2611_13728.lemma7_1`: `S₀(v) ∩ R₁(w) ≠ ∅` for `v ∈ S₁(w)` (`l7.1`).
* `Papers.arxiv_2611_13728.theta_not_eigenvalue`: `θ` is not an eigenvalue of `A_G` (`t7.2`).

## Source correspondence

* Section 6.2 (`Ulam_s_conjecture________________.tex:1009-1089`): `restrictLow`,
  `restrictHigh`, `lemma6_5` (`l6.5`), `lemma6_6_a`, `lemma6_6_b` (`l6.6`),
  `Counterexample.switchingGraph`, `lemma6_7` (`l6.7`), `switchingGraph_connected` (`t6.8`).
* Section 7 (`Ulam_s_conjecture________________.tex:1091-1123`):
  `k1_le_k0_of_theta_nonpos`, `lemma7_1` (`l7.1`), `theta_not_eigenvalue` (`t7.2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2611_13728

open SimpleGraph Matrix
open scoped Counterexample

section Section6_2

section RestrictionsAndLemma65

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]

/-- Restriction `f_L` of `f : V → ℚ` to the low vertices `L`. -/
def restrictLow (ce : Counterexample G H) (f : V → ℚ) : ce.LowVert → ℚ := fun v => f v.1

/-- Restriction `f_U` of `f : V → ℚ` to the high vertices `U`. -/
def restrictHigh (ce : Counterexample G H) (f : V → ℚ) : ce.HighVert → ℚ := fun w => f w.1

theorem restrictLow_def (ce : Counterexample G H) (f : V → ℚ) :
    restrictLow ce f = fun v => f v.1 := rfl

theorem restrictHigh_def (ce : Counterexample G H) (f : V → ℚ) :
    restrictHigh ce f = fun w => f w.1 := rfl

@[simp, grind =] theorem restrictLow_apply (ce : Counterexample G H) (f : V → ℚ)
    (v : ce.LowVert) : restrictLow ce f v = f v.1 := rfl

@[simp, grind =] theorem restrictHigh_apply (ce : Counterexample G H) (f : V → ℚ)
    (w : ce.HighVert) : restrictHigh ce f w = f w.1 := rfl

private lemma mem_lowFinset_iff' (ce : Counterexample G H) (x : V) :
    x ∈ ce.lowFinset ↔ G.degree x = ce.d := by
  rw [show ce.lowFinset = Finset.univ.filter fun v => G.degree v = ce.d from rfl]
  simp

private lemma mem_highFinset_iff' (ce : Counterexample G H) (x : V) :
    x ∈ ce.highFinset ↔ G.degree x = ce.d + 1 := by
  rw [show ce.highFinset = Finset.univ.filter fun v => G.degree v = ce.d + 1 from rfl]
  simp

private lemma sum_univ_eq_low_add_high (ce : Counterexample G H) {α : Type*}
    [AddCommMonoid α] (φ : V → α) :
    ∑ u : V, φ u = (∑ v : ce.LowVert, φ v.1) + (∑ w : ce.HighVert, φ w.1) := by
  classical
  have huniv : ce.lowFinset ∪ ce.highFinset = Finset.univ := by
    ext x
    simp only [Finset.mem_union, mem_lowFinset_iff', mem_highFinset_iff', Finset.mem_univ,
      iff_true]
    exact ce.degree_dichotomy x
  have hdisj : Disjoint ce.lowFinset ce.highFinset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_lowFinset_iff'] at hx1
    rw [mem_highFinset_iff'] at hx2
    omega
  have hlow : ∑ v : ce.LowVert, φ v.1 = ∑ v ∈ ce.lowFinset, φ v := by
    have heq : ∑ v : ce.LowVert, φ v.1 = ∑ v : ce.lowFinset, φ v.1 :=
      Fintype.sum_equiv (Equiv.subtypeEquiv (Equiv.refl V) (fun x =>
        (mem_lowFinset_iff' ce x).symm)) _ _ fun _ => rfl
    rw [heq, Finset.sum_coe_sort ce.lowFinset φ]
  have hhigh : ∑ w : ce.HighVert, φ w.1 = ∑ w ∈ ce.highFinset, φ w := by
    have heq : ∑ w : ce.HighVert, φ w.1 = ∑ w : ce.highFinset, φ w.1 :=
      Fintype.sum_equiv (Equiv.subtypeEquiv (Equiv.refl V) (fun x =>
        (mem_highFinset_iff' ce x).symm)) _ _ fun _ => rfl
    rw [heq, Finset.sum_coe_sort ce.highFinset φ]
  rw [hlow, hhigh, ← Finset.sum_union hdisj, huniv]

/-- If `∑ u, f u • z_u = 0`, then `R₀ f_L = k₀ f_L`, `R₁ f_U = k₁ f_U`, `D₁ f_U = -k₀ f_L`,
and `D₀ᵀ f_L = -k₁ f_U`. -/
theorem lemma6_5 [DecidableEq V] (ce : Counterexample G H) (f : V → ℚ)
    (hf : ∑ u : V, f u • zVec G (ce.alt u) u = 0) :
    (ce.R0Mat *ᵥ restrictLow ce f = (ce.k0 : ℚ) • restrictLow ce f) ∧
    (ce.R1Mat *ᵥ restrictHigh ce f = (ce.k1 : ℚ) • restrictHigh ce f) ∧
    (ce.D1Mat *ᵥ restrictHigh ce f = -(ce.k0 : ℚ) • restrictLow ce f) ∧
    (ce.D0Matᵀ *ᵥ restrictLow ce f = -(ce.k1 : ℚ) • restrictHigh ce f) := by
  let A : Matrix V V ℚ := G.adjMatrix ℚ - (ce.theta : ℚ) • (1 : Matrix V V ℚ)
  have hmul : A *ᵥ (∑ u : V, f u • zVec G (ce.alt u) u) = 0 := by rw [hf, mulVec_zero]
  have hsum_apply : ∀ y : V, ∑ u : V, f u * zVec G (ce.alt u) u y = 0 := by
    intro y
    have hy := congrFun hf y
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hy
  have hterm : ∀ u : V,
      A *ᵥ (f u • zVec G (ce.alt u) u) =
        (if G.degree u = ce.d then (ce.k0 : ℚ) * f u else (ce.k1 : ℚ) * f u) •
          Pi.single u (1 : ℚ) -
          (if G.degree u = ce.d then 0 else f u • zVec G (ce.alt u) u) := by
    intro u
    rw [mulVec_smul]
    rcases ce.degree_dichotomy u with hu | hu
    · have heq := ce.eq_star_star_low hu
      change A *ᵥ zVec G (ce.alt u) u = (ce.k0 : ℚ) • Pi.single u (1 : ℚ) at heq
      rw [heq, hu]
      simp only [↓reduceIte, sub_zero, smul_smul, mul_comm]
    · have hne : G.degree u ≠ ce.d := by omega
      have heq := ce.eq_star_star_high hu
      have hA : A *ᵥ zVec G (ce.alt u) u =
          (ce.k1 : ℚ) • Pi.single u (1 : ℚ) - zVec G (ce.alt u) u := by
        have hsub : A = (G.adjMatrix ℚ - ((ce.theta : ℚ) - 1) • (1 : Matrix V V ℚ)) -
            (1 : Matrix V V ℚ) := by
          ext i j
          simp only [A, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
          ring
        rw [hsub, sub_mulVec, heq, one_mulVec]
      rw [hA, smul_sub, smul_smul]
      simp only [hne, ↓reduceIte, mul_comm]
  have heq_a : ∀ y : V,
      ∑ w : ce.HighVert, f w.1 * zVec G (ce.alt w.1) w.1 y =
        (if G.degree y = ce.d then (ce.k0 : ℚ) else (ce.k1 : ℚ)) * f y := by
    intro y
    have h0 := congrFun hmul y
    rw [mulVec_sum] at h0
    simp_rw [hterm] at h0
    have hsplit : (∑ u : V,
        ((if G.degree u = ce.d then (ce.k0 : ℚ) * f u else (ce.k1 : ℚ) * f u) •
          (Pi.single u (1 : ℚ) : V → ℚ) -
          if G.degree u = ce.d then 0 else f u • zVec G (ce.alt u) u)) y =
        (if G.degree y = ce.d then (ce.k0 : ℚ) * f y else (ce.k1 : ℚ) * f y) -
          ∑ w : ce.HighVert, f w.1 * zVec G (ce.alt w.1) w.1 y := by
      rw [Finset.sum_sub_distrib, Pi.sub_apply, Finset.sum_apply, Finset.sum_apply]
      congr 1
      · rw [Finset.sum_eq_single y]
        · simp
        · intro u _ huy
          simp [huy.symm]
        · simp
      · rw [sum_univ_eq_low_add_high ce]
        have hL0 : ∑ v : ce.LowVert,
            (if G.degree v.1 = ce.d then (0 : V → ℚ) else
              f v.1 • zVec G (ce.alt v.1) v.1) y = 0 := by
          refine Finset.sum_eq_zero fun v _ => ?_
          simp [v.2]
        rw [hL0, zero_add]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hne : G.degree w.1 ≠ ce.d := by have hw := w.2; omega
        simp [hne]
    rw [hsplit, Pi.zero_apply] at h0
    by_cases hy : G.degree y = ce.d <;> simp only [hy, ↓reduceIte] at h0 ⊢ <;> linarith
  have heq_b : ∀ y : V,
      ∑ v : ce.LowVert, f v.1 * zVec G (ce.alt v.1) v.1 y =
        -(if G.degree y = ce.d then (ce.k0 : ℚ) else (ce.k1 : ℚ)) * f y := by
    intro y
    have htot := hsum_apply y
    rw [sum_univ_eq_low_add_high ce] at htot
    linarith [heq_a y]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext v
    simp only [mulVec, dotProduct, restrictLow_apply, Pi.smul_apply, smul_eq_mul]
    have hR0 : ∀ v' : ce.LowVert, ce.R0Mat v v' = -zVec G (ce.alt v'.1) v'.1 v.1 := by
      intro v'
      have hT := congrFun (congrFun ce.R0Mat_transpose v) v'
      rw [Matrix.transpose_apply, Counterexample.R0Mat_apply] at hT
      rw [← hT, ce.zVec_alt_eq_of_low v'.1 v.2]
      split_ifs <;> norm_num
    simp only [hR0, neg_mul, Finset.sum_neg_distrib]
    have hcomm : ∑ x : ce.LowVert, zVec G (ce.alt x.1) x.1 v.1 * f x.1 =
        ∑ x : ce.LowVert, f x.1 * zVec G (ce.alt x.1) x.1 v.1 :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hb := heq_b v.1
    simp only [v.2, ↓reduceIte] at hb
    linarith
  · ext w
    simp only [mulVec, dotProduct, restrictHigh_apply, Pi.smul_apply, smul_eq_mul]
    have hR1 : ∀ w' : ce.HighVert, ce.R1Mat w w' = zVec G (ce.alt w'.1) w'.1 w.1 := by
      intro w'
      have hT := congrFun (congrFun ce.R1Mat_transpose w) w'
      rw [Matrix.transpose_apply, Counterexample.R1Mat_apply] at hT
      rw [← hT, ce.zVec_alt_high_eq_ite w'.1 w.2]
    simp_rw [hR1, mul_comm _ (f _)]
    have ha := heq_a w.1
    have hne : G.degree w.1 ≠ ce.d := by have hw := w.2; omega
    simp only [hne, ↓reduceIte] at ha
    linarith
  · ext v
    simp only [mulVec, dotProduct, restrictHigh_apply, restrictLow_apply, Pi.smul_apply,
      smul_eq_mul, neg_mul]
    have hD1 : ∀ w' : ce.HighVert, ce.D1Mat v w' = -zVec G (ce.alt w'.1) w'.1 v.1 := by
      intro w'
      rw [Counterexample.D1Mat_apply, ce.zVec_alt_low_eq_ite w'.1 v.2]
      split_ifs <;> norm_num
    simp_rw [hD1, neg_mul, Finset.sum_neg_distrib, mul_comm _ (f _)]
    have ha := heq_a v.1
    simp only [v.2, ↓reduceIte] at ha
    linarith
  · ext w
    simp only [mulVec, dotProduct, Matrix.transpose_apply, restrictLow_apply, restrictHigh_apply,
      Pi.smul_apply, smul_eq_mul, neg_mul]
    have hD0 : ∀ v' : ce.LowVert, ce.D0Mat v' w = zVec G (ce.alt v'.1) v'.1 w.1 := by
      intro v'
      rw [Counterexample.D0Mat_apply, ce.zVec_alt_eq_of_high v'.1 w.2]
    simp_rw [hD0, mul_comm _ (f _)]
    have hb := heq_b w.1
    have hne : G.degree w.1 ≠ ce.d := by have hw := w.2; omega
    simp only [hne, ↓reduceIte] at hb
    linarith

end RestrictionsAndLemma65

section EnergyIdentities

/-- Energy identity for a matrix `D : Matrix L U ℚ` with constant row sums `r` and constant
column sums `c`. -/
theorem lemma6_6_a {L U : Type*} [Fintype L] [Fintype U]
    (D : Matrix L U ℚ) (r c : ℚ)
    (hrow : ∀ v : L, ∑ w : U, D v w = r)
    (hcol : ∀ w : U, ∑ v : L, D v w = c)
    (φ : L → ℚ) (h : U → ℚ) :
    ∑ v : L, ∑ w : U, D v w * (h w - φ v) ^ 2 =
      c * (h ⬝ᵥ h) - 2 * (φ ⬝ᵥ (D *ᵥ h)) + r * (φ ⬝ᵥ φ) := by
  have hexp : ∀ v : L, ∀ w : U,
      D v w * (h w - φ v) ^ 2 =
        D v w * (h w * h w) - 2 * (φ v * (D v w * h w)) + D v w * (φ v * φ v) := by
    intro v w; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ v : L, ∑ w : U, D v w * (h w * h w) = c * (h ⬝ᵥ h) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol, dotProduct, Finset.mul_sum]
  have h2 : ∑ v : L, ∑ w : U, 2 * (φ v * (D v w * h w)) = 2 * (φ ⬝ᵥ (D *ᵥ h)) := by
    simp_rw [← Finset.mul_sum, dotProduct, mulVec, dotProduct]
  have h3 : ∑ v : L, ∑ w : U, D v w * (φ v * φ v) = r * (φ ⬝ᵥ φ) := by
    simp_rw [← Finset.sum_mul, hrow, dotProduct, Finset.mul_sum]
  rw [h1, h2, h3]

/-- Energy identity for a symmetric matrix `R : Matrix X X ℚ` with constant row sums `k`. -/
theorem lemma6_6_b {X : Type*} [Fintype X]
    (R : Matrix X X ℚ) (k : ℚ)
    (hsym : Rᵀ = R)
    (hrow : ∀ x : X, ∑ y : X, R x y = k)
    (ψ : X → ℚ) :
    ∑ x : X, ∑ y : X, R x y * (ψ x - ψ y) ^ 2 =
      2 * (k * (ψ ⬝ᵥ ψ) - ψ ⬝ᵥ (R *ᵥ ψ)) := by
  have hcol : ∀ y : X, ∑ x : X, R x y = k := fun y => by
    have h := hrow y
    refine (Finset.sum_congr rfl fun x _ => ?_).trans h
    have hxy := congrFun (congrFun hsym y) x
    simpa [Matrix.transpose_apply] using hxy
  have h6a := lemma6_6_a R k k hrow hcol ψ ψ
  have hsq : ∑ x : X, ∑ y : X, R x y * (ψ x - ψ y) ^ 2 =
      ∑ x : X, ∑ y : X, R x y * (ψ y - ψ x) ^ 2 :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hsq, h6a]
  ring

end EnergyIdentities

section SwitchingGraphDef

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]

namespace Counterexample

/-- The switching graph `𝒯` on `V`: distinct vertices `u` and `x` are adjacent if and only if
`z_u(x) ≠ 0` or `z_x(u) ≠ 0`. -/
noncomputable def switchingGraph (ce : Counterexample G H) : SimpleGraph V where
  Adj u x := u ≠ x ∧ (zVec G (ce.alt u) u x ≠ 0 ∨ zVec G (ce.alt x) x u ≠ 0)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

theorem switchingGraph_def (ce : Counterexample G H) :
    ce.switchingGraph =
      { Adj := fun u x => u ≠ x ∧ (zVec G (ce.alt u) u x ≠ 0 ∨ zVec G (ce.alt x) x u ≠ 0)
        symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ } := rfl

@[simp, grind =] theorem switchingGraph_adj (ce : Counterexample G H) (u x : V) :
    ce.switchingGraph.Adj u x ↔
      u ≠ x ∧ (zVec G (ce.alt u) u x ≠ 0 ∨ zVec G (ce.alt x) x u ≠ 0) :=
  Iff.rfl

theorem switchingGraph_adj_of_zVec_ne_zero (ce : Counterexample G H) {u x : V}
    [DecidableRel (ce.alt u).Adj] (hz : zVec G (ce.alt u) u x ≠ 0) :
    ce.switchingGraph.Adj u x := by
  have hne : u ≠ x := by
    rintro rfl
    exact hz (zVec_apply_self G (ce.alt u) u)
  rw [switchingGraph_adj]
  refine ⟨hne, Or.inl ?_⟩
  convert hz

/-- Four-type edge characterization (`R₀`, `R₁`, `D₀`, `D₁`) of `ce.switchingGraph`. -/
theorem switchingGraph_adj_iff_cases (ce : Counterexample G H) (u x : V) :
    ce.switchingGraph.Adj u x ↔
      (G.degree u = ce.d ∧ G.degree x = ce.d ∧ x ∈ ce.R0 u) ∨
      (G.degree u = ce.d + 1 ∧ G.degree x = ce.d + 1 ∧ x ∈ ce.R1 u) ∨
      (G.degree u = ce.d ∧ G.degree x = ce.d + 1 ∧ (x ∈ ce.S0 u ∨ u ∈ ce.S1 x)) ∨
      (G.degree u = ce.d + 1 ∧ G.degree x = ce.d ∧ (u ∈ ce.S0 x ∨ x ∈ ce.S1 u)) := by
  classical
  rw [switchingGraph_adj]
  have hne_z : ∀ a b : V, zVec G (ce.alt a) a b ≠ 0 → a ≠ b := by
    intro a b hz hab
    subst hab
    exact hz (zVec_apply_self G (ce.alt a) a)
  constructor
  · rintro ⟨hne, h | h⟩
    · rcases ce.degree_dichotomy u with hu | hu <;> rcases ce.degree_dichotomy x with hx | hx
      · left
        refine ⟨hu, hx, ?_⟩
        rw [ce.zVec_alt_eq_of_low u hx] at h
        by_contra hnot
        simp [hnot] at h
      · right; right; left
        refine ⟨hu, hx, Or.inl ?_⟩
        rw [ce.zVec_alt_eq_of_high u hx] at h
        by_contra hnot
        simp [hnot] at h
      · right; right; right
        refine ⟨hu, hx, Or.inr ?_⟩
        rw [ce.zVec_alt_low_eq_ite u hx] at h
        by_contra hnot
        simp [hnot] at h
      · right; left
        refine ⟨hu, hx, ?_⟩
        rw [ce.zVec_alt_high_eq_ite u hx] at h
        by_contra hnot
        simp [hnot] at h
    · rcases ce.degree_dichotomy u with hu | hu <;> rcases ce.degree_dichotomy x with hx | hx
      · left
        refine ⟨hu, hx, (ce.lemma5_1_a_R0 hu hx).mpr ?_⟩
        rw [ce.zVec_alt_eq_of_low x hu] at h
        by_contra hnot
        simp [hnot] at h
      · right; right; left
        refine ⟨hu, hx, Or.inr ?_⟩
        rw [ce.zVec_alt_low_eq_ite x hu] at h
        by_contra hnot
        simp [hnot] at h
      · right; right; right
        refine ⟨hu, hx, Or.inl ?_⟩
        rw [ce.zVec_alt_eq_of_high x hu] at h
        by_contra hnot
        simp [hnot] at h
      · right; left
        refine ⟨hu, hx, (ce.lemma5_1_a_R1 hu hx).mpr ?_⟩
        rw [ce.zVec_alt_high_eq_ite x hu] at h
        by_contra hnot
        simp [hnot] at h
  · rintro (⟨hu, hx, hr0⟩ | ⟨hu, hx, hr1⟩ | ⟨hu, hx, hs0 | hs1⟩ | ⟨hu, hx, hs0 | hs1⟩)
    · have hz : zVec G (ce.alt u) u x ≠ 0 := by
        rw [ce.zVec_alt_eq_of_low u hx]
        simp [hr0]
      exact ⟨hne_z u x hz, Or.inl (by convert hz)⟩
    · have hz : zVec G (ce.alt u) u x ≠ 0 := by
        rw [ce.zVec_alt_high_eq_ite u hx]
        simp [hr1]
      exact ⟨hne_z u x hz, Or.inl (by convert hz)⟩
    · have hz : zVec G (ce.alt u) u x ≠ 0 := by
        rw [ce.zVec_alt_eq_of_high u hx]
        simp [hs0]
      exact ⟨hne_z u x hz, Or.inl (by convert hz)⟩
    · have hz : zVec G (ce.alt x) x u ≠ 0 := by
        rw [ce.zVec_alt_low_eq_ite x hu]
        simp [hs1]
      exact ⟨(hne_z x u hz).symm, Or.inr (by convert hz)⟩
    · have hz : zVec G (ce.alt x) x u ≠ 0 := by
        rw [ce.zVec_alt_eq_of_high x hu]
        simp [hs0]
      exact ⟨(hne_z x u hz).symm, Or.inr (by convert hz)⟩
    · have hz : zVec G (ce.alt u) u x ≠ 0 := by
        rw [ce.zVec_alt_low_eq_ite u hx]
        simp [hs1]
      exact ⟨hne_z u x hz, Or.inl (by convert hz)⟩

end Counterexample

end SwitchingGraphDef

section Lemma67AndTheorem68

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]

private lemma R0Mat_row_sum [DecidableEq V] (ce : Counterexample G H) (v : ce.LowVert) :
    ∑ v' : ce.LowVert, ce.R0Mat v v' = (ce.k0 : ℚ) := by
  have hsub : ∑ v' : ce.LowVert, ce.R0Mat v v' =
      ∑ x : V, if x ∈ ce.R0 v.1 then (1 : ℚ) else 0 := by
    have huniv := sum_univ_eq_low_add_high ce
      (fun x : V => if x ∈ ce.R0 v.1 then (1 : ℚ) else 0)
    have hH0 : ∑ w : ce.HighVert, (if w.1 ∈ ce.R0 v.1 then (1 : ℚ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      have hn : w.1 ∉ ce.R0 v.1 := fun h => by
        have hdeg := ce.mem_R0_low h
        have hw := w.2
        omega
      simp [hn]
    rw [hH0, add_zero] at huniv
    rw [huniv]
    exact Finset.sum_congr rfl fun v' _ => Counterexample.R0Mat_apply ce v v'
  rw [hsub, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, ce.R0_card v.2]

private lemma R1Mat_row_sum [DecidableEq V] (ce : Counterexample G H) (w : ce.HighVert) :
    ∑ w' : ce.HighVert, ce.R1Mat w w' = (ce.k1 : ℚ) := by
  have hsub : ∑ w' : ce.HighVert, ce.R1Mat w w' =
      ∑ x : V, if x ∈ ce.R1 w.1 then (1 : ℚ) else 0 := by
    have huniv := sum_univ_eq_low_add_high ce
      (fun x : V => if x ∈ ce.R1 w.1 then (1 : ℚ) else 0)
    have hL0 : ∑ v : ce.LowVert, (if v.1 ∈ ce.R1 w.1 then (1 : ℚ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      have hn : v.1 ∉ ce.R1 w.1 := fun h => by
        have hdeg := ce.mem_R1_high h
        have hv := v.2
        omega
      simp [hn]
    rw [hL0, zero_add] at huniv
    rw [huniv]
    exact Finset.sum_congr rfl fun w' _ => Counterexample.R1Mat_apply ce w w'
  rw [hsub, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, ce.R1_card w.2]

/-- If `∑ u, f u • z_u = 0`, then the piecewise function taking `f x` on `L` and
`-(δ / k₀) f w` on `U` is constant across every edge of `𝒯`. -/
theorem lemma6_7 [DecidableEq V] (ce : Counterexample G H) (f : V → ℚ)
    (hf : ∑ u : V, f u • zVec G (ce.alt u) u = 0) {u x : V}
    (hadj : ce.switchingGraph.Adj u x) :
    (if G.degree u = ce.d then f u else -((ce.delta : ℚ) / (ce.k0 : ℚ)) * f u) =
      (if G.degree x = ce.d then f x else -((ce.delta : ℚ) / (ce.k0 : ℚ)) * f x) := by
  obtain ⟨hR0, hR1, hD1, hD0T⟩ := lemma6_5 ce f hf
  let φ : ce.LowVert → ℚ := restrictLow ce f
  let h : ce.HighVert → ℚ := -((ce.delta : ℚ) / (ce.k0 : ℚ)) • restrictHigh ce f
  have hk0_pos : (0 : ℚ) < (ce.k0 : ℚ) := by exact_mod_cast ce.k0_pos
  have hk0_ne : (ce.k0 : ℚ) ≠ 0 := ne_of_gt hk0_pos
  have hdelta_pos : (0 : ℚ) < (ce.delta : ℚ) := by exact_mod_cast ce.delta_pos
  have hdelta_ne : (ce.delta : ℚ) ≠ 0 := ne_of_gt hdelta_pos
  have hgd : (ce.gamma : ℚ) * (ce.delta : ℚ) = (ce.k0 : ℚ) * (ce.k1 : ℚ) := by
    exact_mod_cast ce.gamma_mul_delta
  have hR0φ : ce.R0Mat *ᵥ φ = (ce.k0 : ℚ) • φ := hR0
  have hR1h : ce.R1Mat *ᵥ h = (ce.k1 : ℚ) • h := by
    simp only [h, mulVec_smul, hR1, smul_smul]
    rw [mul_comm _ (ce.k1 : ℚ)]
  have hD1h : ce.D1Mat *ᵥ h = (ce.delta : ℚ) • φ := by
    simp only [h, mulVec_smul, hD1, smul_smul]
    ext v
    simp only [Pi.smul_apply, smul_eq_mul, φ]
    field_simp [hk0_ne]
  have hD0Tφ : ce.D0Matᵀ *ᵥ φ = (ce.gamma : ℚ) • h := by
    rw [hD0T]
    ext w
    simp only [h, Pi.smul_apply, smul_eq_mul]
    have hk : (ce.gamma : ℚ) * ((ce.delta : ℚ) / (ce.k0 : ℚ)) = (ce.k1 : ℚ) := by
      field_simp [hk0_ne]
      linarith
    calc -(ce.k1 : ℚ) * restrictHigh ce f w
        = -((ce.gamma : ℚ) * ((ce.delta : ℚ) / (ce.k0 : ℚ))) * restrictHigh ce f w := by rw [hk]
      _ = (ce.gamma : ℚ) * (-((ce.delta : ℚ) / (ce.k0 : ℚ)) * restrictHigh ce f w) := by ring
  have hED0 : ∑ v : ce.LowVert, ∑ w : ce.HighVert, ce.D0Mat v w * (h w - φ v) ^ 2 =
      (ce.k0 : ℚ) * (φ ⬝ᵥ φ) - (ce.gamma : ℚ) * (h ⬝ᵥ h) := by
    rw [lemma6_6_a ce.D0Mat (ce.k0 : ℚ) (ce.gamma : ℚ) ce.D0Mat_row_sum ce.D0Mat_col_sum φ h]
    have hdot : φ ⬝ᵥ (ce.D0Mat *ᵥ h) = (ce.gamma : ℚ) * (h ⬝ᵥ h) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hD0Tφ, smul_dotProduct, smul_eq_mul]
    rw [hdot]
    ring
  have hED1 : ∑ v : ce.LowVert, ∑ w : ce.HighVert, ce.D1Mat v w * (h w - φ v) ^ 2 =
      (ce.k1 : ℚ) * (h ⬝ᵥ h) - (ce.delta : ℚ) * (φ ⬝ᵥ φ) := by
    rw [lemma6_6_a ce.D1Mat (ce.delta : ℚ) (ce.k1 : ℚ) ce.D1Mat_row_sum ce.D1Mat_col_sum φ h]
    have hdot : φ ⬝ᵥ (ce.D1Mat *ᵥ h) = (ce.delta : ℚ) * (φ ⬝ᵥ φ) := by
      rw [hD1h, dotProduct_smul, smul_eq_mul]
    rw [hdot]
    ring
  have hcomb : (ce.delta : ℚ) *
      (∑ v : ce.LowVert, ∑ w : ce.HighVert, ce.D0Mat v w * (h w - φ v) ^ 2) +
      (ce.k0 : ℚ) *
      (∑ v : ce.LowVert, ∑ w : ce.HighVert, ce.D1Mat v w * (h w - φ v) ^ 2) = 0 := by
    rw [hED0, hED1]
    calc (ce.delta : ℚ) * ((ce.k0 : ℚ) * (φ ⬝ᵥ φ) - (ce.gamma : ℚ) * (h ⬝ᵥ h)) +
          (ce.k0 : ℚ) * ((ce.k1 : ℚ) * (h ⬝ᵥ h) - (ce.delta : ℚ) * (φ ⬝ᵥ φ))
        = ((ce.k0 : ℚ) * (ce.k1 : ℚ) - (ce.gamma : ℚ) * (ce.delta : ℚ)) * (h ⬝ᵥ h) := by ring
      _ = 0 := by rw [hgd, sub_self, zero_mul]
  have hD0_nonneg : ∀ v : ce.LowVert, ∀ w : ce.HighVert, 0 ≤ ce.D0Mat v w * (h w - φ v) ^ 2 := by
    intro v w
    refine mul_nonneg ?_ (sq_nonneg _)
    rw [Counterexample.D0Mat_apply]
    split_ifs <;> norm_num
  have hD1_nonneg : ∀ v : ce.LowVert, ∀ w : ce.HighVert, 0 ≤ ce.D1Mat v w * (h w - φ v) ^ 2 := by
    intro v w
    refine mul_nonneg ?_ (sq_nonneg _)
    rw [Counterexample.D1Mat_apply]
    split_ifs <;> norm_num
  have hE0_nn : 0 ≤ ∑ v : ce.LowVert, ∑ w : ce.HighVert, ce.D0Mat v w * (h w - φ v) ^ 2 :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => hD0_nonneg v w
  have hE1_nn : 0 ≤ ∑ v : ce.LowVert, ∑ w : ce.HighVert, ce.D1Mat v w * (h w - φ v) ^ 2 :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => hD1_nonneg v w
  have hE0_zero : ∑ v : ce.LowVert, ∑ w : ce.HighVert, ce.D0Mat v w * (h w - φ v) ^ 2 = 0 := by
    nlinarith
  have hE1_zero : ∑ v : ce.LowVert, ∑ w : ce.HighVert, ce.D1Mat v w * (h w - φ v) ^ 2 = 0 := by
    nlinarith
  have hD0_eq : ∀ (v : ce.LowVert) (w : ce.HighVert), w.1 ∈ ce.S0 v.1 → φ v = h w := by
    intro v w hw
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun v' _ =>
      Finset.sum_nonneg fun w' _ => hD0_nonneg v' w').mp hE0_zero v (Finset.mem_univ v)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun w' _ => hD0_nonneg v w').mp
      hinner w (Finset.mem_univ w)
    rw [Counterexample.D0Mat_apply] at hterm
    simp only [hw, ↓reduceIte, one_mul, sq_eq_zero_iff, sub_eq_zero] at hterm
    exact hterm.symm
  have hD1_eq : ∀ (v : ce.LowVert) (w : ce.HighVert), v.1 ∈ ce.S1 w.1 → φ v = h w := by
    intro v w hv
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun v' _ =>
      Finset.sum_nonneg fun w' _ => hD1_nonneg v' w').mp hE1_zero v (Finset.mem_univ v)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun w' _ => hD1_nonneg v w').mp
      hinner w (Finset.mem_univ w)
    rw [Counterexample.D1Mat_apply] at hterm
    simp only [hv, ↓reduceIte, one_mul, sq_eq_zero_iff, sub_eq_zero] at hterm
    exact hterm.symm
  have hR0_zero : ∑ v : ce.LowVert, ∑ v' : ce.LowVert, ce.R0Mat v v' * (φ v - φ v') ^ 2 = 0 := by
    rw [lemma6_6_b ce.R0Mat (ce.k0 : ℚ) ce.R0Mat_transpose (R0Mat_row_sum ce) φ, hR0φ,
      dotProduct_smul, smul_eq_mul, sub_self, mul_zero]
  have hR1_zero : ∑ w : ce.HighVert, ∑ w' : ce.HighVert, ce.R1Mat w w' * (h w - h w') ^ 2 = 0 := by
    rw [lemma6_6_b ce.R1Mat (ce.k1 : ℚ) ce.R1Mat_transpose (R1Mat_row_sum ce) h, hR1h]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    have hsum_eq : ∑ i : ce.HighVert, (ce.k1 : ℚ) * (h i * h i) =
        ∑ x : ce.HighVert, h x * ((ce.k1 : ℚ) * h x) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum_eq, sub_self, mul_zero]
  have hR0_nonneg : ∀ v v' : ce.LowVert, 0 ≤ ce.R0Mat v v' * (φ v - φ v') ^ 2 := by
    intro v v'
    refine mul_nonneg ?_ (sq_nonneg _)
    rw [Counterexample.R0Mat_apply]
    split_ifs <;> norm_num
  have hR1_nonneg : ∀ w w' : ce.HighVert, 0 ≤ ce.R1Mat w w' * (h w - h w') ^ 2 := by
    intro w w'
    refine mul_nonneg ?_ (sq_nonneg _)
    rw [Counterexample.R1Mat_apply]
    split_ifs <;> norm_num
  have hR0_eq : ∀ (v v' : ce.LowVert), v'.1 ∈ ce.R0 v.1 → φ v = φ v' := by
    intro v v' hv'
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => hR0_nonneg a b).mp hR0_zero v (Finset.mem_univ v)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hR0_nonneg v b).mp
      hinner v' (Finset.mem_univ v')
    rw [Counterexample.R0Mat_apply] at hterm
    simp only [hv', ↓reduceIte, one_mul, sq_eq_zero_iff, sub_eq_zero] at hterm
    exact hterm
  have hR1_eq : ∀ (w w' : ce.HighVert), w'.1 ∈ ce.R1 w.1 → h w = h w' := by
    intro w w' hw'
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => hR1_nonneg a b).mp hR1_zero w (Finset.mem_univ w)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hR1_nonneg w b).mp
      hinner w' (Finset.mem_univ w')
    rw [Counterexample.R1Mat_apply] at hterm
    simp only [hw', ↓reduceIte, one_mul, sq_eq_zero_iff, sub_eq_zero] at hterm
    exact hterm
  have hphi_eq : ∀ (v : ce.LowVert), f v.1 = φ v := fun _ => rfl
  have hh_eq : ∀ (w : ce.HighVert), -((ce.delta : ℚ) / (ce.k0 : ℚ)) * f w.1 = h w := fun _ => rfl
  rw [ce.switchingGraph_adj_iff_cases u x] at hadj
  rcases hadj with ⟨hu, hx, hr0⟩ | ⟨hu, hx, hr1⟩ | ⟨hu, hx, hs0 | hs1⟩ | ⟨hu, hx, hs0 | hs1⟩
  · simp only [hu, hx, ↓reduceIte]
    exact hR0_eq ⟨u, hu⟩ ⟨x, hx⟩ hr0
  · have hnu : G.degree u ≠ ce.d := by omega
    have hnx : G.degree x ≠ ce.d := by omega
    simp only [hnu, hnx, ↓reduceIte]
    exact hR1_eq ⟨u, hu⟩ ⟨x, hx⟩ hr1
  · have hnx : G.degree x ≠ ce.d := by omega
    simp only [hu, hnx, ↓reduceIte]
    exact hD0_eq ⟨u, hu⟩ ⟨x, hx⟩ hs0
  · have hnx : G.degree x ≠ ce.d := by omega
    simp only [hu, hnx, ↓reduceIte]
    exact hD1_eq ⟨u, hu⟩ ⟨x, hx⟩ hs1
  · have hnu : G.degree u ≠ ce.d := by omega
    simp only [hnu, hx, ↓reduceIte]
    exact (hD0_eq ⟨x, hx⟩ ⟨u, hu⟩ hs0).symm
  · have hnu : G.degree u ≠ ce.d := by omega
    simp only [hnu, hx, ↓reduceIte]
    exact (hD1_eq ⟨x, hx⟩ ⟨u, hu⟩ hs1).symm

/-- Under the orthogonality hypothesis `∑ u, f u • z_u = 0`, the piecewise function taking
`f x` on `L` and `-(δ / k₀) f w` on `U` is constant on every connected component of `𝒯`. -/
theorem lemma6_7_reachable [DecidableEq V] (ce : Counterexample G H) (f : V → ℚ)
    (hf : ∑ u : V, f u • zVec G (ce.alt u) u = 0) {u x : V}
    (hreach : ce.switchingGraph.Reachable u x) :
    (if G.degree u = ce.d then f u else -((ce.delta : ℚ) / (ce.k0 : ℚ)) * f u) =
      (if G.degree x = ce.d then f x else -((ce.delta : ℚ) / (ce.k0 : ℚ)) * f x) := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih => exact (lemma6_7 ce f hf hab).trans ih

private lemma sum_subtype_eq_univ {α : Type*} [AddCommMonoid α]
    (B : Set V) [DecidablePred (· ∈ B)] (φ : V → α) (hzero : ∀ x ∉ B, φ x = 0) :
    ∑ x : ↥B, φ x.1 = ∑ x : V, φ x := by
  have h1 : ∑ x : ↥B, φ x.1 = ∑ x : B.toFinset, φ x.1 :=
    Fintype.sum_equiv (Equiv.subtypeEquiv (Equiv.refl V) fun x => Set.mem_toFinset.symm)
      _ _ fun _ => rfl
  rw [h1, Finset.sum_coe_sort B.toFinset φ]
  exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx =>
    hzero x fun h => hx (Set.mem_toFinset.mpr h)

/-- The switching graph `𝒯` is connected. -/
theorem switchingGraph_connected (ce : Counterexample G H) :
    ce.switchingGraph.Connected := by
  classical
  have hne : Nonempty V := by obtain ⟨v, _⟩ := ce.exists_low; exact ⟨v⟩
  refine ⟨fun u₀ v₀ => ?_⟩
  let B : Set V := {x : V | ce.switchingGraph.Reachable u₀ x}
  have hu₀B : u₀ ∈ B := Reachable.refl u₀
  have hstep1 : ∀ u ∈ B, ∀ x : V, zVec G (ce.alt u) u x ≠ 0 → x ∈ B := by
    intro u hu x hz
    exact hu.trans (ce.switchingGraph_adj_of_zVec_ne_zero hz).reachable
  have hstep1_not : ∀ u ∈ B, ∀ x ∉ B, zVec G (ce.alt u) u x = 0 := by
    intro u hu x hx
    by_contra hnz
    exact hx (hstep1 u hu x hnz)
  let ZB : Matrix ↥B ↥B ℚ := Matrix.of fun x u => zVec G (ce.alt u.1) u.1 x.1
  let ξ : ↥B → ℚ := fun u =>
    if G.degree u.1 = ce.d then 1 else -((ce.k0 : ℚ) / (ce.delta : ℚ))
  have hk0_pos : (0 : ℚ) < (ce.k0 : ℚ) := by exact_mod_cast ce.k0_pos
  have hk0_ne : (ce.k0 : ℚ) ≠ 0 := ne_of_gt hk0_pos
  have hdelta_pos : (0 : ℚ) < (ce.delta : ℚ) := by exact_mod_cast ce.delta_pos
  have hdelta_ne : (ce.delta : ℚ) ≠ 0 := ne_of_gt hdelta_pos
  have hker_right : LinearMap.ker ZB.mulVecLin ≤ Submodule.span ℚ {ξ} := by
    intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    let f : V → ℚ := fun u => if hu : u ∈ B then c ⟨u, hu⟩ else 0
    have hf : ∑ u : V, f u • zVec G (ce.alt u) u = 0 := by
      ext x
      rw [Finset.sum_apply, Pi.zero_apply]
      simp_rw [Pi.smul_apply, smul_eq_mul]
      have hsub : ∑ u : V, f u * zVec G (ce.alt u) u x =
          ∑ u : ↥B, c u * zVec G (ce.alt u.1) u.1 x := by
        rw [← sum_subtype_eq_univ B (fun u => f u * zVec G (ce.alt u) u x) (fun u hu => by
          simp [f, hu])]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hu : u.1 ∈ B := u.2
        simp [f, hu]
      rw [hsub]
      by_cases hx : x ∈ B
      · have hcx := congrFun hc ⟨x, hx⟩
        simpa [ZB, mulVec, dotProduct, mul_comm] using hcx
      · refine Finset.sum_eq_zero fun u _ => ?_
        rw [hstep1_not u.1 u.2 x hx, mul_zero]
    let t : ℚ := if G.degree u₀ = ce.d then f u₀ else -((ce.delta : ℚ) / (ce.k0 : ℚ)) * f u₀
    have hc_eq : c = t • ξ := by
      ext u
      have hreach := lemma6_7_reachable ce f hf u.2
      have hfu : f u.1 = c u := by simp [f, u.2]
      simp only [Pi.smul_apply, smul_eq_mul, ξ]
      by_cases hdu : G.degree u.1 = ce.d
      · simp only [hdu, ↓reduceIte] at hreach ⊢
        rw [← hfu, ← hreach]
        dsimp only [t]
        ring
      · simp only [hdu, ↓reduceIte] at hreach ⊢
        rw [← hfu]
        have hcalc : -((ce.delta : ℚ) / (ce.k0 : ℚ)) * f u.1 = t := hreach.symm
        calc f u.1 = -((ce.k0 : ℚ) / (ce.delta : ℚ)) *
              (-((ce.delta : ℚ) / (ce.k0 : ℚ)) * f u.1) := by field_simp [hk0_ne, hdelta_ne]
          _ = t * -((ce.k0 : ℚ) / (ce.delta : ℚ)) := by rw [hcalc]; ring
    rw [hc_eq]
    exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton ξ))
  have hfinrank_right : Module.finrank ℚ (LinearMap.ker ZB.mulVecLin) ≤ 1 :=
    (Submodule.finrank_mono hker_right).trans (finrank_span_le_card ({ξ} : Set (↥B → ℚ)))
  have hfinrank_eq : Module.finrank ℚ (LinearMap.ker ZBᵀ.mulVecLin) =
      Module.finrank ℚ (LinearMap.ker ZB.mulVecLin) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ZB.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker ZBᵀ.mulVecLin
    have hr1 : Module.finrank ℚ (LinearMap.range ZB.mulVecLin) = ZB.rank :=
      (Matrix.rank_eq_finrank_range_toLin ZB (Pi.basisFun ℚ ↥B) (Pi.basisFun ℚ ↥B)).symm
    have hr2 : Module.finrank ℚ (LinearMap.range ZBᵀ.mulVecLin) = ZBᵀ.rank :=
      (Matrix.rank_eq_finrank_range_toLin ZBᵀ (Pi.basisFun ℚ ↥B) (Pi.basisFun ℚ ↥B)).symm
    rw [hr1] at h1
    rw [hr2, Matrix.rank_transpose] at h2
    omega
  have hfinrank_left : Module.finrank ℚ (LinearMap.ker ZBᵀ.mulVecLin) ≤ 1 :=
    hfinrank_eq.le.trans hfinrank_right
  let ones : ↥B → ℚ := fun _ => 1
  have hones_ne : ones ≠ 0 := fun h => by
    have h0 := congrFun h ⟨u₀, hu₀B⟩
    norm_num [ones] at h0
  have hones_ker : ones ∈ LinearMap.ker ZBᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext u
    simp only [mulVec, dotProduct, Matrix.transpose_apply, ZB, Matrix.of_apply, ones, mul_one,
      Pi.zero_apply]
    have hsub : ∑ x : ↥B, zVec G (ce.alt u.1) u.1 x.1 = ∑ x : V, zVec G (ce.alt u.1) u.1 x :=
      sum_subtype_eq_univ B (fun x => zVec G (ce.alt u.1) u.1 x) (hstep1_not u.1 u.2)
    rw [hsub]
    exact (lemma3_1_a ce (mem_deckClass_self G) (ce.alt_mem u.1).1
      (fun a b ha hb => ((ce.alt_mem u.1).2 a b ha hb).symm)).2.1
  have hspan_le : Submodule.span ℚ {ones} ≤ LinearMap.ker ZBᵀ.mulVecLin :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hones_ker)
  have hker_left : LinearMap.ker ZBᵀ.mulVecLin = Submodule.span ℚ {ones} := by
    refine (Submodule.eq_of_le_of_finrank_le hspan_le ?_).symm
    rw [finrank_span_singleton hones_ne]
    exact hfinrank_left
  have hmod : G.IsModule B := by
    intro i hi x₁ x₂ hx₁ hx₂
    let r : ↥B → ℚ := fun x => if G.Adj i x.1 then 1 else 0
    have hr_ker : r ∈ LinearMap.ker ZBᵀ.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext u
      simp only [mulVec, dotProduct, Matrix.transpose_apply, ZB, Matrix.of_apply, Pi.zero_apply]
      have hsub : ∑ x : ↥B, zVec G (ce.alt u.1) u.1 x.1 * r x =
          ∑ x : V, (if G.Adj i x then 1 else 0) * zVec G (ce.alt u.1) u.1 x := by
        rw [← sum_subtype_eq_univ B
          (fun x => (if G.Adj i x then (1 : ℚ) else 0) * zVec G (ce.alt u.1) u.1 x)
          (fun x hx => by rw [hstep1_not u.1 u.2 x hx, mul_zero])]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [r, mul_comm]
      have hAG : ∑ x : V, (if G.Adj i x then (1 : ℚ) else 0) * zVec G (ce.alt u.1) u.1 x =
          (G.adjMatrix ℚ *ᵥ zVec G (ce.alt u.1) u.1) i := by
        rw [adjMatrix_mulVec_apply, G.neighborFinset_eq_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hadj : G.Adj i x <;> simp [hadj]
      have hiu : i ≠ u.1 := fun h => hi (h ▸ u.2)
      have hzi : zVec G (ce.alt u.1) u.1 i = 0 := hstep1_not u.1 u.2 i hi
      rw [hsub, hAG]
      rcases ce.degree_dichotomy u.1 with hu | hu
      · rw [ce.adjMatrix_mulVec_zVec_low_apply hu hiu, hzi, mul_zero]
      · rw [ce.adjMatrix_mulVec_zVec_high_apply hu hiu, hzi, mul_zero]
    rw [hker_left, Submodule.mem_span_singleton] at hr_ker
    obtain ⟨t, ht⟩ := hr_ker
    have h1 := congrFun ht ⟨x₁, hx₁⟩
    have h2 := congrFun ht ⟨x₂, hx₂⟩
    simp only [r, ones, Pi.smul_apply, smul_eq_mul, mul_one] at h1 h2
    have heq : (if G.Adj i x₁ then (1 : ℚ) else 0) = if G.Adj i x₂ then 1 else 0 :=
      h1.symm.trans h2
    by_cases a1 : G.Adj i x₁ <;> by_cases a2 : G.Adj i x₂ <;> simp [a1, a2] at heq ⊢
  have hBuniv : B = Set.univ := by
    by_contra hBne
    let K := ce.alt u₀
    have hcoinc : ∀ x y, ¬ (x ∈ B ∧ y ∈ B) → (G.Adj x y ↔ K.Adj x y) := by
      intro x y hnot
      by_cases hxu : x = u₀
      · have hy : y ∉ B := fun hyB => hnot ⟨hxu ▸ hu₀B, hyB⟩
        have hz : zVec G K u₀ y = 0 := hstep1_not u₀ hu₀B y hy
        simp only [zVec_apply, sub_eq_zero] at hz
        rw [hxu]
        by_cases a1 : G.Adj u₀ y <;> by_cases a2 : K.Adj u₀ y <;> simp [a1, a2] at hz ⊢
      · by_cases hyu : y = u₀
        · have hx : x ∉ B := fun hxB => hnot ⟨hxB, hyu ▸ hu₀B⟩
          have hz : zVec G K u₀ x = 0 := hstep1_not u₀ hu₀B x hx
          simp only [zVec_apply, sub_eq_zero] at hz
          rw [hyu, G.adj_comm x u₀, K.adj_comm x u₀]
          by_cases a1 : G.Adj u₀ x <;> by_cases a2 : K.Adj u₀ x <;> simp [a1, a2] at hz ⊢
        · exact ((ce.alt_mem u₀).2 x y hxu hyu).symm
    obtain ⟨eGK⟩ := iso_of_sameDeck_of_isModule (ce.alt_mem u₀).1 hmod hBne hcoinc
    obtain ⟨eKH⟩ := ce.alt_iso_H u₀
    exact ce.not_iso.elim (eGK.trans eKH)
  have hv₀B : v₀ ∈ B := hBuniv.symm ▸ Set.mem_univ v₀
  exact hv₀B

end Lemma67AndTheorem68

end Section6_2

section Section7

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]

/-- When `θ ≤ 0`, `k₁ - k₀ = θ` gives `k₁ ≤ k₀`. -/
theorem k1_le_k0_of_theta_nonpos (ce : Counterexample G H) (hθ : ce.theta ≤ 0) :
    ce.k1 ≤ ce.k0 := by
  have h52 := ce.lemma5_2
  omega

/-- Assuming `θ ≤ 0` (so `k₁ ≤ k₀`), if `v ∈ L`, `w ∈ U`, and `v ∈ S₁(w)`, then
`S₀(v) ∩ R₁(w)` is nonempty. -/
theorem lemma7_1 [DecidableEq V] (ce : Counterexample G H) (hθ : ce.theta ≤ 0) {v w : V}
    (hv : G.degree v = ce.d) (hw : G.degree w = ce.d + 1) (hmem : v ∈ ce.S1 w) :
    (ce.S0 v ∩ ce.R1 w).Nonempty := by
  classical
  have hk : ce.k1 ≤ ce.k0 := k1_le_k0_of_theta_nonpos ce hθ
  have hk1 : 1 ≤ ce.k1 := ce.k1_pos
  have hw_not_S0 : w ∉ ce.S0 v := fun h => ce.mem_S1_not_adj hmem (ce.mem_S0_adj h).symm
  have h51 := ce.lemma5_1_b_dot ⟨v, hv⟩ ⟨w, hw⟩
  have hdot : zVec G (ce.alt v) v ⬝ᵥ zVec G (ce.alt w) w = (ce.k0 : ℚ) := by
    have h2 := h51.2
    simp only [hw_not_S0, ↓reduceIte, hmem, mul_zero, mul_one, zero_add] at h2
    exact h2
  have hsum_nat : (ce.S0 v ∩ ce.R1 w).card + (ce.R0 v ∩ ce.S1 w).card = ce.k0 := by
    have h1 := h51.1
    rw [hdot] at h1
    exact_mod_cast h1
  have hsub : ce.R0 v ∩ ce.S1 w ⊆ (ce.S1 w).erase v := by
    intro x hx
    rw [Finset.mem_inter] at hx
    exact Finset.mem_erase.mpr ⟨ce.mem_R0_ne hx.1, hx.2⟩
  have hle : (ce.R0 v ∩ ce.S1 w).card ≤ ce.k1 - 1 := by
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem hmem, ce.S1_card hw] at hcard
  exact Finset.card_pos.mp (by omega)

private lemma altHigh_eq_alt (ce : Counterexample G H) (w : V) :
    ce.altHigh w = ce.alt w :=
  ce.eq_alt_of_mem_of_ne (ce.altHigh_mem w) (ce.altHigh_ne w)

/-- Assuming `θ ≤ 0`, `θ` is not an eigenvalue of `A_G`. -/
theorem theta_not_eigenvalue (ce : Counterexample G H) (hθ : ce.theta ≤ 0) (f : V → ℚ)
    (hf : (G.adjMatrix ℚ) *ᵥ f = (ce.theta : ℚ) • f) : f = 0 := by
  classical
  obtain ⟨hfa, hfb, hfc⟩ := lemma4_2 ce f hf
  let s : ∀ v : V, G.degree v = ce.d → V := fun v hv =>
    Classical.choose (Finset.card_pos.mp (by rw [ce.S0_card hv]; exact ce.k0_pos))
  have hs_mem : ∀ (v : V) (hv : G.degree v = ce.d), s v hv ∈ ce.S0 v := fun v hv =>
    Classical.choose_spec (Finset.card_pos.mp (by rw [ce.S0_card hv]; exact ce.k0_pos))
  let val : V → ℚ := fun x =>
    if hx : G.degree x = ce.d then f (s x hx) else f x
  have hval_S0 : ∀ {v y : V}, G.degree v = ce.d → y ∈ ce.S0 v → val v = f y := by
    intro v y hv hy
    simp only [val, hv, ↓reduceDIte]
    exact hfb v (ce.alt v) hv (ce.alt_mem v) (ce.alt_ne v) (s v hv) y (hs_mem v hv) hy
  have hval_high : ∀ {w : V}, G.degree w = ce.d + 1 → val w = f w := by
    intro w hw
    have hne : G.degree w ≠ ce.d := by omega
    simp only [val, hne, ↓reduceDIte]
  have hval_R1 : ∀ {w x : V}, G.degree w = ce.d + 1 → x ∈ ce.R1 w → f x = f w := by
    intro w x hw hx
    have hx' : x ∈ lostNeighbors G (ce.altHigh w) w := by
      rwa [altHigh_eq_alt ce w, ← ce.R1_def w]
    exact hfc w hw x hx'
  have hadj_const : ∀ {u x : V}, ce.switchingGraph.Adj u x → val u = val x := by
    have hD0_edge : ∀ {v w : V}, G.degree v = ce.d → G.degree w = ce.d + 1 →
        w ∈ ce.S0 v → val v = val w := fun hv hw hmem =>
      (hval_S0 hv hmem).trans (hval_high hw).symm
    have hR1_edge : ∀ {w w' : V}, G.degree w = ce.d + 1 → G.degree w' = ce.d + 1 →
        w' ∈ ce.R1 w → val w = val w' := fun hw hw' hmem =>
      (hval_high hw).trans ((hval_R1 hw hmem).symm.trans (hval_high hw').symm)
    have hD1_edge : ∀ {v w : V}, G.degree v = ce.d → G.degree w = ce.d + 1 →
        v ∈ ce.S1 w → val v = val w := by
      intro v w hv hw hmem
      obtain ⟨x, hx⟩ := lemma7_1 ce hθ hv hw hmem
      rw [Finset.mem_inter] at hx
      exact (hval_S0 hv hx.1).trans ((hval_R1 hw hx.2).trans (hval_high hw).symm)
    intro u x hadj
    rw [ce.switchingGraph_adj_iff_cases u x] at hadj
    rcases hadj with ⟨hu, hx, hr0⟩ | ⟨hu, hx, hr1⟩ | ⟨hu, hx, hs0 | hs1⟩ | ⟨hu, hx, hs0 | hs1⟩
    · obtain ⟨w, hw, hcw⟩ := ce.exists_mem_S1 hx
      have hvc : val x = val w := hD1_edge hx hw hcw
      have hdot_pos : 0 < zVec G (ce.alt u) u ⬝ᵥ zVec G (ce.alt w) w := by
        have hterm : zVec G (ce.alt u) u x * zVec G (ce.alt w) w x = 1 := by
          rw [(ce.mem_R0_iff_zVec u x).mp hr0, (ce.mem_S1_iff_zVec w x).mp hcw]
          norm_num
        have hle : zVec G (ce.alt u) u x * zVec G (ce.alt w) w x ≤
            zVec G (ce.alt u) u ⬝ᵥ zVec G (ce.alt w) w :=
          Finset.single_le_sum (fun y _ => ce.lemma5_1_b_prod_nonneg ⟨u, hu⟩ ⟨w, hw⟩ y)
            (Finset.mem_univ x)
        linarith
      have h51 := (ce.lemma5_1_b_dot ⟨u, hu⟩ ⟨w, hw⟩).2
      have hvw : val u = val w := by
        by_cases hws0 : w ∈ ce.S0 u
        · exact hD0_edge hu hw hws0
        · have hus1 : u ∈ ce.S1 w := by
            by_contra hnot
            simp only [hws0, hnot, ↓reduceIte, mul_zero, add_zero] at h51
            linarith
          exact hD1_edge hu hw hus1
      exact hvw.trans hvc.symm
    · exact hR1_edge hu hx hr1
    · exact hD0_edge hu hx hs0
    · exact hD1_edge hu hx hs1
    · exact (hD0_edge hx hu hs0).symm
    · exact (hD1_edge hx hu hs1).symm
  have hval_reach : ∀ {a b : V}, ce.switchingGraph.Reachable a b → val a = val b := by
    intro a b hreach
    obtain ⟨p⟩ := hreach
    induction p with
    | nil => rfl
    | cons hab _ ih => exact (hadj_const hab).trans ih
  obtain ⟨v₀, hv₀⟩ := ce.exists_low
  let C : ℚ := val v₀
  have hval_const : ∀ x : V, val x = C := fun x =>
    hval_reach ((switchingGraph_connected ce).preconnected x v₀)
  have hf_high : ∀ w : V, G.degree w = ce.d + 1 → f w = C := fun w hw =>
    (hval_high hw).symm.trans (hval_const w)
  have hAG_v₀ : (G.adjMatrix ℚ *ᵥ f) v₀ = (ce.b : ℚ) * C := by
    rw [adjMatrix_mulVec_apply]
    have hsum : ∑ w ∈ G.neighborFinset v₀, f w =
        ∑ w ∈ G.neighborFinset v₀, if G.degree w = ce.d + 1 then C else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rcases ce.degree_dichotomy w with hw | hw
      · have hne : G.degree w ≠ ce.d + 1 := by omega
        simp [hne, hfa w hw]
      · simp [hw, hf_high w hw]
    rw [hsum, ← Finset.sum_filter]
    have hfilt : (G.neighborFinset v₀).filter (fun w : V => G.degree w = ce.d + 1) =
        Finset.univ.filter (fun w : V => G.Adj v₀ w ∧ G.degree w = ce.d + 1) := by
      ext w
      simp [mem_neighborFinset]
    rw [hfilt, Finset.sum_const, ce.b_spec v₀ hv₀, nsmul_eq_mul]
  have htheta_v₀ : (G.adjMatrix ℚ *ᵥ f) v₀ = 0 := by
    rw [hf, Pi.smul_apply, smul_eq_mul, hfa v₀ hv₀, mul_zero]
  have hb_ne : (ce.b : ℚ) ≠ 0 := by
    have hb : 0 < ce.b := ce.b_pos
    exact_mod_cast (by omega : ce.b ≠ 0)
  have hC0 : C = 0 := by
    have hmul : (ce.b : ℚ) * C = 0 := hAG_v₀.symm.trans htheta_v₀
    exact (mul_eq_zero.mp hmul).resolve_left hb_ne
  ext x
  rw [Pi.zero_apply]
  rcases ce.degree_dichotomy x with hx | hx
  · exact hfa x hx
  · rw [hf_high x hx, hC0]

end Section7

end Papers.arxiv_2611_13728

end
