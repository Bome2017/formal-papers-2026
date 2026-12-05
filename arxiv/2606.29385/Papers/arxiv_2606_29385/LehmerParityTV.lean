module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Lóránt Nagy, Balázs Patkós,
   "Chain Covers in the Boolean Lattice", arXiv:2606.29385, https://arxiv.org/abs/2606.29385.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29385.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Harmonic.Bounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 (Part 1): Inverse Lehmer Code, Parity Vector, and Total Variation Bound

This module formalizes the inverse Lehmer code, parity vector, coordinate-permutation averaging
lemma, and total variation convergence needed for the upper bound of Theorem 1.5 in Section 3.2 of
Nagy and Patkós, *"Chain Covers in the Boolean Lattice"* (`arXiv:2606.29385`,
`chain_covers.tex:620-773`):

1. **Inverse Lehmer code (`chain_covers.tex:620-645`)**:
   - `invLehmerCode π x` ($L_x(\pi) = |\{y < x : y \text{ appears after } x \text{ in } \pi\}|$),
     `invLehmerCode_lt`, and the bijection
     `invLehmerEquiv n : Equiv.Perm (Fin n) ≃ ∀ x : Fin n, Fin (x.1 + 1)`.
   - `lehmerParityVec π : Fin n → Bool` ($P(\pi) \in Q_n$ for $\pi \in S_{n+1}$) and
     `lehmerParityFilter H`.
2. **Coordinate-permutation averaging (`chain_covers.tex:720-773`)**:
   - `hammingWeight`, `totalVariationDist` ($d_{\mathrm{TV}}$), `lehmerParityWeightPMF` ($\mu_m$),
     and `binomialHalfPMF` ($\nu_m$).
   - `exists_coordPerm_lehmerFilter_card_le`: for any $H \subseteq Q_m$, there exists
     $\sigma \in S_m$ such that
     $\#\mathcal{F}(\sigma(H)) / (m + 1)! \le \#H / 2^m + 2 \, d_{\mathrm{TV}}(\mu_m, \nu_m)$.
3. **Total variation convergence (`chain_covers.tex:703-728`)**:
   - `tendsto_totalVariationDist_lehmerParityWeight_zero`:
     $d_{\mathrm{TV}}(\mu_m, \nu_m) \to 0$ as $m \to \infty$, proved via a hybrid Bernoulli
     convolution bound and the central binomial estimate $\binom{2s}{s}^2 (s + 1) \le 16^s$.
-/

public section

open Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2606_29385

/-! ### 1. Inverse Lehmer code and bijection `invLehmerEquiv` -/

/-- The inverse Lehmer code coordinate (`chain_covers.tex:620-625`):
$L_x(\pi) = |\{y < x : y \text{ appears after } x \text{ in } \pi\}|$. -/
def invLehmerCode {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) : ℕ :=
  #(univ.filter fun y : Fin n ↦ y < x ∧ π.symm x < π.symm y)

lemma invLehmerCode_def {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    invLehmerCode π x = #(univ.filter fun y : Fin n ↦ y < x ∧ π.symm x < π.symm y) := by
  rfl

/-- Bound $0 \le L_x(\pi) \le x$ (`chain_covers.tex:629-630`). -/
theorem invLehmerCode_lt {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    invLehmerCode π x < x.1 + 1 := by
  rw [invLehmerCode_def, Nat.lt_succ_iff]
  have hsub : (univ.filter fun y : Fin n ↦ y < x ∧ π.symm x < π.symm y) ⊆
      univ.filter fun y : Fin n ↦ y.1 < x.1 := by
    intro y hy
    rw [mem_filter] at hy ⊢
    exact ⟨mem_univ _, hy.2.1⟩
  have hcard : #(univ.filter fun y : Fin n ↦ y.1 < x.1) = x.1 := by
    have hbij : #(univ.filter fun y : Fin n ↦ y.1 < x.1) = #(range x.1) := by
      refine card_bij (fun y _ ↦ y.1) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
      · exact mem_range.mpr (mem_filter.mp hy).2
      · rw [mem_range] at hm
        exact ⟨⟨m, lt_trans hm x.isLt⟩, mem_filter.mpr ⟨mem_univ _, hm⟩, rfl⟩
    rw [hbij, card_range]
  exact (card_le_card hsub).trans (le_of_eq hcard)

private lemma invLehmerCode_last {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    invLehmerCode π (Fin.last n) = n - (π.symm (Fin.last n)).1 := by
  rw [invLehmerCode_def]
  have hfilt : (univ.filter fun y : Fin (n + 1) ↦
      y < Fin.last n ∧ π.symm (Fin.last n) < π.symm y) =
      univ.filter fun y : Fin (n + 1) ↦ π.symm (Fin.last n) < π.symm y := by
    ext y
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro hlt
    have hne : y ≠ Fin.last n := by
      intro hy
      subst hy
      exact lt_irrefl _ hlt
    exact lt_of_le_of_ne (Fin.le_last y) hne
  rw [hfilt]
  have hbij : #(univ.filter fun y : Fin (n + 1) ↦ π.symm (Fin.last n) < π.symm y) =
      #(range (n - (π.symm (Fin.last n)).1)) := by
    refine card_bij
      (fun y _ ↦ (π.symm y).1 - ((π.symm (Fin.last n)).1 + 1))
      (fun y hy ↦ ?_)
      (fun y₁ hy₁ y₂ hy₂ h ↦ ?_)
      (fun m hm ↦ ?_)
    · rw [mem_filter] at hy
      rw [mem_range]
      have h1 : (π.symm (Fin.last n)).1 < (π.symm y).1 := hy.2
      have h2 := (π.symm y).isLt
      omega
    · rw [mem_filter] at hy₁ hy₂
      have h1 : (π.symm (Fin.last n)).1 < (π.symm y₁).1 := hy₁.2
      have h2 : (π.symm (Fin.last n)).1 < (π.symm y₂).1 := hy₂.2
      have heq : π.symm y₁ = π.symm y₂ := Fin.ext (by omega)
      exact π.symm.injective heq
    · rw [mem_range] at hm
      let i : Fin (n + 1) := ⟨(π.symm (Fin.last n)).1 + 1 + m, by omega⟩
      refine ⟨π i, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simp only [Equiv.symm_apply_apply]
        change (π.symm (Fin.last n)).1 < (π.symm (Fin.last n)).1 + 1 + m
        omega
      · simp only [Equiv.symm_apply_apply, i]
        omega
  rw [hbij, card_range]

private noncomputable def removeLastPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin n) := by
  let p := π.symm (Fin.last n)
  let f : Fin n → Fin n := fun i ↦
    ⟨(π (p.succAbove i)).1, by
      have hne : π (p.succAbove i) ≠ Fin.last n := by
        intro h
        have hi : p.succAbove i = p := π.injective (h.trans (Equiv.apply_symm_apply π _).symm)
        exact Fin.succAbove_ne p i hi
      have hlt := (π (p.succAbove i)).isLt
      have hne' : (π (p.succAbove i)).1 ≠ n := fun h ↦ hne (Fin.ext h)
      omega⟩
  have hfinj : Function.Injective f := by
    intro i₁ i₂ h
    have h1 : (π (p.succAbove i₁)).1 = (π (p.succAbove i₂)).1 := by
      simpa [f] using congrArg Fin.val h
    exact Fin.succAbove_right_injective (π.injective (Fin.ext h1))
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)

private lemma removeLastPerm_apply_castSucc {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    (removeLastPerm π i).castSucc = π ((π.symm (Fin.last n)).succAbove i) := by
  ext
  rfl

private lemma removeLastPerm_symm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (x : Fin n) :
    (π.symm (Fin.last n)).succAbove ((removeLastPerm π).symm x) = π.symm x.castSucc := by
  apply π.injective
  rw [Equiv.apply_symm_apply, ← removeLastPerm_apply_castSucc, Equiv.apply_symm_apply]

private lemma invLehmerCode_removeLastPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (x : Fin n) :
    invLehmerCode (removeLastPerm π) x = invLehmerCode π x.castSucc := by
  rw [invLehmerCode_def, invLehmerCode_def]
  refine card_bij (fun y _ ↦ y.castSucc) (fun y hy ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h) fun z hz ↦ ?_
  · rw [mem_filter] at hy ⊢
    refine ⟨mem_univ _, Fin.castSucc_lt_castSucc_iff.mpr hy.2.1, ?_⟩
    rw [← removeLastPerm_symm, ← removeLastPerm_symm]
    exact Fin.succAbove_lt_succAbove_iff.mpr hy.2.2
  · rw [mem_filter] at hz
    have hz_lt : z.1 < n := lt_trans hz.2.1 x.isLt
    let y : Fin n := ⟨z.1, hz_lt⟩
    have hyz : y.castSucc = z := Fin.ext rfl
    refine ⟨y, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, hyz⟩
    · exact Fin.castSucc_lt_castSucc_iff.mp (hyz.symm ▸ hz.2.1)
    · have hlt := hz.2.2
      rw [← hyz, ← removeLastPerm_symm, ← removeLastPerm_symm] at hlt
      exact Fin.succAbove_lt_succAbove_iff.mp hlt

private lemma invLehmerCode_injective :
    ∀ n : ℕ, Function.Injective fun π : Equiv.Perm (Fin n) ↦
      fun x : Fin n ↦ (⟨invLehmerCode π x, invLehmerCode_lt π x⟩ : Fin (x.1 + 1)) := by
  intro n
  induction n with
  | zero =>
    intro π₁ π₂ _
    exact Subsingleton.elim π₁ π₂
  | succ n ih =>
    intro π₁ π₂ h
    have hlast : invLehmerCode π₁ (Fin.last n) = invLehmerCode π₂ (Fin.last n) :=
      congrArg Fin.val (congrFun h (Fin.last n))
    rw [invLehmerCode_last, invLehmerCode_last] at hlast
    have hp : π₁.symm (Fin.last n) = π₂.symm (Fin.last n) := by
      ext
      have h1 := (π₁.symm (Fin.last n)).isLt
      have h2 := (π₂.symm (Fin.last n)).isLt
      omega
    have hrem : removeLastPerm π₁ = removeLastPerm π₂ := by
      apply ih
      funext x
      ext
      dsimp only
      rw [invLehmerCode_removeLastPerm, invLehmerCode_removeLastPerm]
      exact congrArg Fin.val (congrFun h x.castSucc)
    ext i
    by_cases hip : i = π₁.symm (Fin.last n)
    · rw [hip, Equiv.apply_symm_apply, hp, Equiv.apply_symm_apply]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hip
      have h1 := removeLastPerm_apply_castSucc π₁ j
      have h2 := removeLastPerm_apply_castSucc π₂ j
      rw [← hp, ← hrem] at h2
      rw [← h1, ← h2]

private lemma card_pi_fin_succ (n : ℕ) :
    Fintype.card (∀ x : Fin n, Fin (x.1 + 1)) = n.factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ, mul_comm]

/-- The bijection between $S_n$ and $\{0\} \times \cdots \times \{0, \ldots, n - 1\}$ given by the
inverse Lehmer code (`chain_covers.tex:632-639`). -/
noncomputable def invLehmerEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃ ∀ x : Fin n, Fin (x.1 + 1) :=
  Equiv.ofBijective
    (fun π x ↦ ⟨invLehmerCode π x, invLehmerCode_lt π x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨invLehmerCode_injective n, by rw [Fintype.card_perm, Fintype.card_fin, card_pi_fin_succ]⟩)

@[simp]
theorem invLehmerEquiv_apply_val {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    (invLehmerEquiv n π x).1 = invLehmerCode π x := by
  rfl

/-- The parity vector $P(\pi) = (L_2(\pi), \ldots, L_{n+1}(\pi)) \bmod 2 \in Q_n$
for $\pi \in S_{n+1}$ (`chain_covers.tex:640-645`). -/
def lehmerParityVec {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : Fin n → Bool :=
  fun i ↦ decide (invLehmerCode π i.succ % 2 = 1)

lemma lehmerParityVec_def {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    lehmerParityVec π = fun i ↦ decide (invLehmerCode π i.succ % 2 = 1) := by
  rfl

@[simp]
lemma lehmerParityVec_apply {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    lehmerParityVec π i = decide (invLehmerCode π i.succ % 2 = 1) := by
  rfl

/-- The family $\mathcal{F}(H) = \{\pi \in S_{n+1} : P(\pi) \in H\}$ associated to a vertex subset
$H \subseteq Q_n$ (`chain_covers.tex:696-700`). -/
def lehmerParityFilter {n : ℕ} (H : Finset (Fin n → Bool)) :
    Finset (Equiv.Perm (Fin (n + 1))) :=
  univ.filter fun π ↦ lehmerParityVec π ∈ H

lemma lehmerParityFilter_def {n : ℕ} (H : Finset (Fin n → Bool)) :
    lehmerParityFilter H = univ.filter fun π ↦ lehmerParityVec π ∈ H := by
  rfl

@[simp]
theorem mem_lehmerParityFilter_iff {n : ℕ} {H : Finset (Fin n → Bool)}
    {π : Equiv.Perm (Fin (n + 1))} :
    π ∈ lehmerParityFilter H ↔ lehmerParityVec π ∈ H := by
  simp [lehmerParityFilter]

/-! ### 2. Hamming weight, TV distance, and coordinate-permutation averaging -/

/-- The Hamming weight $|x| = |\{i \in [m] : x_i = \mathrm{true}\}|$ of a Boolean vector
`x : Fin m → Bool`. -/
def hammingWeight {m : ℕ} (x : Fin m → Bool) : ℕ :=
  #(univ.filter fun i : Fin m ↦ x i = true)

lemma hammingWeight_def {m : ℕ} (x : Fin m → Bool) :
    hammingWeight x = #(univ.filter fun i : Fin m ↦ x i = true) := by
  rfl

theorem hammingWeight_le {m : ℕ} (x : Fin m → Bool) : hammingWeight x ≤ m :=
  (card_filter_le _ _).trans (by simp)

theorem hammingWeight_comp_perm {m : ℕ} (x : Fin m → Bool) (σ : Equiv.Perm (Fin m)) :
    hammingWeight (x ∘ σ) = hammingWeight x := by
  rw [hammingWeight_def, hammingWeight_def]
  refine card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h) fun j hj ↦ ?_
  · rw [mem_filter] at hi ⊢
    exact ⟨mem_univ _, hi.2⟩
  · rw [mem_filter] at hj
    exact ⟨σ.symm j, mem_filter.mpr ⟨mem_univ _, by simpa using hj.2⟩, by simp⟩

/-- Total variation distance $d_{\mathrm{TV}}(\mu, \nu) = \frac{1}{2} \sum_j |\mu(j) - \nu(j)|$
on `Fin (m + 1)` (`chain_covers.tex:720-725`). -/
noncomputable def totalVariationDist {m : ℕ} (μ ν : Fin (m + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin (m + 1), |μ j - ν j|

lemma totalVariationDist_def {m : ℕ} (μ ν : Fin (m + 1) → ℝ) :
    totalVariationDist μ ν = (1 / 2 : ℝ) * ∑ j : Fin (m + 1), |μ j - ν j| := by
  rfl

theorem totalVariationDist_nonneg {m : ℕ} (μ ν : Fin (m + 1) → ℝ) :
    0 ≤ totalVariationDist μ ν := by
  rw [totalVariationDist_def]
  positivity

/-- The Hamming weight PMF $\mu_m(j) = \mathbb{P}_{\pi \in S_{m+1}}(|P(\pi)| = j)$
(`chain_covers.tex:716-725`). -/
noncomputable def lehmerParityWeightPMF (m : ℕ) (j : Fin (m + 1)) : ℝ :=
  (#(univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦
    hammingWeight (lehmerParityVec π) = j.1) : ℝ) / ((m + 1).factorial : ℝ)

lemma lehmerParityWeightPMF_def (m : ℕ) (j : Fin (m + 1)) :
    lehmerParityWeightPMF m j =
      (#(univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦
        hammingWeight (lehmerParityVec π) = j.1) : ℝ) / ((m + 1).factorial : ℝ) := by
  rfl

/-- The fair binomial PMF $\nu_m(j) = \binom{m}{j} / 2^m$ (`chain_covers.tex:719, 751`). -/
noncomputable def binomialHalfPMF (m : ℕ) (j : Fin (m + 1)) : ℝ :=
  ((m.choose j.1 : ℕ) : ℝ) / (2 : ℝ) ^ m

lemma binomialHalfPMF_def (m : ℕ) (j : Fin (m + 1)) :
    binomialHalfPMF m j = ((m.choose j.1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
  rfl

private lemma card_filter_eq_false {m : ℕ} (v : Fin m → Bool) :
    #(univ.filter fun i : Fin m ↦ v i = false) = m - hammingWeight v := by
  have hdisj : Disjoint (univ.filter fun i : Fin m ↦ v i = false)
      (univ.filter fun i : Fin m ↦ v i = true) :=
    disjoint_left.mpr fun i h1 h2 ↦ by rw [mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
  have hunion : (univ.filter fun i : Fin m ↦ v i = false) ∪
      (univ.filter fun i : Fin m ↦ v i = true) = univ := by
    ext i; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; cases v i <;> simp
  have hsum : #(univ.filter fun i : Fin m ↦ v i = false) + hammingWeight v = m := by
    rw [hammingWeight_def, ← card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      Fintype.card_fin]
  omega

private lemma card_perm_comp_eq {m : ℕ} (x v : Fin m → Bool)
    (hw : hammingWeight x = hammingWeight v) :
    #(univ.filter fun σ : Equiv.Perm (Fin m) ↦ x ∘ σ = v) =
      (hammingWeight v).factorial * (m - hammingWeight v).factorial := by
  let Vt := {i : Fin m // v i = true}
  let Vf := {i : Fin m // v i = false}
  let Xt := {i : Fin m // x i = true}
  let Xf := {i : Fin m // x i = false}
  have hcard_Vt : Fintype.card Vt = hammingWeight v := by
    rw [hammingWeight_def, Fintype.card_subtype]
  have hcard_Xt : Fintype.card Xt = hammingWeight x := by
    rw [hammingWeight_def, Fintype.card_subtype]
  have hcard_Vf : Fintype.card Vf = m - hammingWeight v := by
    rw [Fintype.card_subtype, card_filter_eq_false]
  have hcard_Xf : Fintype.card Xf = m - hammingWeight x := by
    rw [Fintype.card_subtype, card_filter_eq_false]
  let e : {σ : Equiv.Perm (Fin m) // x ∘ σ = v} ≃ (Vt ≃ Xt) × (Vf ≃ Xf) :=
    { toFun := fun ⟨σ, hσ⟩ ↦
        ({ toFun := fun ⟨i, hi⟩ ↦ ⟨σ i, by simpa [← hi] using congrFun hσ i⟩
           invFun := fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by
             have := congrFun hσ (σ.symm j); simpa [hj] using this.symm⟩
           left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (σ.symm_apply_apply i)
           right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (σ.apply_symm_apply j) },
         { toFun := fun ⟨i, hi⟩ ↦ ⟨σ i, by simpa [← hi] using congrFun hσ i⟩
           invFun := fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by
             have := congrFun hσ (σ.symm j); simpa [hj] using this.symm⟩
           left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (σ.symm_apply_apply i)
           right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (σ.apply_symm_apply j) })
      invFun := fun ⟨et, ef⟩ ↦
        ⟨{ toFun := fun i ↦ if hi : v i = true then (et ⟨i, hi⟩).1
              else (ef ⟨i, Bool.eq_false_iff.mpr hi⟩).1
           invFun := fun j ↦ if hj : x j = true then (et.symm ⟨j, hj⟩).1
              else (ef.symm ⟨j, Bool.eq_false_iff.mpr hj⟩).1
           left_inv := fun i ↦ by
             dsimp only
             by_cases hi : v i = true
             · have hxt : x (et ⟨i, hi⟩).1 = true := (et ⟨i, hi⟩).2
               rw [dite_eq_left hi, dite_eq_left hxt]
               exact congrArg Subtype.val (et.symm_apply_apply ⟨i, hi⟩)
             · have hxf : x (ef ⟨i, Bool.eq_false_iff.mpr hi⟩).1 = false :=
                 (ef ⟨i, Bool.eq_false_iff.mpr hi⟩).2
               have hnt : x (ef ⟨i, Bool.eq_false_iff.mpr hi⟩).1 ≠ true := by rw [hxf]; decide
               rw [dite_eq_right hi, dite_eq_right hnt]
               exact congrArg Subtype.val (ef.symm_apply_apply ⟨i, Bool.eq_false_iff.mpr hi⟩)
           right_inv := fun j ↦ by
             dsimp only
             by_cases hj : x j = true
             · have hvt : v (et.symm ⟨j, hj⟩).1 = true := (et.symm ⟨j, hj⟩).2
               rw [dite_eq_left hj, dite_eq_left hvt]
               exact congrArg Subtype.val (et.apply_symm_apply ⟨j, hj⟩)
             · have hvf : v (ef.symm ⟨j, Bool.eq_false_iff.mpr hj⟩).1 = false :=
                 (ef.symm ⟨j, Bool.eq_false_iff.mpr hj⟩).2
               have hnt : v (ef.symm ⟨j, Bool.eq_false_iff.mpr hj⟩).1 ≠ true := by rw [hvf]; decide
               rw [dite_eq_right hj, dite_eq_right hnt]
               exact congrArg Subtype.val (ef.apply_symm_apply ⟨j, Bool.eq_false_iff.mpr hj⟩) },
         funext fun i ↦ by
           dsimp only [Function.comp_apply, Equiv.coe_fn_mk]
           by_cases hi : v i = true
           · rw [dite_eq_left hi, hi]; exact (et ⟨i, hi⟩).2
           · have hf : v i = false := Bool.eq_false_iff.mpr hi
             rw [dite_eq_right hi]
             exact (ef ⟨i, hf⟩).2.trans hf.symm⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext <| Equiv.ext fun i ↦ by
        dsimp only [Equiv.coe_fn_mk]; split_ifs <;> rfl
      right_inv := fun ⟨et, ef⟩ ↦ Prod.ext
        (Equiv.ext fun ⟨i, hi⟩ ↦ Subtype.ext (by simp [hi]))
        (Equiv.ext fun ⟨i, hi⟩ ↦ Subtype.ext (by
          have hnt : v i ≠ true := by rw [hi]; decide
          simp [hnt])) }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod]
  have eT : Vt ≃ Xt := Fintype.equivOfCardEq (by rw [hcard_Vt, hcard_Xt, hw])
  have eF : Vf ≃ Xf := Fintype.equivOfCardEq (by rw [hcard_Vf, hcard_Xf, hw])
  have h1 : Fintype.card (Vt ≃ Xt) = (hammingWeight v).factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl Vt) eT.symm), Fintype.card_perm, hcard_Vt]
  have h2 : Fintype.card (Vf ≃ Xf) = (m - hammingWeight v).factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl Vf) eF.symm), Fintype.card_perm, hcard_Vf]
  rw [h1, h2]

private lemma card_hammingWeight_eq (m j : ℕ) :
    #(univ.filter fun x : Fin m → Bool ↦ hammingWeight x = j) = m.choose j := by
  have hbij : #(univ.filter fun x : Fin m → Bool ↦ hammingWeight x = j) =
      #((univ : Finset (Fin m)).powersetCard j) := by
    refine card_bij (fun x _ ↦ univ.filter fun i : Fin m ↦ x i = true)
      (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) (fun s hs ↦ ?_)
    · rw [mem_filter] at hx
      exact mem_powersetCard.mpr ⟨subset_univ _, hx.2⟩
    · funext i
      have hi : (i ∈ univ.filter fun k : Fin m ↦ x₁ k = true) ↔
          (i ∈ univ.filter fun k : Fin m ↦ x₂ k = true) := by rw [h]
      simp only [mem_filter, mem_univ, true_and] at hi
      cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> simp_all
    · rw [mem_powersetCard] at hs
      refine ⟨fun i ↦ decide (i ∈ s), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [hammingWeight_def]
        have heq : (univ.filter fun i : Fin m ↦ decide (i ∈ s) = true) = s := by
          ext i; simp
        rw [heq, hs.2]
      · ext i; simp
  rw [hbij, card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_perm_mem_image_eq {m : ℕ} (H : Finset (Fin m → Bool)) (v : Fin m → Bool) :
    #(univ.filter fun σ : Equiv.Perm (Fin m) ↦ v ∈ H.image (fun x ↦ x ∘ σ)) =
      #(H.filter fun x ↦ hammingWeight x = hammingWeight v) *
        ((hammingWeight v).factorial * (m - hammingWeight v).factorial) := by
  have hpart : (univ.filter fun σ : Equiv.Perm (Fin m) ↦ v ∈ H.image (fun x ↦ x ∘ σ)) =
      (H.filter fun x ↦ hammingWeight x = hammingWeight v).biUnion
        (fun x ↦ univ.filter fun σ : Equiv.Perm (Fin m) ↦ x ∘ σ = v) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_biUnion]
    constructor
    · rintro ⟨x, hxH, hxv⟩
      refine ⟨x, ⟨hxH, ?_⟩, hxv⟩
      rw [← hxv, hammingWeight_comp_perm]
    · rintro ⟨x, ⟨hxH, _⟩, hxv⟩
      exact ⟨x, hxH, hxv⟩
  rw [hpart, card_biUnion]
  · have hconst : ∀ x ∈ H.filter fun x ↦ hammingWeight x = hammingWeight v,
        #(univ.filter fun σ : Equiv.Perm (Fin m) ↦ x ∘ σ = v) =
          (hammingWeight v).factorial * (m - hammingWeight v).factorial := by
      intro x hx
      exact card_perm_comp_eq x v (mem_filter.mp hx).2
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
  · intro x₁ _ x₂ _ hne
    refine disjoint_left.mpr fun σ h1 h2 ↦ ?_
    rw [mem_filter] at h1 h2
    apply hne
    funext i
    have h12 := congrFun (h1.2.trans h2.2.symm) (σ.symm i)
    simpa using h12

/-- **Coordinate-permutation averaging lemma** (`chain_covers.tex:730-773`):
For any $H \subseteq Q_m$, there exists a coordinate permutation $\sigma \in S_m$ such that
$\#\mathcal{F}(H_\sigma) / (m + 1)! \le \#H / 2^m + 2 \, d_{\mathrm{TV}}(\mu_m, \nu_m)$. -/
theorem exists_coordPerm_lehmerFilter_card_le {m : ℕ} (H : Finset (Fin m → Bool)) :
    ∃ σ : Equiv.Perm (Fin m),
      (#(lehmerParityFilter (H.image fun x ↦ x ∘ σ)) : ℝ) / ((m + 1).factorial : ℝ) ≤
        (#H : ℝ) / (2 : ℝ) ^ m +
          2 * totalVariationDist (lehmerParityWeightPMF m) (binomialHalfPMF m) := by
  let α : Fin (m + 1) → ℝ := fun j ↦
    (#(H.filter fun x ↦ hammingWeight x = j.1) : ℝ) / ((m.choose j.1 : ℕ) : ℝ)
  have hα_nonneg : ∀ j : Fin (m + 1), 0 ≤ α j := fun j ↦ by positivity
  have hα_le_one : ∀ j : Fin (m + 1), α j ≤ 1 := fun j ↦ by
    have hpos : (0 : ℝ) < ((m.choose j.1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ j.isLt)
    rw [div_le_one hpos]
    have hsub : H.filter (fun x ↦ hammingWeight x = j.1) ⊆
        univ.filter (fun x ↦ hammingWeight x = j.1) :=
      filter_subset_filter _ (subset_univ H)
    have hcard := (card_le_card hsub).trans (le_of_eq (card_hammingWeight_eq m j.1))
    exact_mod_cast hcard
  have havg_eq :
      (∑ σ : Equiv.Perm (Fin m),
        (#(lehmerParityFilter (H.image fun x ↦ x ∘ σ)) : ℝ) / ((m + 1).factorial : ℝ)) /
          (m.factorial : ℝ) =
        ∑ j : Fin (m + 1), lehmerParityWeightPMF m j * α j := by
    have hm_pos : (m.factorial : ℝ) ≠ 0 := by positivity
    have hm1_pos : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
    have hswap :
        (∑ σ : Equiv.Perm (Fin m), #(lehmerParityFilter (H.image fun x ↦ x ∘ σ))) =
          ∑ π : Equiv.Perm (Fin (m + 1)),
            #(univ.filter fun σ : Equiv.Perm (Fin m) ↦
              lehmerParityVec π ∈ H.image fun x ↦ x ∘ σ) := by
      simp_rw [lehmerParityFilter_def, card_filter]
      exact sum_comm
    have hgroup :
        (∑ π : Equiv.Perm (Fin (m + 1)),
          #(univ.filter fun σ : Equiv.Perm (Fin m) ↦
            lehmerParityVec π ∈ H.image fun x ↦ x ∘ σ)) =
          ∑ j : Fin (m + 1),
            #(univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦
              hammingWeight (lehmerParityVec π) = j.1) *
              (#(H.filter fun x ↦ hammingWeight x = j.1) *
                (j.1.factorial * (m - j.1).factorial)) := by
      have hpart : (univ : Finset (Equiv.Perm (Fin (m + 1)))) =
          (univ : Finset (Fin (m + 1))).biUnion fun j ↦
            univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦
              hammingWeight (lehmerParityVec π) = j.1 := by
        ext π
        simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
        exact ⟨⟨hammingWeight (lehmerParityVec π),
          Nat.lt_succ_of_le (hammingWeight_le _)⟩, rfl⟩
      conv_lhs => rw [hpart]
      rw [sum_biUnion]
      · refine sum_congr rfl fun j _ ↦ ?_
        have hconst : ∀ π ∈ univ.filter (fun π : Equiv.Perm (Fin (m + 1)) ↦
            hammingWeight (lehmerParityVec π) = j.1),
            #(univ.filter fun σ : Equiv.Perm (Fin m) ↦
              lehmerParityVec π ∈ H.image fun x ↦ x ∘ σ) =
              #(H.filter fun x ↦ hammingWeight x = j.1) *
                (j.1.factorial * (m - j.1).factorial) := by
          intro π hπ
          rw [card_perm_mem_image_eq, (mem_filter.mp hπ).2]
        rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
      · intro j₁ _ j₂ _ hne
        refine disjoint_left.mpr fun π h1 h2 ↦ ?_
        rw [mem_filter] at h1 h2
        exact hne (Fin.ext (h1.2.symm.trans h2.2))
    rw [← sum_div, ← Nat.cast_sum, hswap, hgroup, Nat.cast_sum, div_div, sum_div]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [lehmerParityWeightPMF_def]
    dsimp only [α]
    have hch_ne : ((m.choose j.1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ j.isLt)).ne'
    have hfac_eq : ((m.choose j.1 : ℕ) : ℝ) *
        ((j.1.factorial : ℝ) * ((m - j.1).factorial : ℝ)) = (m.factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ j.isLt)
      rw [mul_assoc] at h
      exact_mod_cast h
    push_cast
    field_simp [hm_pos, hm1_pos, hch_ne]
    linear_combination ((#(univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦
        hammingWeight (lehmerParityVec π) = j.1) : ℝ) *
      (#(H.filter fun x ↦ hammingWeight x = j.1) : ℝ)) * hfac_eq
  have hH_eq :
      (#H : ℝ) / (2 : ℝ) ^ m = ∑ j : Fin (m + 1), binomialHalfPMF m j * α j := by
    have hpart : H = (univ : Finset (Fin (m + 1))).biUnion fun j ↦
        H.filter fun x ↦ hammingWeight x = j.1 := by
      ext x
      simp only [mem_biUnion, mem_univ, mem_filter, true_and]
      exact ⟨fun hx ↦ ⟨⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩, hx, rfl⟩,
        fun ⟨_, hx, _⟩ ↦ hx⟩
    have hcard : #H = ∑ j : Fin (m + 1), #(H.filter fun x ↦ hammingWeight x = j.1) := by
      conv_lhs => rw [hpart]
      rw [card_biUnion]
      intro j₁ _ j₂ _ hne
      refine disjoint_left.mpr fun x h1 h2 ↦ ?_
      rw [mem_filter] at h1 h2
      exact hne (Fin.ext (h1.2.symm.trans h2.2))
    rw [hcard, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [binomialHalfPMF_def]
    have hch_ne : ((m.choose j.1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ j.isLt)).ne'
    dsimp only [α]
    rw [div_mul_div_comm, mul_comm ((m.choose j.1 : ℕ) : ℝ), mul_div_mul_right _ _ hch_ne]
  have havg_le :
      (∑ σ : Equiv.Perm (Fin m),
        (#(lehmerParityFilter (H.image fun x ↦ x ∘ σ)) : ℝ) / ((m + 1).factorial : ℝ)) /
          (m.factorial : ℝ) ≤
        (#H : ℝ) / (2 : ℝ) ^ m +
          2 * totalVariationDist (lehmerParityWeightPMF m) (binomialHalfPMF m) := by
    rw [havg_eq, hH_eq, totalVariationDist_def]
    have hdiff :
        (∑ j : Fin (m + 1), lehmerParityWeightPMF m j * α j) -
          (∑ j : Fin (m + 1), binomialHalfPMF m j * α j) ≤
          ∑ j : Fin (m + 1), |lehmerParityWeightPMF m j - binomialHalfPMF m j| := by
      rw [← sum_sub_distrib]
      refine sum_le_sum fun j _ ↦ ?_
      rw [← sub_mul]
      calc
        (lehmerParityWeightPMF m j - binomialHalfPMF m j) * α j
            ≤ |lehmerParityWeightPMF m j - binomialHalfPMF m j| * α j :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (hα_nonneg j)
        _ ≤ |lehmerParityWeightPMF m j - binomialHalfPMF m j| * 1 :=
              mul_le_mul_of_nonneg_left (hα_le_one j) (abs_nonneg _)
        _ = |lehmerParityWeightPMF m j - binomialHalfPMF m j| := mul_one _
    linarith
  by_contra hcontra
  push Not at hcontra
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hsum_gt :
      ((#H : ℝ) / (2 : ℝ) ^ m +
        2 * totalVariationDist (lehmerParityWeightPMF m) (binomialHalfPMF m)) * (m.factorial : ℝ) <
      ∑ σ : Equiv.Perm (Fin m),
        (#(lehmerParityFilter (H.image fun x ↦ x ∘ σ)) : ℝ) / ((m + 1).factorial : ℝ) := by
    have hne : (univ : Finset (Equiv.Perm (Fin m))).Nonempty := ⟨1, mem_univ _⟩
    have hlt := sum_lt_sum_of_nonempty hne (fun σ _ ↦ hcontra σ)
    rw [sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      mul_comm] at hlt
    exact hlt
  have hlt_div := (lt_div_iff₀ hm_pos).mpr hsum_gt
  linarith

/-! ### 3. Hybrid Bernoulli convolution and total variation convergence -/

private def dirac0 (j : ℕ) : ℝ :=
  if j = 0 then 1 else 0

private def bernoulliConv (f : ℕ → ℝ) (p : ℝ) : ℕ → ℝ
  | 0 => (1 - p) * f 0
  | j + 1 => (1 - p) * f (j + 1) + p * f j

private def foldBernoulli : List ℝ → (ℕ → ℝ)
  | [] => dirac0
  | p :: ps => bernoulliConv (foldBernoulli ps) p

private def diff1 (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | j + 1 => f (j + 1) - f j

private lemma bernoulliConv_comm (f : ℕ → ℝ) (p q : ℝ) :
    bernoulliConv (bernoulliConv f p) q = bernoulliConv (bernoulliConv f q) p := by
  funext j
  cases j with
  | zero => simp [bernoulliConv]; ring
  | succ j =>
    cases j with
    | zero => simp [bernoulliConv]; ring
    | succ j => simp [bernoulliConv]; ring

private lemma foldBernoulli_perm {ps₁ ps₂ : List ℝ} (h : ps₁.Perm ps₂) :
    foldBernoulli ps₁ = foldBernoulli ps₂ := by
  induction h with
  | nil => rfl
  | cons p _ ih => simp [foldBernoulli, ih]
  | swap p q ps => exact bernoulliConv_comm (foldBernoulli ps) p q
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma foldBernoulli_eq_zero_of_gt :
    ∀ (ps : List ℝ) (j : ℕ), ps.length < j → foldBernoulli ps j = 0 := by
  intro ps
  induction ps with
  | nil =>
    intro j hj
    simp only [List.length_nil] at hj
    simp [foldBernoulli, dirac0, Nat.ne_of_gt hj]
  | cons p ps ih =>
    intro j hj
    cases j with
    | zero => simp at hj
    | succ j =>
      simp only [List.length_cons] at hj
      simp only [foldBernoulli, bernoulliConv]
      rw [ih (j + 1) (by omega), ih j (by omega)]
      ring

private lemma bernoulliConv_sub_bernoulliConv (f : ℕ → ℝ) (p q : ℝ) (j : ℕ) :
    bernoulliConv f p j - bernoulliConv f q j = (q - p) * diff1 f j := by
  cases j with
  | zero => simp [bernoulliConv, diff1]; ring
  | succ j => simp [bernoulliConv, diff1]; ring

private lemma diff1_bernoulliConv (f : ℕ → ℝ) (p : ℝ) (j : ℕ) :
    diff1 (bernoulliConv f p) j = bernoulliConv (diff1 f) p j := by
  cases j with
  | zero => simp [diff1, bernoulliConv]
  | succ j =>
    cases j with
    | zero => simp [diff1, bernoulliConv]; ring
    | succ j => simp [diff1, bernoulliConv]; ring

private lemma bernoulliConv_sub_fun (f g : ℕ → ℝ) (p : ℝ) (j : ℕ) :
    bernoulliConv f p j - bernoulliConv g p j = bernoulliConv (fun k ↦ f k - g k) p j := by
  cases j with
  | zero => simp [bernoulliConv]; ring
  | succ j => simp [bernoulliConv]; ring

private lemma l1_bernoulliConv_le (g : ℕ → ℝ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (N : ℕ) (hg : g (N + 1) = 0) :
    ∑ j ∈ range (N + 2), |bernoulliConv g p j| ≤ ∑ j ∈ range (N + 1), |g j| := by
  have h1p : 0 ≤ 1 - p := by linarith
  have hstep : ∑ j ∈ range (N + 2), |bernoulliConv g p j| ≤
      (1 - p) * (∑ j ∈ range (N + 2), |g j|) + p * (∑ j ∈ range (N + 1), |g j|) := by
    rw [sum_range_succ' (fun j ↦ |bernoulliConv g p j|) (N + 1),
      sum_range_succ' (fun j ↦ |g j|) (N + 1)]
    simp only [bernoulliConv, mul_add, mul_sum]
    have h0 : |(1 - p) * g 0| = (1 - p) * |g 0| := by
      rw [abs_mul, abs_of_nonneg h1p]
    have hsum : ∑ k ∈ range (N + 1), |(1 - p) * g (k + 1) + p * g k| ≤
        (∑ k ∈ range (N + 1), (1 - p) * |g (k + 1)|) + ∑ k ∈ range (N + 1), p * |g k| := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun k _ ↦ ?_
      calc
        |(1 - p) * g (k + 1) + p * g k|
            ≤ |(1 - p) * g (k + 1)| + |p * g k| := abs_add_le _ _
        _ = (1 - p) * |g (k + 1)| + p * |g k| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1p, abs_of_nonneg hp0]
    linarith
  have hN1 : ∑ j ∈ range (N + 2), |g j| = ∑ j ∈ range (N + 1), |g j| := by
    rw [sum_range_succ, hg, abs_zero, add_zero]
  rw [hN1] at hstep
  linarith

private lemma l1_diff1_foldBernoulli_append_le :
    ∀ (qs base : List ℝ), (∀ p ∈ qs, 0 ≤ p ∧ p ≤ 1) →
      ∑ j ∈ range (qs.length + base.length + 2), |diff1 (foldBernoulli (qs ++ base)) j| ≤
        ∑ j ∈ range (base.length + 2), |diff1 (foldBernoulli base) j| := by
  intro qs
  induction qs with
  | nil =>
    intro base _
    simp
  | cons p qs ih =>
    intro base hqs
    have hp := hqs p (List.mem_cons_self ..)
    have hqs' : ∀ q ∈ qs, 0 ≤ q ∧ q ≤ 1 := fun q hq ↦ hqs q (List.mem_cons_of_mem p hq)
    have hsupp : diff1 (foldBernoulli (qs ++ base)) (qs.length + base.length + 2) = 0 := by
      simp only [diff1]
      rw [foldBernoulli_eq_zero_of_gt (qs ++ base) (qs.length + base.length + 2) (by simp),
        foldBernoulli_eq_zero_of_gt (qs ++ base) (qs.length + base.length + 1) (by simp),
        sub_self]
    have hrew : (p :: qs).length + base.length + 2 = (qs.length + base.length + 1) + 2 := by
      simp; omega
    rw [hrew]
    have h1 : ∑ j ∈ range ((qs.length + base.length + 1) + 2),
        |diff1 (foldBernoulli ((p :: qs) ++ base)) j| ≤
        ∑ j ∈ range (qs.length + base.length + 2), |diff1 (foldBernoulli (qs ++ base)) j| := by
      have hcongr : ∀ j, |diff1 (foldBernoulli ((p :: qs) ++ base)) j| =
          |bernoulliConv (diff1 (foldBernoulli (qs ++ base))) p j| := fun j ↦ by
        rw [List.cons_append, foldBernoulli, diff1_bernoulliConv]
      simp_rw [hcongr]
      exact l1_bernoulliConv_le (diff1 (foldBernoulli (qs ++ base))) p hp.1 hp.2
        (qs.length + base.length + 1) hsupp
    exact h1.trans (ih base hqs')

private lemma hybrid_l1_bound :
    ∀ (ps base : List ℝ), (∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) →
      ∑ j ∈ range (ps.length + base.length + 1),
          |foldBernoulli (ps ++ base) j -
            foldBernoulli (List.replicate ps.length (1 / 2 : ℝ) ++ base) j| ≤
        (ps.map (fun p ↦ |(1 / 2 : ℝ) - p|)).sum *
          ∑ j ∈ range (base.length + 2), |diff1 (foldBernoulli base) j| := by
  intro ps
  induction ps with
  | nil => intro base _; simp
  | cons p ps ih =>
    intro base hps
    have hp := hps p (List.mem_cons_self ..)
    have hps' : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 := fun q hq ↦ hps q (List.mem_cons_of_mem p hq)
    let f := foldBernoulli (ps ++ base)
    let g := foldBernoulli (List.replicate ps.length (1 / 2 : ℝ) ++ base)
    have htri :
        ∑ j ∈ range ((p :: ps).length + base.length + 1),
          |foldBernoulli ((p :: ps) ++ base) j -
            foldBernoulli (List.replicate (p :: ps).length (1 / 2 : ℝ) ++ base) j| ≤
        (∑ j ∈ range ((p :: ps).length + base.length + 1),
          |bernoulliConv f p j - bernoulliConv f (1 / 2 : ℝ) j|) +
        (∑ j ∈ range ((p :: ps).length + base.length + 1),
          |bernoulliConv f (1 / 2 : ℝ) j - bernoulliConv g (1 / 2 : ℝ) j|) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun j _ ↦ ?_
      change |bernoulliConv f p j - bernoulliConv g (1 / 2 : ℝ) j| ≤ _
      exact abs_sub_le (bernoulliConv f p j) (bernoulliConv f (1 / 2 : ℝ) j)
        (bernoulliConv g (1 / 2 : ℝ) j)
    have hlen : (p :: ps).length + base.length + 1 = ps.length + base.length + 2 := by
      simp; omega
    have hterm1 :
        ∑ j ∈ range ((p :: ps).length + base.length + 1),
          |bernoulliConv f p j - bernoulliConv f (1 / 2 : ℝ) j| ≤
        |(1 / 2 : ℝ) - p| * ∑ j ∈ range (base.length + 2), |diff1 (foldBernoulli base) j| := by
      rw [hlen]
      have hcongr : ∀ j, |bernoulliConv f p j - bernoulliConv f (1 / 2 : ℝ) j| =
          |(1 / 2 : ℝ) - p| * |diff1 f j| := fun j ↦ by
        rw [bernoulliConv_sub_bernoulliConv, abs_mul]
      simp_rw [hcongr, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (l1_diff1_foldBernoulli_append_le ps base hps') (abs_nonneg _)
    have hterm2 :
        ∑ j ∈ range ((p :: ps).length + base.length + 1),
          |bernoulliConv f (1 / 2 : ℝ) j - bernoulliConv g (1 / 2 : ℝ) j| ≤
        (ps.map (fun q ↦ |(1 / 2 : ℝ) - q|)).sum *
          ∑ j ∈ range (base.length + 2), |diff1 (foldBernoulli base) j| := by
      rw [hlen]
      have hcongr : ∀ j, |bernoulliConv f (1 / 2 : ℝ) j - bernoulliConv g (1 / 2 : ℝ) j| =
          |bernoulliConv (fun k ↦ f k - g k) (1 / 2 : ℝ) j| := fun j ↦ by
        rw [bernoulliConv_sub_fun]
      simp_rw [hcongr]
      have hsupp : f (ps.length + base.length + 1) - g (ps.length + base.length + 1) = 0 := by
        dsimp only [f, g]
        rw [foldBernoulli_eq_zero_of_gt (ps ++ base) _ (by simp),
          foldBernoulli_eq_zero_of_gt (List.replicate ps.length (1 / 2 : ℝ) ++ base) _ (by simp),
          sub_self]
      have hle := l1_bernoulliConv_le (fun k ↦ f k - g k) (1 / 2 : ℝ)
        (by norm_num) (by norm_num) (ps.length + base.length) hsupp
      exact hle.trans (ih base hps')
    have hsum_map : ((p :: ps).map (fun q ↦ |(1 / 2 : ℝ) - q|)).sum =
        |(1 / 2 : ℝ) - p| + (ps.map (fun q ↦ |(1 / 2 : ℝ) - q|)).sum := rfl
    rw [hsum_map, add_mul]
    linarith

private lemma foldBernoulli_replicate_half :
    ∀ (k j : ℕ), foldBernoulli (List.replicate k (1 / 2 : ℝ)) j =
      ((k.choose j : ℕ) : ℝ) / (2 : ℝ) ^ k := by
  intro k
  induction k with
  | zero => intro j; cases j <;> simp [foldBernoulli, dirac0]
  | succ k ih =>
    intro j
    rw [List.replicate_succ, foldBernoulli]
    cases j with
    | zero =>
      simp only [bernoulliConv, ih 0, Nat.choose_zero_right, Nat.cast_one, pow_succ]; ring
    | succ j =>
      simp only [bernoulliConv, ih (j + 1), ih j, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

private lemma choose_le_choose_succ_of_le_half {k j : ℕ} (hj : j + 1 ≤ k / 2) :
    k.choose j ≤ k.choose (j + 1) := by
  have hrec : k.choose (j + 1) * (j + 1) = k.choose j * (k - j) := by
    have h3 := Nat.choose_succ_right_eq k j; linarith
  have hmul : k.choose j * (j + 1) ≤ k.choose (j + 1) * (j + 1) := by
    rw [hrec]; exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)

private lemma choose_succ_le_choose_of_half_le {k j : ℕ} (hj : k / 2 ≤ j) :
    k.choose (j + 1) ≤ k.choose j := by
  have hrec : k.choose (j + 1) * (j + 1) = k.choose j * (k - j) := by
    have h := Nat.choose_succ_right_eq k j; linarith
  have hmul : k.choose (j + 1) * (j + 1) ≤ k.choose j * (j + 1) := by
    rw [hrec]; exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)

private lemma l1_diff1_binomial_half (k : ℕ) :
    ∑ j ∈ range (k + 2), |diff1 (foldBernoulli (List.replicate k (1 / 2 : ℝ))) j| =
      2 * (((k.choose (k / 2) : ℕ) : ℝ) / (2 : ℝ) ^ k) := by
  set f := foldBernoulli (List.replicate k (1 / 2 : ℝ))
  have hf : ∀ j, f j = ((k.choose j : ℕ) : ℝ) / (2 : ℝ) ^ k := foldBernoulli_replicate_half k
  have hsplit : ∑ j ∈ range (k + 2), |diff1 f j| =
      (∑ j ∈ range (k / 2 + 1), |diff1 f j|) +
        ∑ j ∈ Ico (k / 2 + 1) (k + 2), |diff1 f j| := by
    rw [← sum_range_add_sum_Ico _ (show k / 2 + 1 ≤ k + 2 by omega)]
  have hleft : ∑ j ∈ range (k / 2 + 1), |diff1 f j| = f (k / 2) := by
    have hnonneg : ∀ j ∈ range (k / 2 + 1), |diff1 f j| = diff1 f j := by
      intro j hj
      rw [mem_range] at hj
      apply abs_of_nonneg
      cases j with
      | zero => simp only [diff1, hf]; positivity
      | succ j =>
        simp only [diff1, hf, sub_nonneg]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast choose_le_choose_succ_of_le_half (by omega)
    rw [sum_congr rfl hnonneg]
    have htelesc : ∀ m, ∑ j ∈ range (m + 1), diff1 f j = f m := by
      intro m; induction m with
      | zero => simp [diff1]
      | succ m ih => rw [sum_range_succ, ih]; simp only [diff1]; ring
    exact htelesc (k / 2)
  have hright : ∑ j ∈ Ico (k / 2 + 1) (k + 2), |diff1 f j| = f (k / 2) := by
    have hnonpos : ∀ j ∈ Ico (k / 2 + 1) (k + 2), |diff1 f j| = -diff1 f j := by
      intro j hj
      rw [mem_Ico] at hj
      apply abs_of_nonpos
      cases j with
      | zero => omega
      | succ j =>
        simp only [diff1, hf, sub_nonpos]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast choose_succ_le_choose_of_half_le (by omega)
    rw [sum_congr rfl hnonpos, sum_neg_distrib]
    have htelesc : ∀ a b, a ≤ b → ∑ j ∈ Ico (a + 1) (b + 1), diff1 f j = f b - f a := by
      intro a b hab
      induction b with
      | zero =>
        have ha : a = 0 := by omega
        rw [ha]; simp
      | succ b ih =>
        by_cases hlt : a ≤ b
        · rw [sum_Ico_succ_top (by omega), ih hlt]; simp only [diff1]; ring
        · have hab' : a = b + 1 := by omega
          rw [hab']; simp
    rw [htelesc (k / 2) (k + 1) (by omega), hf, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
    simp [hf]
  rw [hsplit, hleft, hright, hf]; ring

private lemma central_binom_sq_mul_le (s : ℕ) :
    ((2 * s).choose s) ^ 2 * (s + 1) ≤ 16 ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep : (2 * (s + 1)).choose (s + 1) * (s + 1) = 2 * (2 * s + 1) * (2 * s).choose s := by
      have h1 : (2 * s + 2).choose (s + 1) * (s + 1) = (2 * s + 1).choose s * (2 * s + 2) := by
        have h := Nat.add_one_mul_choose_eq (2 * s + 1) s; linarith
      have h2 : (2 * s + 1).choose s * (s + 1) = (2 * s).choose s * (2 * s + 1) := by
        have hsym : (2 * s + 1).choose (s + 1) = (2 * s + 1).choose s := by
          have := Nat.choose_symm (show s ≤ 2 * s + 1 by omega)
          simpa [show 2 * s + 1 - s = s + 1 by omega] using this
        have h3 : (2 * s + 1).choose (s + 1) * (s + 1) = (2 * s).choose s * (2 * s + 1) := by
          have := Nat.add_one_mul_choose_eq (2 * s) s; linarith
        rwa [hsym] at h3
      have h3 : (2 * (s + 1)).choose (s + 1) * (s + 1) * (s + 1) =
          2 * (2 * s + 1) * (2 * s).choose s * (s + 1) := by
        rw [show 2 * (s + 1) = 2 * s + 2 by omega]
        calc
          (2 * s + 2).choose (s + 1) * (s + 1) * (s + 1)
              = (2 * s + 1).choose s * (2 * s + 2) * (s + 1) := by rw [h1]
          _ = (2 * s + 1).choose s * (s + 1) * (2 * s + 2) := by ring
          _ = (2 * s).choose s * (2 * s + 1) * (2 * s + 2) := by rw [h2]
          _ = 2 * (2 * s + 1) * (2 * s).choose s * (s + 1) := by ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos s) h3
    have hpoly : 4 * (2 * s + 1) ^ 2 * (s + 2) ≤ 16 * (s + 1) ^ 2 * (s + 1) := by nlinarith
    have hmul : ((2 * (s + 1)).choose (s + 1)) ^ 2 * (s + 2) * (s + 1) ^ 2 ≤
        16 ^ (s + 1) * (s + 1) ^ 2 := by
      calc
        ((2 * (s + 1)).choose (s + 1)) ^ 2 * (s + 2) * (s + 1) ^ 2
            = ((2 * (s + 1)).choose (s + 1) * (s + 1)) ^ 2 * (s + 2) := by ring
        _ = (2 * (2 * s + 1) * (2 * s).choose s) ^ 2 * (s + 2) := by rw [hstep]
        _ = (4 * (2 * s + 1) ^ 2 * (s + 2)) * ((2 * s).choose s) ^ 2 := by ring
        _ ≤ (16 * (s + 1) ^ 2 * (s + 1)) * ((2 * s).choose s) ^ 2 := Nat.mul_le_mul_right _ hpoly
        _ = 16 * (s + 1) ^ 2 * (((2 * s).choose s) ^ 2 * (s + 1)) := by ring
        _ ≤ 16 * (s + 1) ^ 2 * 16 ^ s := Nat.mul_le_mul_left _ ih
        _ = 16 ^ (s + 1) * (s + 1) ^ 2 := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)

private lemma central_binom_div_two_pow_le (k : ℕ) :
    ((k.choose (k / 2) : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ 1 / Real.sqrt ((k / 2 + 1 : ℕ) : ℝ) := by
  have hsq : (((k.choose (k / 2) : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ 2 ≤
      (1 / Real.sqrt ((k / 2 + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hpos1 : (0 : ℝ) < ((2 : ℝ) ^ k) ^ 2 := by positivity
    have hpos2 : (0 : ℝ) < ((k / 2 + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hpos1 hpos2, one_mul]
    rcases Nat.even_or_odd' k with ⟨s, rfl | rfl⟩
    · rw [show 2 * s / 2 = s by omega]
      have hcast : (((2 * s).choose s : ℕ) : ℝ) ^ 2 * ((s + 1 : ℕ) : ℝ) ≤ (16 : ℝ) ^ s := by
        exact_mod_cast central_binom_sq_mul_le s
      have hpow : ((2 : ℝ) ^ (2 * s)) ^ 2 = (16 : ℝ) ^ s := by
        rw [← pow_mul, show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]; congr 1; ring
      rwa [hpow]
    · rw [show (2 * s + 1) / 2 = s by omega]
      have h2 : 2 * (2 * s + 1).choose s = (2 * (s + 1)).choose (s + 1) := by
        have hsym : (2 * s + 1).choose (s + 1) = (2 * s + 1).choose s := by
          have := Nat.choose_symm (show s ≤ 2 * s + 1 by omega)
          simpa [show 2 * s + 1 - s = s + 1 by omega] using this
        have hrec := Nat.choose_succ_succ (2 * s + 1) s
        rw [show 2 * (s + 1) = 2 * s + 2 by omega, hrec, hsym]; omega
      have hnat : ((2 * s + 1).choose s) ^ 2 * (s + 1) * 4 ≤ 16 ^ (s + 1) := by
        calc
          ((2 * s + 1).choose s) ^ 2 * (s + 1) * 4
              = (2 * (2 * s + 1).choose s) ^ 2 * (s + 1) := by ring
          _ = ((2 * (s + 1)).choose (s + 1)) ^ 2 * (s + 1) := by rw [h2]
          _ ≤ ((2 * (s + 1)).choose (s + 1)) ^ 2 * (s + 2) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ 16 ^ (s + 1) := central_binom_sq_mul_le (s + 1)
      have hcast : (((2 * s + 1).choose s : ℕ) : ℝ) ^ 2 * ((s + 1 : ℕ) : ℝ) * 4 ≤
          (16 : ℝ) ^ (s + 1) := by exact_mod_cast hnat
      have hpow : ((2 : ℝ) ^ (2 * s + 1)) ^ 2 * 4 = (16 : ℝ) ^ (s + 1) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
          ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      nlinarith
  have hlhs : 0 ≤ ((k.choose (k / 2) : ℕ) : ℝ) / (2 : ℝ) ^ k := by positivity
  have hrhs : 0 ≤ 1 / Real.sqrt ((k / 2 + 1 : ℕ) : ℝ) := by positivity
  nlinarith [sq_nonneg (((k.choose (k / 2) : ℕ) : ℝ) / (2 : ℝ) ^ k -
    1 / Real.sqrt ((k / 2 + 1 : ℕ) : ℝ))]

private lemma card_fin_odd (k : ℕ) :
    #(univ.filter fun v : Fin k ↦ v.1 % 2 = 1) = k / 2 := by
  have hbij : #(univ.filter fun v : Fin k ↦ v.1 % 2 = 1) = #(range (k / 2)) := by
    refine card_bij (fun v _ ↦ v.1 / 2) (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ h ↦ ?_) fun r hr ↦ ?_
    · rw [mem_filter] at hv; rw [mem_range]; have hlt := v.isLt; omega
    · rw [mem_filter] at hv₁ hv₂; exact Fin.ext (by omega)
    · rw [mem_range] at hr
      refine ⟨⟨2 * r + 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simp
      · simp; omega
  rw [hbij, card_range]

private lemma card_fin_even (k : ℕ) :
    #(univ.filter fun v : Fin k ↦ v.1 % 2 = 0) = k - k / 2 := by
  have hdisj : Disjoint (univ.filter fun v : Fin k ↦ v.1 % 2 = 0)
      (univ.filter fun v : Fin k ↦ v.1 % 2 = 1) :=
    disjoint_left.mpr fun v h1 h2 ↦ by rw [mem_filter] at h1 h2; omega
  have hunion : (univ.filter fun v : Fin k ↦ v.1 % 2 = 0) ∪
      (univ.filter fun v : Fin k ↦ v.1 % 2 = 1) = univ := by
    ext v; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
  have hsum : #(univ.filter fun v : Fin k ↦ v.1 % 2 = 0) +
      #(univ.filter fun v : Fin k ↦ v.1 % 2 = 1) = k := by
    rw [← card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rw [card_fin_odd] at hsum; omega

private noncomputable def lehmerProb (i : ℕ) : ℝ :=
  (((i + 2) / 2 : ℕ) : ℝ) / ((i + 2 : ℕ) : ℝ)

private lemma lehmerProb_bounds (i : ℕ) : 0 ≤ lehmerProb i ∧ lehmerProb i ≤ 1 := by
  refine ⟨by rw [lehmerProb]; positivity, ?_⟩
  rw [lehmerProb, div_le_one (by positivity)]
  exact_mod_cast Nat.div_le_self (i + 2) 2

private lemma lehmerProb_even {i : ℕ} (hi : i % 2 = 0) : lehmerProb i = 1 / 2 := by
  rw [lehmerProb]
  have h2 : 2 * ((i + 2) / 2) = i + 2 := by omega
  have hcast : (2 : ℝ) * (((i + 2) / 2 : ℕ) : ℝ) = ((i + 2 : ℕ) : ℝ) := by exact_mod_cast h2
  have hne : ((i + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]
  linarith

private lemma lehmerProb_odd_dist {i : ℕ} (hi : i % 2 = 1) :
    |(1 / 2 : ℝ) - lehmerProb i| = 1 / (2 * ((i + 2 : ℕ) : ℝ)) := by
  rw [lehmerProb]
  have h2 : 2 * ((i + 2) / 2) + 1 = i + 2 := by omega
  have hcast : (2 : ℝ) * (((i + 2) / 2 : ℕ) : ℝ) + 1 = ((i + 2 : ℕ) : ℝ) := by exact_mod_cast h2
  have hne : ((i + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have heq : (1 / 2 : ℝ) - (((i + 2) / 2 : ℕ) : ℝ) / ((i + 2 : ℕ) : ℝ) =
      1 / (2 * ((i + 2 : ℕ) : ℝ)) := by
    field_simp [hne]
    linarith
  rw [heq, abs_of_pos (by positivity)]

private lemma lehmerCode_weight_eq_foldBernoulli :
    ∀ (m j : ℕ),
      (#(univ.filter fun c : (∀ i : Fin m, Fin (i.1 + 2)) ↦
          #(univ.filter fun i : Fin m ↦ (c i).1 % 2 = 1) = j) : ℝ) /
        (∏ i : Fin m, ((i.1 + 2 : ℕ) : ℝ)) =
      foldBernoulli ((List.range m).map lehmerProb) j := by
  intro m
  induction m with
  | zero =>
    intro j
    cases j with
    | zero =>
      have hfilt : (univ.filter fun c : (∀ i : Fin 0, Fin (i.1 + 2)) ↦
          #(univ.filter fun i : Fin 0 ↦ (c i).1 % 2 = 1) = 0) = univ := by
        ext c
        simp
      rw [hfilt, Finset.card_univ, Fintype.card_pi]
      simp [foldBernoulli, dirac0]
    | succ j =>
      have hfilt : (univ.filter fun c : (∀ i : Fin 0, Fin (i.1 + 2)) ↦
          #(univ.filter fun i : Fin 0 ↦ (c i).1 % 2 = 1) = j + 1) = ∅ := by
        ext c
        simp
      rw [hfilt]
      simp [foldBernoulli, dirac0]
  | succ m ih =>
    intro j
    have hperm : ((List.range (m + 1)).map lehmerProb).Perm
        (lehmerProb m :: (List.range m).map lehmerProb) := by
      rw [List.range_succ, List.map_append, List.map_singleton]
      exact List.perm_append_singleton _ _
    rw [foldBernoulli_perm hperm, foldBernoulli]
    let splitEquiv : (∀ i : Fin (m + 1), Fin (i.1 + 2)) ≃
        (∀ i : Fin m, Fin (i.1 + 2)) × Fin (m + 2) :=
      { toFun := fun c ↦ (fun i ↦ c i.castSucc, c (Fin.last m))
        invFun := fun p i ↦ Fin.lastCases p.2 (fun k ↦ p.1 k) i
        left_inv := fun c ↦ funext fun i ↦ by
          refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
        right_inv := fun ⟨c₀, v⟩ ↦ Prod.ext (funext fun k ↦ by simp) (by simp) }
    have hwt : ∀ (c₀ : ∀ i : Fin m, Fin (i.1 + 2)) (v : Fin (m + 2)),
        #(univ.filter fun i : Fin (m + 1) ↦ (splitEquiv.symm (c₀, v) i).1 % 2 = 1) =
          #(univ.filter fun i : Fin m ↦ (c₀ i).1 % 2 = 1) +
            if v.1 % 2 = 1 then 1 else 0 := by
      intro c₀ v
      simp_rw [card_filter, Fin.sum_univ_castSucc]
      have hcongr : (∑ i : Fin m, if (splitEquiv.symm (c₀, v) i.castSucc).1 % 2 = 1 then 1 else 0) =
          ∑ i : Fin m, if (c₀ i).1 % 2 = 1 then 1 else 0 :=
        sum_congr rfl fun i _ ↦ by simp [splitEquiv]
      have hlast : splitEquiv.symm (c₀, v) (Fin.last m) = v := by simp [splitEquiv]
      rw [hcongr, hlast]
    have hcard_eq :
        #(univ.filter fun c : (∀ i : Fin (m + 1), Fin (i.1 + 2)) ↦
          #(univ.filter fun i : Fin (m + 1) ↦ (c i).1 % 2 = 1) = j) =
        #(univ.filter fun p : (∀ i : Fin m, Fin (i.1 + 2)) × Fin (m + 2) ↦
          #(univ.filter fun i : Fin m ↦ (p.1 i).1 % 2 = 1) +
            (if p.2.1 % 2 = 1 then 1 else 0) = j) := by
      refine card_bij (fun c _ ↦ splitEquiv c) (fun c hc ↦ ?_)
        (fun _ _ _ _ h ↦ splitEquiv.injective h) fun p hp ↦ ?_
      · rw [mem_filter] at hc ⊢
        refine ⟨mem_univ _, ?_⟩
        rw [← hwt, splitEquiv.symm_apply_apply]
        exact hc.2
      · rw [mem_filter] at hp
        refine ⟨splitEquiv.symm p, mem_filter.mpr ⟨mem_univ _, ?_⟩, splitEquiv.apply_symm_apply p⟩
        rw [hwt]
        exact hp.2
    have hprod : ∏ i : Fin (m + 1), ((i.1 + 2 : ℕ) : ℝ) =
        (∏ i : Fin m, ((i.1 + 2 : ℕ) : ℝ)) * ((m + 2 : ℕ) : ℝ) := by
      rw [Fin.prod_univ_castSucc]; rfl
    have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h1mp : (1 : ℝ) - lehmerProb m = ((m + 2 - (m + 2) / 2 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by
      rw [lehmerProb, Nat.cast_sub (Nat.div_le_self _ _)]
      field_simp [hm2_ne]
    rw [hcard_eq, hprod]
    cases j with
    | zero =>
      have hfilt0 :
          (univ.filter fun p : (∀ i : Fin m, Fin (i.1 + 2)) × Fin (m + 2) ↦
            #(univ.filter fun i : Fin m ↦ (p.1 i).1 % 2 = 1) +
              (if p.2.1 % 2 = 1 then 1 else 0) = 0) =
          (univ.filter fun c₀ : (∀ i : Fin m, Fin (i.1 + 2)) ↦
            #(univ.filter fun i : Fin m ↦ (c₀ i).1 % 2 = 1) = 0) ×ˢ
          (univ.filter fun v : Fin (m + 2) ↦ v.1 % 2 = 0) := by
        ext ⟨c₀, v⟩
        simp only [mem_filter, mem_univ, true_and, mem_product]
        have hmod := Nat.mod_two_eq_zero_or_one v.1
        by_cases hv : v.1 % 2 = 1
        · simp only [hv, ↓reduceIte]; constructor <;> intro h <;> omega
        · have hv0 : v.1 % 2 = 0 := by omega
          simp [hv0]
      rw [hfilt0, card_product, card_fin_even, Nat.cast_mul, mul_div_mul_comm, ih 0,
        bernoulliConv, h1mp, mul_comm]
    | succ j =>
      let A := (univ.filter fun c₀ : (∀ i : Fin m, Fin (i.1 + 2)) ↦
          #(univ.filter fun i : Fin m ↦ (c₀ i).1 % 2 = 1) = j + 1) ×ˢ
        (univ.filter fun v : Fin (m + 2) ↦ v.1 % 2 = 0)
      let B := (univ.filter fun c₀ : (∀ i : Fin m, Fin (i.1 + 2)) ↦
          #(univ.filter fun i : Fin m ↦ (c₀ i).1 % 2 = 1) = j) ×ˢ
        (univ.filter fun v : Fin (m + 2) ↦ v.1 % 2 = 1)
      have hdisj : Disjoint A B :=
        disjoint_left.mpr fun ⟨c₀, v⟩ h1 h2 ↦ by
          simp only [A, B, mem_product, mem_filter] at h1 h2; omega
      have hunion :
          (univ.filter fun p : (∀ i : Fin m, Fin (i.1 + 2)) × Fin (m + 2) ↦
            #(univ.filter fun i : Fin m ↦ (p.1 i).1 % 2 = 1) +
              (if p.2.1 % 2 = 1 then 1 else 0) = j + 1) = A ∪ B := by
        ext ⟨c₀, v⟩
        simp only [A, B, mem_union, mem_product, mem_filter, mem_univ, true_and]
        have hmod := Nat.mod_two_eq_zero_or_one v.1
        split_ifs with hv <;> omega
      rw [hunion, card_union_of_disjoint hdisj, card_product, card_product, card_fin_even,
        card_fin_odd, Nat.cast_add, add_div, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_comm, mul_div_mul_comm, ih (j + 1), ih j, bernoulliConv, h1mp, lehmerProb]
      ring

private lemma lehmerParityWeightPMF_eq_foldBernoulli (m : ℕ) (j : Fin (m + 1)) :
    lehmerParityWeightPMF m j = foldBernoulli ((List.range m).map lehmerProb) j.1 := by
  rw [lehmerParityWeightPMF_def, ← lehmerCode_weight_eq_foldBernoulli m j.1]
  have hprod : ∏ i : Fin m, ((i.1 + 2 : ℕ) : ℝ) = ((m + 1).factorial : ℝ) := by
    have hnat : ∀ k : ℕ, ∏ i : Fin k, (i.1 + 2) = (k + 1).factorial := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih, Nat.factorial_succ (k + 1), mul_comm]
    exact_mod_cast hnat m
  rw [hprod]
  congr 1
  have hcard :
      #(univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦
        hammingWeight (lehmerParityVec π) = j.1) =
      #(univ.filter fun c : (∀ i : Fin m, Fin (i.1 + 2)) ↦
        #(univ.filter fun i : Fin m ↦ (c i).1 % 2 = 1) = j.1) := by
    let dropZero : (∀ x : Fin (m + 1), Fin (x.1 + 1)) ≃ (∀ i : Fin m, Fin (i.1 + 2)) :=
      { toFun := fun c i ↦ c i.succ
        invFun := fun c x ↦ Fin.cases ⟨0, Nat.zero_lt_one⟩ (fun i ↦ c i) x
        left_inv := fun c ↦ funext fun x ↦ by
          refine Fin.cases ?_ (fun i ↦ ?_) x
          · exact Fin.ext (by have h := (c 0).isLt; simp at h ⊢; omega)
          · exact Fin.cases_succ i
        right_inv := fun c ↦ funext fun i ↦ Fin.cases_succ i }
    let e := (invLehmerEquiv (m + 1)).trans dropZero
    refine card_bij (fun π _ ↦ e π) (fun π hπ ↦ ?_) (fun _ _ _ _ h ↦ e.injective h) fun c hc ↦ ?_
    · rw [mem_filter] at hπ ⊢
      refine ⟨mem_univ _, ?_⟩
      simpa [e, dropZero, hammingWeight_def, lehmerParityVec_def] using hπ.2
    · rw [mem_filter] at hc
      refine ⟨e.symm c, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.apply_symm_apply c⟩
      have hval : ∀ i : Fin m, invLehmerCode (e.symm c) i.succ = (c i).1 := fun i ↦ by
        have h1 : e (e.symm c) i = c i := congrFun (e.apply_symm_apply c) i
        have h2 : (invLehmerEquiv (m + 1) (e.symm c) i.succ).1 = (c i).1 := congrArg Fin.val h1
        exact h2
      simp only [hammingWeight_def, lehmerParityVec_def, decide_eq_true_eq, hval]
      exact hc.2
  exact_mod_cast hcard

private lemma list_perm_filter_append {α : Type*} (p : α → Bool) :
    ∀ l : List α, l.Perm (l.filter p ++ l.filter fun a ↦ !p a)
  | [] => by simp
  | a :: l => by
    cases h : p a
    · simpa [h] using ((list_perm_filter_append p l).cons a).trans (List.perm_middle.symm)
    · simpa [h] using (list_perm_filter_append p l).cons a

private lemma totalVariationDist_lehmerParityWeight_le (m : ℕ) :
    totalVariationDist (lehmerParityWeightPMF m) (binomialHalfPMF m) ≤
      ((harmonic (m + 1) : ℚ) : ℝ) / (2 * Real.sqrt ((m / 4 + 1 : ℕ) : ℝ)) := by
  let evens := (List.range m).filter (fun i ↦ decide (i % 2 = 0))
  let odds := (List.range m).filter (fun i ↦ decide (i % 2 = 1))
  have hpart : (List.range m).Perm (odds ++ evens) := by
    have h1 := list_perm_filter_append (fun i ↦ decide (i % 2 = 1)) (List.range m)
    have hnot : (List.range m).filter (fun i ↦ !decide (i % 2 = 1)) = evens := by
      congr 1
      funext i
      by_cases h : i % 2 = 0 <;> simp [h, show i % 2 = 1 ↔ i % 2 ≠ 0 by omega]
    rwa [hnot] at h1
  have hevens_map : evens.map lehmerProb = List.replicate evens.length (1 / 2 : ℝ) := by
    rw [List.eq_replicate_iff]
    refine ⟨List.length_map .., fun p hp ↦ ?_⟩
    rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
    rw [List.mem_filter, decide_eq_true_iff] at hi
    exact lehmerProb_even hi.2
  have hlen_sum : odds.length + evens.length = m := by
    have hlen := hpart.length_eq
    rw [List.length_range, List.length_append] at hlen
    exact hlen.symm
  have hperm_lhs : ((List.range m).map lehmerProb).Perm
      (odds.map lehmerProb ++ List.replicate evens.length (1 / 2 : ℝ)) := by
    rw [← hevens_map, ← List.map_append]
    exact hpart.map lehmerProb
  have hperm_rhs : (List.replicate m (1 / 2 : ℝ)).Perm
      (List.replicate (odds.map lehmerProb).length (1 / 2 : ℝ) ++
        List.replicate evens.length (1 / 2 : ℝ)) := by
    rw [List.length_map, ← List.replicate_add, hlen_sum]
  have hsum_eq :
      ∑ j : Fin (m + 1), |lehmerParityWeightPMF m j - binomialHalfPMF m j| =
        ∑ j ∈ range ((odds.map lehmerProb).length +
            (List.replicate evens.length (1 / 2 : ℝ)).length + 1),
          |foldBernoulli (odds.map lehmerProb ++ List.replicate evens.length (1 / 2 : ℝ)) j -
            foldBernoulli (List.replicate (odds.map lehmerProb).length (1 / 2 : ℝ) ++
              List.replicate evens.length (1 / 2 : ℝ)) j| := by
    rw [List.length_map, List.length_replicate, hlen_sum]
    have hcongr : ∑ j : Fin (m + 1), |lehmerParityWeightPMF m j - binomialHalfPMF m j| =
        ∑ j : Fin (m + 1),
          |foldBernoulli (odds.map lehmerProb ++ List.replicate evens.length (1 / 2 : ℝ)) j.1 -
            foldBernoulli (List.replicate odds.length (1 / 2 : ℝ) ++
              List.replicate evens.length (1 / 2 : ℝ)) j.1| := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [lehmerParityWeightPMF_eq_foldBernoulli m j, binomialHalfPMF_def,
        ← foldBernoulli_replicate_half m j.1, foldBernoulli_perm hperm_lhs,
        foldBernoulli_perm hperm_rhs, List.length_map]
    exact hcongr.trans (Fin.sum_univ_eq_sum_range (fun j ↦
      |foldBernoulli (odds.map lehmerProb ++ List.replicate evens.length (1 / 2 : ℝ)) j -
        foldBernoulli (List.replicate odds.length (1 / 2 : ℝ) ++
          List.replicate evens.length (1 / 2 : ℝ)) j|) (m + 1))
  have hhyb := hybrid_l1_bound (odds.map lehmerProb) (List.replicate evens.length (1 / 2 : ℝ))
    (fun p hp ↦ by
      rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      exact lehmerProb_bounds i)
  have hdiff_evens :
      ∑ j ∈ range ((List.replicate evens.length (1 / 2 : ℝ)).length + 2),
        |diff1 (foldBernoulli (List.replicate evens.length (1 / 2 : ℝ))) j| ≤
        2 / Real.sqrt ((m / 4 + 1 : ℕ) : ℝ) := by
    rw [List.length_replicate, l1_diff1_binomial_half]
    have hcard_evens : m / 2 ≤ evens.length := by
      have hcard_le : (m + 1) / 2 ≤ evens.length := by
        have hsub : ((range ((m + 1) / 2)).image fun r ↦ 2 * r) ⊆ evens.toFinset := by
          intro x hx
          rcases mem_image.mp hx with ⟨r, hr, rfl⟩
          rw [mem_range] at hr
          rw [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_iff]
          exact ⟨by omega, by omega⟩
        have hle := card_le_card hsub
        rw [card_image_of_injective _ (fun a b h ↦ by omega), card_range] at hle
        exact hle.trans (List.toFinset_card_le evens)
      omega
    have hsqrt_le : Real.sqrt ((m / 4 + 1 : ℕ) : ℝ) ≤
        Real.sqrt ((evens.length / 2 + 1 : ℕ) : ℝ) := by
      apply Real.sqrt_le_sqrt
      exact_mod_cast (show m / 4 + 1 ≤ evens.length / 2 + 1 by omega)
    calc
      2 * (((evens.length.choose (evens.length / 2) : ℕ) : ℝ) / (2 : ℝ) ^ evens.length)
          ≤ 2 * (1 / Real.sqrt ((evens.length / 2 + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (central_binom_div_two_pow_le evens.length) (by norm_num)
      _ ≤ 2 * (1 / Real.sqrt ((m / 4 + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hsqrt_le)
              (by norm_num)
      _ = 2 / Real.sqrt ((m / 4 + 1 : ℕ) : ℝ) := by ring
  have hodds_sum :
      ((odds.map lehmerProb).map (fun p ↦ |(1 / 2 : ℝ) - p|)).sum ≤
        (1 / 2 : ℝ) * ((harmonic (m + 1) : ℚ) : ℝ) := by
    rw [List.map_map]
    have hnodup : odds.Nodup := (List.nodup_range (n := m)).filter _
    rw [← List.sum_toFinset _ hnodup]
    have hcongr : ∀ i ∈ odds.toFinset,
        ((fun p ↦ |(1 / 2 : ℝ) - p|) ∘ lehmerProb) i = 1 / (2 * ((i + 2 : ℕ) : ℝ)) := by
      intro i hi
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_iff] at hi
      exact lehmerProb_odd_dist hi.2
    rw [sum_congr rfl hcongr]
    have hsub : odds.toFinset ⊆ range m := by
      intro i hi
      rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hi
      exact mem_range.mpr hi.1
    have hle1 : ∑ i ∈ odds.toFinset, (1 : ℝ) / (2 * ((i + 2 : ℕ) : ℝ)) ≤
        ∑ i ∈ range m, (1 : ℝ) / (2 * ((i + 2 : ℕ) : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    have hle2 : ∑ i ∈ range m, (1 : ℝ) / (2 * ((i + 2 : ℕ) : ℝ)) ≤
        (1 / 2 : ℝ) * ∑ k ∈ Icc 1 (m + 1), ((k : ℝ))⁻¹ := by
      have hfactor : ∑ i ∈ range m, (1 : ℝ) / (2 * ((i + 2 : ℕ) : ℝ)) =
          (1 / 2 : ℝ) * ∑ i ∈ range m, (((i + 2 : ℕ) : ℝ))⁻¹ := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ ↦ by ring
      rw [hfactor]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hshift : ∑ i ∈ range m, (((i + 2 : ℕ) : ℝ))⁻¹ ≤
          ∑ i ∈ range (m + 1), (((i + 1 : ℕ) : ℝ))⁻¹ := by
        rw [sum_range_succ']
        have hnonneg : (0 : ℝ) ≤ (((0 + 1 : ℕ) : ℝ))⁻¹ := by positivity
        have heq : ∑ i ∈ range m, ((((i + 1) + 1 : ℕ) : ℝ))⁻¹ =
            ∑ i ∈ range m, (((i + 2 : ℕ) : ℝ))⁻¹ := rfl
        linarith
      have hIcc : ∑ i ∈ range (m + 1), (((i + 1 : ℕ) : ℝ))⁻¹ =
          ∑ k ∈ Icc 1 (m + 1), ((k : ℝ))⁻¹ := by
        refine sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
        · rw [mem_range] at hi; exact mem_Icc.mpr ⟨by omega, by omega⟩
        · rw [mem_Icc] at hk; exact ⟨k - 1, mem_range.mpr (by omega), by omega⟩
      exact hshift.trans (le_of_eq hIcc)
    have hharm : ((harmonic (m + 1) : ℚ) : ℝ) = ∑ k ∈ Icc 1 (m + 1), ((k : ℝ))⁻¹ := by
      rw [harmonic_eq_sum_Icc]; push_cast; rfl
    rw [hharm]
    exact hle1.trans hle2
  have hharm_nonneg : 0 ≤ (1 / 2 : ℝ) * ((harmonic (m + 1) : ℚ) : ℝ) := by
    refine le_trans ?_ hodds_sum
    refine List.sum_nonneg fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    exact abs_nonneg _
  rw [totalVariationDist_def, hsum_eq]
  have h1 := hhyb.trans (mul_le_mul hodds_sum hdiff_evens
    (sum_nonneg fun _ _ ↦ abs_nonneg _) hharm_nonneg)
  calc
    (1 / 2 : ℝ) * _
        ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ((harmonic (m + 1) : ℚ) : ℝ) *
            (2 / Real.sqrt ((m / 4 + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = ((harmonic (m + 1) : ℚ) : ℝ) / (2 * Real.sqrt ((m / 4 + 1 : ℕ) : ℝ)) := by ring

/-- **Total variation convergence** (`chain_covers.tex:719`):
$d_{\mathrm{TV}}(|P(\pi)|, \mathrm{Bin}(m, 1/2)) \to 0$ as $m \to \infty$. -/
theorem tendsto_totalVariationDist_lehmerParityWeight_zero :
    Filter.Tendsto
      (fun m : ℕ ↦ totalVariationDist (lehmerParityWeightPMF m) (binomialHalfPMF m))
      Filter.atTop (𝓝 0) := by
  have hbound : ∀ m : ℕ, 4 ≤ m →
      totalVariationDist (lehmerParityWeightPMF m) (binomialHalfPMF m) ≤
        5 / Real.sqrt (Real.sqrt ((m / 4 + 1 : ℕ) : ℝ)) := by
    intro m hm
    have htv := totalVariationDist_lehmerParityWeight_le m
    have hharm := harmonic_le_one_add_log (m + 1)
    set r : ℝ := Real.sqrt (Real.sqrt ((m / 4 + 1 : ℕ) : ℝ))
    have hr_pos : 0 < r := by positivity
    have hr_ge_one : 1 ≤ r := by
      have h1 : (1 : ℝ) ≤ ((m / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m / 4 + 1 by omega)
      have h2 : 1 ≤ Real.sqrt ((m / 4 + 1 : ℕ) : ℝ) := Real.sqrt_one ▸ Real.sqrt_le_sqrt h1
      exact Real.sqrt_one ▸ Real.sqrt_le_sqrt h2
    have hlog : Real.log ((m + 1 : ℕ) : ℝ) ≤ 4 * Real.sqrt (Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
      set u : ℝ := Real.sqrt (Real.sqrt ((m + 1 : ℕ) : ℝ))
      have hu_pos : 0 < u := by positivity
      have hu4 : u ^ 4 = ((m + 1 : ℕ) : ℝ) := by
        rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
      rw [← hu4, Real.log_pow]
      have hle := Real.log_le_sub_one_of_pos hu_pos
      push_cast; linarith
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 4 * ((m / 4 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show m + 1 ≤ 4 * (m / 4 + 1) by omega)
    have hsqrt4_le : Real.sqrt (Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤ 2 * r := by
      have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((m / 4 + 1 : ℕ) : ℝ) := by
        calc Real.sqrt ((m + 1 : ℕ) : ℝ)
            ≤ Real.sqrt (4 * ((m / 4 + 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hm1_le
          _ = Real.sqrt 4 * Real.sqrt ((m / 4 + 1 : ℕ) : ℝ) := Real.sqrt_mul (by norm_num) _
          _ = 2 * Real.sqrt ((m / 4 + 1 : ℕ) : ℝ) := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by norm_num)] at h2
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact h2.trans (mul_le_mul_of_nonneg_right hsqrt2 (by positivity))
    have hnum : ((harmonic (m + 1) : ℚ) : ℝ) ≤ 10 * r := by linarith
    have hden : Real.sqrt ((m / 4 + 1 : ℕ) : ℝ) = r * r := by
      rw [← sq, Real.sq_sqrt (by positivity)]
    calc totalVariationDist (lehmerParityWeightPMF m) (binomialHalfPMF m)
        ≤ ((harmonic (m + 1) : ℚ) : ℝ) / (2 * Real.sqrt ((m / 4 + 1 : ℕ) : ℝ)) := htv
      _ ≤ (10 * r) / (2 * (r * r)) := by
            rw [hden]; exact div_le_div_of_nonneg_right hnum (by positivity)
      _ = 5 / r := by field_simp [hr_pos.ne']; ring
  have htend_rhs : Filter.Tendsto
      (fun m : ℕ ↦ (5 : ℝ) / Real.sqrt (Real.sqrt ((m / 4 + 1 : ℕ) : ℝ))) Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ ((m / 4 + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt b
      refine ⟨4 * N, fun m hm ↦ ?_⟩
      exact le_trans (le_of_lt hN) (by exact_mod_cast (show N ≤ m / 4 + 1 by omega))
    have hsqrt : Filter.Tendsto (fun x : ℝ ↦ Real.sqrt x) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦ ?_⟩
      exact (le_max_left b 0).trans (Real.sqrt_sq (le_max_right b 0) ▸ Real.sqrt_le_sqrt hx)
    simpa using tendsto_const_nhds.div_atTop (hsqrt.comp (hsqrt.comp h1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Filter.Eventually.of_forall fun m ↦ totalVariationDist_nonneg _ _)
    (Filter.eventually_atTop.mpr ⟨4, hbound⟩)

end Papers.arxiv_2606_29385

end
