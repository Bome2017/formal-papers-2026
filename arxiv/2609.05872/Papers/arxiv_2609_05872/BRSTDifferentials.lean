module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhe Liu, "An Algebraic Proof of
   Gauge-Fixing Independence", arXiv:2609.05872 (v1), https://arxiv.org/abs/2609.05872. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05872.GhostContractions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chevalley--Eilenberg and Koszul--de Rham Odd BRST Derivations ($Q_C$ and $Q_D$)

Formalizes Definitions 4.8 and 4.12, Remarks 4.9 and 4.13 ($Q_C^2 = 0$ and $Q_D^2 = 0$), and the
exponential chain rules for $Q_C$ and $Q_D$ from Section 4 of Jiuhe Liu, "An Algebraic Proof of
Gauge-Fixing Independence" (`arXiv:2609.05872v1`):

* Definition 4.8 (`brstQC`): the Chevalley--Eilenberg odd derivation $Q_C$ on $R$, its generator
  evaluations, graded Leibniz rule (`brstQC_mul`, `brstQC_mul_of_mem_paritySubmodule`), exponential
  chain rule (`brstQC_expSeries`), and nilpotency $Q_C^2 = 0$ (`brstQC_sq_eq_zero`, Remark 4.9);
* Definition 4.12 (`brstQD`): the Koszul--de Rham odd derivation $Q_D$ on $R$, its generator
  evaluations, graded Leibniz rule (`brstQD_mul`, `brstQD_mul_of_mem_paritySubmodule`), exponential
  chain rule (`brstQD_expSeries`), and nilpotency $Q_D^2 = 0$ (`brstQD_sq_eq_zero`, Remark 4.13).

## Main declarations

* `brstQC`, `brstQC_varX`, `brstQC_varC`, `brstQC_varCBar`, `brstQC_mul`,
  `brstQC_mul_of_mem_paritySubmodule`, `brstQC_expSeries`, `brstQC_sq_eq_zero`:
  Definition 4.8 and Remark 4.9.
* `brstQD`, `brstQD_varX`, `brstQD_varC`, `brstQD_varCBar`, `brstQD_mul`,
  `brstQD_mul_of_mem_paritySubmodule`, `brstQD_expSeries`, `brstQD_sq_eq_zero`:
  Definition 4.12 and Remark 4.13.

## Source correspondence

* `Algebraic_Proof_of_Gauge_Fixing_Independence.tex`:
  Definition 4.8 and Remark 4.9 (lines 519--535), Definition 4.12 and Remark 4.13 (lines 629--644)
  of `arXiv:2609.05872v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_05872

open scoped BigOperators
open FormalBRSTSeries

section BRSTOperators

variable {A : Type*} [CommRing A] [Algebra ℂ A] {n m : ℕ}

omit [Algebra ℂ A] in
@[simp]
theorem ofGhost_smul (r : A) (u : GhostAlgebra A m) :
    (ofGhost (r • u) : FormalBRSTSeries A n m) = r • ofGhost u := by
  ext idx
  by_cases h : idx = (0, 0)
  · subst h; simp [ofGhost_def]
  · simp [ofGhost_def, monomial_coeff_of_ne h]

omit [Algebra ℂ A] in
private theorem ofGhost_neg (u : GhostAlgebra A m) :
    (ofGhost (-u) : FormalBRSTSeries A n m) = -ofGhost u := by
  ext idx
  by_cases h : idx = (0, 0)
  · subst h; simp [ofGhost_def]
  · simp [ofGhost_def, monomial_coeff_of_ne h]

omit [Algebra ℂ A] in
private theorem ofGhost_fin_sum {N : ℕ} (F : Fin N → GhostAlgebra A m) :
    (ofGhost (∑ i : Fin N, F i) : FormalBRSTSeries A n m) = ∑ i : Fin N, ofGhost (F i) := by
  classical
  have hgen : ∀ S : Finset (Fin N),
      (ofGhost (∑ i ∈ S, F i) : FormalBRSTSeries A n m) = ∑ i ∈ S, ofGhost (F i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [ofGhost_def]
    | insert x S hx ih =>
      rw [Finset.sum_insert hx, ofGhost_def, monomial_add, ← ofGhost_def, ← ofGhost_def,
        ih, Finset.sum_insert hx]
  exact hgen Finset.univ

private theorem quadGhostTerm_eq_ofGhost (fStruct : Fin m → Fin m → Fin m → A) (a : Fin m) :
    (-halfSeries * ∑ b : Fin m, ∑ c : Fin m,
      (ofCoeff (fStruct b c a) : FormalBRSTSeries A n m) * varC b * varC c) =
    ofGhost (-halfCoeff A • ∑ b : Fin m, ∑ c : Fin m, fStruct b c a • (ghostC b * ghostC c)) := by
  rw [halfSeries_def, neg_mul, neg_smul, ofGhost_neg, ← algebraMap_eq_ofCoeff,
    ← Algebra.smul_def, ofGhost_smul]
  congr 2
  rw [ofGhost_fin_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [ofGhost_fin_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [ofGhost_smul, varC_def, varC_def, mul_assoc, ofGhost_mul, ← algebraMap_eq_ofCoeff,
    ← Algebra.smul_def]

/-- **Definition 4.8**: Chevalley--Eilenberg odd derivation $Q_C$ on `FormalBRSTSeries A n m`:
$$Q_C(\theta) = \sum_{a, k} c^a D_a^k \partial_k \theta
  + \sum_a \left(-\frac{1}{2} \sum_{b, c} f_{bc}^a c^b c^c\right)
      \iota_{\partial / \partial c^a}(\theta).$$ -/
noncomputable def brstQC
    (fStruct : Fin m → Fin m → Fin m → A)
    (D : Fin m → Fin (n + m) → FormalBRSTSeries A n m) :
    FormalBRSTSeries A n m →ₗ[A] FormalBRSTSeries A n m where
  toFun θ :=
    (∑ a : Fin m, ∑ k : Fin (n + m), varC a * D a k * partialX k θ) +
    (∑ a : Fin m,
      (-halfSeries * ∑ b : Fin m, ∑ c : Fin m, ofCoeff (fStruct b c a) * varC b * varC c) *
        liftContractC a θ)
  map_add' θ₁ θ₂ := by
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    abel
  map_smul' r θ := by
    simp only [LinearMap.map_smul, mul_smul_comm, Finset.smul_sum, smul_add, RingHom.id_apply]

theorem brstQC_apply
    (fStruct : Fin m → Fin m → Fin m → A)
    (D : Fin m → Fin (n + m) → FormalBRSTSeries A n m) (θ : FormalBRSTSeries A n m) :
    brstQC fStruct D θ =
      (∑ a : Fin m, ∑ k : Fin (n + m), varC a * D a k * partialX k θ) +
      (∑ a : Fin m,
        (-halfSeries * ∑ b : Fin m, ∑ c : Fin m, ofCoeff (fStruct b c a) * varC b * varC c) *
          liftContractC a θ) := by rfl

@[simp]
theorem brstQC_ofCoeff
    (fStruct : Fin m → Fin m → Fin m → A)
    (D : Fin m → Fin (n + m) → FormalBRSTSeries A n m) (r : A) :
    brstQC fStruct D (ofCoeff r) = 0 := by
  rw [brstQC_apply]
  have h1 : ∀ a : Fin m, liftContractC a (ofCoeff r : FormalBRSTSeries A n m) = 0 := fun a ↦
    liftContractC_eq_zero_of_isPureBosonic a (isPureBosonic_ofCoeff r)
  simp [h1]

@[simp]
theorem brstQC_one
    (fStruct : Fin m → Fin m → Fin m → A)
    (D : Fin m → Fin (n + m) → FormalBRSTSeries A n m) :
    brstQC fStruct D 1 = 0 := by
  rw [one_eq_ofCoeff_one, brstQC_ofCoeff]

@[simp]
theorem brstQC_varH
    (fStruct : Fin m → Fin m → Fin m → A)
    (D : Fin m → Fin (n + m) → FormalBRSTSeries A n m) :
    brstQC fStruct D varH = 0 := by
  rw [brstQC_apply]
  have h1 : ∀ a : Fin m, liftContractC a (varH : FormalBRSTSeries A n m) = 0 := fun a ↦
    liftContractC_eq_zero_of_isPureBosonic a isPureBosonic_varH
  simp [h1]

@[simp]
theorem brstQC_varHInv
    (fStruct : Fin m → Fin m → Fin m → A)
    (D : Fin m → Fin (n + m) → FormalBRSTSeries A n m) :
    brstQC fStruct D varHInv = 0 := by
  rw [brstQC_apply]
  have h1 : ∀ a : Fin m, liftContractC a (varHInv : FormalBRSTSeries A n m) = 0 := fun a ↦
    liftContractC_eq_zero_of_isPureBosonic a isPureBosonic_varHInv
  simp [h1]

/-- **Definition 4.8 on $X^k$**: $Q_C(X^k) = \sum_a c^a D_a^k$. -/
@[simp]
theorem brstQC_varX
    (fStruct : Fin m → Fin m → Fin m → A)
    (D : Fin m → Fin (n + m) → FormalBRSTSeries A n m) (k : Fin (n + m)) :
    brstQC fStruct D (varX k) = ∑ a : Fin m, varC a * D a k := by
  rw [brstQC_apply]
  have h1 : ∀ a : Fin m, liftContractC a (varX k : FormalBRSTSeries A n m) = 0 := fun a ↦
    liftContractC_eq_zero_of_isPureBosonic a (isPureBosonic_varX k)
  simp [h1]

/-- **Definition 4.8 on $c^a$**: $Q_C(c^a) = -\frac{1}{2} \sum_{b, c} f_{bc}^a c^b c^c$. -/
@[simp]
theorem brstQC_varC
    (fStruct : Fin m → Fin m → Fin m → A)
    (D : Fin m → Fin (n + m) → FormalBRSTSeries A n m) (a : Fin m) :
    brstQC fStruct D (varC a) =
      -halfSeries * ∑ b : Fin m, ∑ c : Fin m, ofCoeff (fStruct b c a) * varC b * varC c := by
  rw [brstQC_apply]
  simp

/-- **Definition 4.8 on $\bar{c}_a$**: $Q_C(\bar{c}_a) = 0$. -/
@[simp]
theorem brstQC_varCBar
    (fStruct : Fin m → Fin m → Fin m → A)
    (D : Fin m → Fin (n + m) → FormalBRSTSeries A n m) (a : Fin m) :
    brstQC fStruct D (varCBar a) = 0 := by
  rw [brstQC_apply]
  simp

/-- Action of $Q_C$ on any pure-bosonic formal series $g$:
$Q_C(g) = \sum_{a, k} c^a D_a^k \partial_k g$. -/
theorem brstQC_of_isPureBosonic
    (fStruct : Fin m → Fin m → Fin m → A)
    (D : Fin m → Fin (n + m) → FormalBRSTSeries A n m)
    {g : FormalBRSTSeries A n m} (hg : IsPureBosonic g) :
    brstQC fStruct D g = ∑ a : Fin m, ∑ k : Fin (n + m), varC a * D a k * partialX k g := by
  rw [brstQC_apply]
  have h0 : ∀ a : Fin m, liftContractC a g = 0 := fun a ↦
    liftContractC_eq_zero_of_isPureBosonic a hg
  simp [h0]

/-- Action of $Q_C$ on `ofGhost u` ($u \in \bigwedge^* A\{c, \bar{c}\}$). -/
theorem brstQC_ofGhost
    (fStruct : Fin m → Fin m → Fin m → A)
    (D : Fin m → Fin (n + m) → FormalBRSTSeries A n m) (u : GhostAlgebra A m) :
    brstQC fStruct D (ofGhost u) =
      ofGhost (∑ a : Fin m,
        (-halfCoeff A • ∑ b : Fin m, ∑ c : Fin m, fStruct b c a • (ghostC b * ghostC c)) *
          ghostContractC a u) := by
  rw [brstQC_apply]
  simp only [partialX_ofGhost, mul_zero, Finset.sum_const_zero, zero_add]
  rw [ofGhost_fin_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [quadGhostTerm_eq_ofGhost, liftContractC_def, liftGhostLinear_ofGhost, ofGhost_mul]

private theorem quadGhostTerm_mem_parity_zero (fStruct : Fin m → Fin m → Fin m → A) (a : Fin m) :
    (-halfSeries * ∑ b : Fin m, ∑ c : Fin m,
      (ofCoeff (fStruct b c a) : FormalBRSTSeries A n m) * varC b * varC c) ∈
      paritySubmodule 0 := by
  have hsum : (∑ b : Fin m, ∑ c : Fin m,
      (ofCoeff (fStruct b c a) : FormalBRSTSeries A n m) * varC b * varC c) ∈
      paritySubmodule 0 :=
    Submodule.sum_mem _ fun b _ ↦ Submodule.sum_mem _ fun c _ ↦ by
      have hcc : (varC b * varC c : FormalBRSTSeries A n m) ∈ paritySubmodule 0 := by
        have h11 : (1 + 1 : ZMod 2) = 0 := by decide
        rw [← h11]
        exact mul_mem_paritySubmodule
          (varC_mem_paritySubmodule_one b) (varC_mem_paritySubmodule_one c)
      rw [mul_assoc]
      simpa using mul_mem_paritySubmodule (ofCoeff_mem_paritySubmodule_zero _) hcc
  rw [neg_mul]
  refine (paritySubmodule 0).neg_mem ?_
  simpa using mul_mem_paritySubmodule halfSeries_mem_paritySubmodule_zero hsum

/-- **Definition 4.8 graded Leibniz rule**: When the vector-field coefficients $D_a^k$ are even,
$Q_C(\alpha \beta) = Q_C(\alpha)\beta + (-1)^{|\alpha|} \alpha Q_C(\beta)$. -/
theorem brstQC_mul
    (fStruct : Fin m → Fin m → Fin m → A)
    {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m}
    (hD : ∀ a k, D a k ∈ paritySubmodule 0) (α β : FormalBRSTSeries A n m) :
    brstQC fStruct D (α * β) = brstQC fStruct D α * β + seriesInvolute α * brstQC fStruct D β := by
  rw [brstQC_apply, brstQC_apply, brstQC_apply, add_mul, mul_add]
  have hpart1 :
      (∑ a : Fin m, ∑ k : Fin (n + m), varC a * D a k * partialX k (α * β)) =
      (∑ a : Fin m, ∑ k : Fin (n + m), varC a * D a k * partialX k α) * β +
      seriesInvolute α * (∑ a : Fin m, ∑ k : Fin (n + m), varC a * D a k * partialX k β) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hodd : varC a * D a k ∈ paritySubmodule 1 := by
      have h10 : (1 + 0 : ZMod 2) = 1 := by decide
      rw [← h10]
      exact mul_mem_paritySubmodule (varC_mem_paritySubmodule_one a) (hD a k)
    rw [partialX_mul, mul_add, mul_assoc (varC a * D a k) (partialX k α) β,
      ← mul_assoc (varC a * D a k) α, odd_mul_eq_seriesInvolute_mul hodd α]
    simp only [mul_assoc]
  have hpart2 :
      (∑ a : Fin m,
        (-halfSeries * ∑ b : Fin m, ∑ c : Fin m, ofCoeff (fStruct b c a) * varC b * varC c) *
          liftContractC a (α * β)) =
      (∑ a : Fin m,
        (-halfSeries * ∑ b : Fin m, ∑ c : Fin m, ofCoeff (fStruct b c a) * varC b * varC c) *
          liftContractC a α) * β +
      seriesInvolute α *
        (∑ a : Fin m,
          (-halfSeries * ∑ b : Fin m, ∑ c : Fin m, ofCoeff (fStruct b c a) * varC b * varC c) *
            liftContractC a β) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    set E := -halfSeries * ∑ b : Fin m, ∑ c : Fin m,
      (ofCoeff (fStruct b c a) : FormalBRSTSeries A n m) * varC b * varC c
    have hcommE : Commute E (seriesInvolute α) :=
      commute_of_mem_paritySubmodule_zero (quadGhostTerm_mem_parity_zero fStruct a)
        (seriesInvolute α)
    rw [liftContractC_mul, mul_add, mul_assoc E (liftContractC a α) β,
      ← mul_assoc E (seriesInvolute α), hcommE.eq]
    simp only [mul_assoc]
  rw [hpart1, hpart2]
  abel

/-- Homogeneous form of the graded Leibniz rule for $Q_C$ (`Definition 4.8`). -/
theorem brstQC_mul_of_mem_paritySubmodule
    (fStruct : Fin m → Fin m → Fin m → A)
    {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m}
    (hD : ∀ a k, D a k ∈ paritySubmodule 0) {p : ZMod 2}
    {α : FormalBRSTSeries A n m} (hα : α ∈ paritySubmodule p) (β : FormalBRSTSeries A n m) :
    brstQC fStruct D (α * β) =
      brstQC fStruct D α * β + ((-1 : ℤ) ^ p.val) • (α * brstQC fStruct D β) := by
  rw [brstQC_mul fStruct hD α β]
  rcases Superalgebra.eq_zero_or_eq_one p with rfl | rfl
  · rw [seriesInvolute_eq_self_of_mem_paritySubmodule_zero hα]
    simp
  · have hval : (1 : ZMod 2).val = 1 := rfl
    rw [seriesInvolute_eq_neg_of_mem_paritySubmodule_one hα, hval]
    simp [neg_mul]

/-- $Q_C$ shifts $\mathbb{Z}_2$-parity by $1$ when $D_a^k \in R_0$. -/
theorem brstQC_mem_paritySubmodule
    (fStruct : Fin m → Fin m → Fin m → A)
    {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m}
    (hD : ∀ a k, D a k ∈ paritySubmodule 0) {p : ZMod 2}
    {θ : FormalBRSTSeries A n m} (hθ : θ ∈ paritySubmodule p) :
    brstQC fStruct D θ ∈ paritySubmodule (p + 1) := by
  rw [brstQC_apply]
  refine (paritySubmodule (p + 1)).add_mem
    (Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun k _ ↦ ?_)
    (Submodule.sum_mem _ fun a _ ↦ ?_)
  · have hodd : varC a * D a k ∈ paritySubmodule 1 := by
      have h10 : (1 + 0 : ZMod 2) = 1 := by decide
      rw [← h10]
      exact mul_mem_paritySubmodule (varC_mem_paritySubmodule_one a) (hD a k)
    have hp := mul_mem_paritySubmodule hodd (partialX_mem_paritySubmodule k hθ)
    rwa [add_comm 1 p] at hp
  · have hcontr : liftContractC a θ ∈ paritySubmodule (p + 1) := by
      rw [mem_paritySubmodule_iff]
      intro idx
      rw [liftContractC_def, liftGhostLinear_coeff]
      exact ghostContractC_mem_ghostParity a (mem_paritySubmodule_iff.mp hθ idx)
    simpa using mul_mem_paritySubmodule (quadGhostTerm_mem_parity_zero fStruct a) hcontr

/-- Bounded filtration shift of `brstQC fStruct D` for arbitrary coefficients `D`. -/
theorem exists_filtration_shift_brstQC
    (fStruct : Fin m → Fin m → Fin m → A)
    (D : Fin m → Fin (n + m) → FormalBRSTSeries A n m) :
    ∃ s : ℤ, ∀ (l : ℤ) {r : FormalBRSTSeries A n m},
      r ∈ filtrationSubmodule l → brstQC fStruct D r ∈ filtrationSubmodule (l - s) := by
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨0, fun l {r} _ ↦ ?_⟩
    have h0 : brstQC fStruct D r = 0 := by rw [brstQC_apply]; simp
    rw [h0]
    exact (filtrationSubmodule _).zero_mem
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hnm_pos : 0 < n + m := by omega
    have hne_univ : (Finset.univ : Finset (Fin m × Fin (n + m))).Nonempty :=
      ⟨(⟨0, hm_pos⟩, ⟨0, hnm_pos⟩), Finset.mem_univ _⟩
    let dMin : ℤ := Finset.univ.inf' hne_univ (fun p ↦ minDeg (D p.1 p.2))
    refine ⟨1 - min 0 dMin, fun l {r} hr ↦ ?_⟩
    rw [brstQC_apply]
    refine (filtrationSubmodule _).add_mem
      (Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun k _ ↦ ?_)
      (Submodule.sum_mem _ fun a _ ↦ ?_)
    · have hD_mem : D a k ∈ filtrationSubmodule dMin :=
        filtrationSubmodule_antitone
          (Finset.inf'_le _ (Finset.mem_univ (a, k)))
          (self_mem_filtrationSubmodule_minDeg (D a k))
      have hc0 : (varC a : FormalBRSTSeries A n m) ∈ filtrationSubmodule 0 := by
        rw [varC_def, ofGhost_def, mem_filtrationSubmodule_iff]
        intro idx hne
        have h : idx = (0, 0) := by
          by_contra h0; exact hne (monomial_coeff_of_ne h0 _)
        subst h; simp
      have h1 := mul_mem_filtrationSubmodule (mul_mem_filtrationSubmodule hc0 hD_mem)
        (partialX_mem_filtrationSubmodule k hr)
      exact filtrationSubmodule_antitone (by omega) h1
    · have hE0 : (-halfSeries * ∑ b : Fin m, ∑ c : Fin m,
          (ofCoeff (fStruct b c a) : FormalBRSTSeries A n m) * varC b * varC c) ∈
          filtrationSubmodule 0 := by
        rw [quadGhostTerm_eq_ofGhost, ofGhost_def, mem_filtrationSubmodule_iff]
        intro idx hne
        have h : idx = (0, 0) := by
          by_contra h0; exact hne (monomial_coeff_of_ne h0 _)
        subst h; simp
      have h2 := mul_mem_filtrationSubmodule hE0 (liftContractC_mem_filtrationSubmodule a hr)
      exact filtrationSubmodule_antitone (by omega) h2

/-- Exponential chain rule $Q_C(\exp(\theta)) = \exp(\theta) Q_C(\theta)$ for even
$\theta \in F_1$. -/
theorem brstQC_expSeries [Algebra ℚ A]
    (fStruct : Fin m → Fin m → Fin m → A)
    {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m}
    (hD : ∀ a k, D a k ∈ paritySubmodule 0)
    {θ : FormalBRSTSeries A n m} (hθ : θ ∈ filtrationSubmodule 1)
    (heven : θ ∈ paritySubmodule 0) :
    brstQC fStruct D (expSeries θ) = expSeries θ * brstQC fStruct D θ := by
  obtain ⟨s, hs⟩ := exists_filtration_shift_brstQC fStruct D
  exact oddDeriv_expSeries (brstQC fStruct D) s hs (brstQC_mul fStruct hD) hθ heven

omit [Algebra ℂ A] in
private theorem varC_triple_cycle (c d e : Fin m) :
    (varC e : FormalBRSTSeries A n m) * varC c * varC d = varC d * varC e * varC c := by
  have h1 : (varC c : FormalBRSTSeries A n m) * varC d = -(varC d * varC c) :=
    anticommute_of_mem_paritySubmodule_one
      (varC_mem_paritySubmodule_one c) (varC_mem_paritySubmodule_one d)
  have h2 : (varC e : FormalBRSTSeries A n m) * varC d = -(varC d * varC e) :=
    anticommute_of_mem_paritySubmodule_one
      (varC_mem_paritySubmodule_one e) (varC_mem_paritySubmodule_one d)
  calc varC e * varC c * varC d
      = varC e * (varC c * varC d) := mul_assoc _ _ _
    _ = -(varC e * (varC d * varC c)) := by rw [h1, mul_neg]
    _ = -((varC e * varC d) * varC c) := by rw [mul_assoc]
    _ = varC d * varC e * varC c := by rw [h2, neg_mul, neg_neg]

/-- **Remark 4.9**: Nilpotency $Q_C^2 = 0$ on all of $R$ whenever `fStruct` satisfies the Lie
skew-symmetry and Jacobi identities (`IsUnimodularLieStructure`) and the pure-bosonic formal vector
fields $D_a = D_a^k \partial_k$ form a $\mathfrak{g}$-action (`IsFormalLieAction`). -/
theorem brstQC_sq_eq_zero
    {fStruct : Fin m → Fin m → Fin m → A} (hLie : IsUnimodularLieStructure fStruct)
    {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m}
    (hD : ∀ a k, IsPureBosonic (D a k)) (hAct : IsFormalLieAction fStruct D)
    (θ : FormalBRSTSeries A n m) :
    brstQC fStruct D (brstQC fStruct D θ) = 0 := by
  rcases isUnimodularLieStructure_iff.mp hLie with ⟨hSkew, hJacobi, _⟩
  have hAct' := isFormalLieAction_iff.mp hAct
  have hD_even : ∀ a k, D a k ∈ paritySubmodule 0 := fun a k ↦
    isPureBosonic_mem_paritySubmodule_zero (hD a k)
  let Q := brstQC fStruct D
  have hinv_Q : ∀ r : FormalBRSTSeries A n m, seriesInvolute (Q r) = -Q (seriesInvolute r) := by
    intro r
    let r₀ := Superalgebra.proj (paritySubmodule (A := A) (n := n) (m := m)) 0 r
    let r₁ := Superalgebra.proj (paritySubmodule (A := A) (n := n) (m := m)) 1 r
    have hm0 : r₀ ∈ paritySubmodule 0 :=
      Superalgebra.proj_mem (paritySubmodule (A := A) (n := n) (m := m)) 0 r
    have hm1 : r₁ ∈ paritySubmodule 1 :=
      Superalgebra.proj_mem (paritySubmodule (A := A) (n := n) (m := m)) 1 r
    have hdecomp : r = r₀ + r₁ :=
      (Superalgebra.proj_zero_add_proj_one (paritySubmodule (A := A) (n := n) (m := m)) r).symm
    have h0 : seriesInvolute (Q r₀) = -Q (seriesInvolute r₀) := by
      have hQm0 : Q r₀ ∈ paritySubmodule 1 := by
        simpa using brstQC_mem_paritySubmodule fStruct hD_even hm0
      rw [seriesInvolute_eq_neg_of_mem_paritySubmodule_one hQm0,
        seriesInvolute_eq_self_of_mem_paritySubmodule_zero hm0]
    have h1 : seriesInvolute (Q r₁) = -Q (seriesInvolute r₁) := by
      have hQm1 : Q r₁ ∈ paritySubmodule 0 := by
        have h11 : (1 + 1 : ZMod 2) = 0 := by decide
        simpa [h11] using brstQC_mem_paritySubmodule fStruct hD_even hm1
      rw [seriesInvolute_eq_self_of_mem_paritySubmodule_zero hQm1,
        seriesInvolute_eq_neg_of_mem_paritySubmodule_one hm1, map_neg, neg_neg]
    conv_lhs => rw [hdecomp]
    conv_rhs => rw [hdecomp]
    rw [map_add, map_add, h0, h1, map_add, map_add, neg_add]
  have hQ2_mul : ∀ α β : FormalBRSTSeries A n m, Q (Q (α * β)) = Q (Q α) * β + α * Q (Q β) := by
    intro α β
    dsimp only [Q]
    rw [brstQC_mul fStruct hD_even α β, map_add,
      brstQC_mul fStruct hD_even (brstQC fStruct D α) β,
      brstQC_mul fStruct hD_even (seriesInvolute α) (brstQC fStruct D β),
      hinv_Q α, seriesInvolute_seriesInvolute, neg_mul]
    abel
  have hQ2_varC : ∀ a : Fin m, Q (Q (varC a)) = 0 := by
    intro a
    dsimp only [Q]
    rw [brstQC_varC, neg_mul, map_neg, halfSeries_def, ← algebraMap_eq_ofCoeff,
      ← Algebra.smul_def, LinearMap.map_smul, map_sum]
    have hterm : ∀ b : Fin m,
        brstQC fStruct D (∑ c : Fin m, ofCoeff (fStruct b c a) * varC b * varC c) =
        ∑ c : Fin m, ofCoeff (fStruct b c a) *
          (brstQC fStruct D (varC b) * varC c - varC b * brstQC fStruct D (varC c)) := by
      intro b
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [mul_assoc, ← algebraMap_eq_ofCoeff, ← Algebra.smul_def, LinearMap.map_smul,
        Algebra.smul_def, algebraMap_eq_ofCoeff, brstQC_mul fStruct hD_even,
        seriesInvolute_eq_neg_of_mem_paritySubmodule_one (varC_mem_paritySubmodule_one b),
        neg_mul, sub_eq_add_neg]
    rw [Finset.sum_congr rfl fun b _ ↦ hterm b]
    have hdouble :
        (∑ b : Fin m, ∑ c : Fin m, ofCoeff (fStruct b c a) *
          (brstQC fStruct D (varC b) * varC c - varC b * brstQC fStruct D (varC c))) =
        2 • ∑ b : Fin m, ∑ c : Fin m,
          ofCoeff (fStruct b c a) * (brstQC fStruct D (varC b) * varC c) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      have hswap :
          (∑ b : Fin m, ∑ c : Fin m,
            ofCoeff (fStruct b c a) * (varC b * brstQC fStruct D (varC c))) =
          -(∑ b : Fin m, ∑ c : Fin m,
            ofCoeff (fStruct b c a) * (brstQC fStruct D (varC b) * varC c)) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hQc_even : brstQC fStruct D (varC c) ∈ paritySubmodule 0 := by
          rw [brstQC_varC]
          exact quadGhostTerm_mem_parity_zero fStruct c
        have hcomm_bc : varC b * brstQC fStruct D (varC c) =
            brstQC fStruct D (varC c) * varC b :=
          (commute_of_mem_paritySubmodule_zero hQc_even (varC b)).symm.eq
        rw [hcomm_bc, hSkew b c a, ← algebraMap_eq_ofCoeff, map_neg, algebraMap_eq_ofCoeff,
          neg_mul]
      rw [hswap, sub_neg_eq_add, two_nsmul]
    rw [hdouble, ← Nat.cast_smul_eq_nsmul A, smul_smul]
    simp only [Nat.cast_ofNat, halfCoeff_mul_two, one_smul, neg_eq_zero]
    simp_rw [brstQC_varC]
    let T : FormalBRSTSeries A n m :=
      ∑ d : Fin m, ∑ e : Fin m, ∑ c : Fin m,
        ofCoeff (∑ b : Fin m, fStruct d e b * fStruct b c a) * (varC d * varC e * varC c)
    have hT_rel :
        (∑ b : Fin m, ∑ c : Fin m, ofCoeff (fStruct b c a) *
          ((-halfSeries * ∑ d : Fin m, ∑ e : Fin m,
            ofCoeff (fStruct d e b) * varC d * varC e) * varC c)) =
        -halfSeries * T := by
      let F : Fin m → Fin m → Fin m → Fin m → FormalBRSTSeries A n m := fun b c d e ↦
        (-halfSeries) * ofCoeff (fStruct d e b * fStruct b c a) * (varC d * varC e * varC c)
      have h1 : ∀ b c : Fin m,
          ofCoeff (fStruct b c a) *
            ((-halfSeries * ∑ d : Fin m, ∑ e : Fin m,
              ofCoeff (fStruct d e b) * varC d * varC e) * varC c) =
          ∑ d : Fin m, ∑ e : Fin m, F b c d e := by
        intro b c
        dsimp only [F]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp only [← algebraMap_eq_ofCoeff, map_mul]
        have hc1 : Commute (algebraMap A (FormalBRSTSeries A n m) (fStruct b c a))
            (-halfSeries) := Algebra.commutes _ _
        have hc2 : Commute (algebraMap A (FormalBRSTSeries A n m) (fStruct b c a))
            (algebraMap A (FormalBRSTSeries A n m) (fStruct d e b)) := Algebra.commutes _ _
        calc algebraMap A _ (fStruct b c a) *
              ((-halfSeries * (algebraMap A _ (fStruct d e b) * varC d * varC e)) * varC c)
            = (algebraMap A _ (fStruct b c a) * -halfSeries) *
              (algebraMap A _ (fStruct d e b) * (varC d * varC e * varC c)) := by
                simp only [mul_assoc]
          _ = -halfSeries * ((algebraMap A _ (fStruct b c a) * algebraMap A _ (fStruct d e b)) *
              (varC d * varC e * varC c)) := by
                rw [hc1.eq]; simp only [mul_assoc]
          _ = -halfSeries * (algebraMap A _ (fStruct d e b) * algebraMap A _ (fStruct b c a)) *
              (varC d * varC e * varC c) := by
                rw [hc2.eq]; simp only [mul_assoc]
      have h2 : -halfSeries * T =
          ∑ d : Fin m, ∑ e : Fin m, ∑ c : Fin m, ∑ b : Fin m, F b c d e := by
        dsimp only [T, F]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [← algebraMap_eq_ofCoeff, map_sum, Finset.sum_mul, Finset.mul_sum, map_mul,
          mul_assoc]
      rw [Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ h1 b c, h2]
      calc (∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, ∑ e : Fin m, F b c d e)
          = ∑ b : Fin m, ∑ d : Fin m, ∑ c : Fin m, ∑ e : Fin m, F b c d e :=
            Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
        _ = ∑ d : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ e : Fin m, F b c d e := Finset.sum_comm
        _ = ∑ d : Fin m, ∑ b : Fin m, ∑ e : Fin m, ∑ c : Fin m, F b c d e :=
            Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
        _ = ∑ d : Fin m, ∑ e : Fin m, ∑ b : Fin m, ∑ c : Fin m, F b c d e :=
            Finset.sum_congr rfl fun d _ ↦ Finset.sum_comm
        _ = ∑ d : Fin m, ∑ e : Fin m, ∑ c : Fin m, ∑ b : Fin m, F b c d e :=
            Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ Finset.sum_comm
    rw [hT_rel]
    have hcycle_sum : ∀ G : Fin m → Fin m → Fin m → A,
        (∑ x : Fin m, ∑ y : Fin m, ∑ z : Fin m,
          ofCoeff (G x y z) * (varC x * varC y * varC z : FormalBRSTSeries A n m)) =
        ∑ d : Fin m, ∑ e : Fin m, ∑ c : Fin m,
          ofCoeff (G e c d) * (varC d * varC e * varC c) := by
      intro G
      calc (∑ x : Fin m, ∑ y : Fin m, ∑ z : Fin m,
            ofCoeff (G x y z) * (varC x * varC y * varC z : FormalBRSTSeries A n m))
          = ∑ x : Fin m, ∑ z : Fin m, ∑ y : Fin m,
            ofCoeff (G x y z) * (varC x * varC y * varC z) :=
              Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
        _ = ∑ d : Fin m, ∑ e : Fin m, ∑ c : Fin m,
            ofCoeff (G e c d) * (varC e * varC c * varC d) := Finset.sum_comm
        _ = ∑ d : Fin m, ∑ e : Fin m, ∑ c : Fin m,
            ofCoeff (G e c d) * (varC d * varC e * varC c) :=
              Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦
                Finset.sum_congr rfl fun c _ ↦ by rw [varC_triple_cycle c d e]
    have hT_cyc1 : T =
        ∑ d : Fin m, ∑ e : Fin m, ∑ c : Fin m,
          ofCoeff (∑ b : Fin m, fStruct e c b * fStruct b d a) * (varC d * varC e * varC c) :=
      hcycle_sum (fun x y z ↦ ∑ b : Fin m, fStruct x y b * fStruct b z a)
    have hT_cyc2 : T =
        ∑ d : Fin m, ∑ e : Fin m, ∑ c : Fin m,
          ofCoeff (∑ b : Fin m, fStruct c d b * fStruct b e a) * (varC d * varC e * varC c) :=
      hT_cyc1.trans (hcycle_sum (fun x y z ↦ ∑ b : Fin m, fStruct y z b * fStruct b x a))
    have h3T : (3 : A) • T = 0 := by
      have h3 : (3 : A) • T = T + T + T := by
        have h3eq : (3 : A) = 1 + 1 + 1 := by norm_num
        rw [h3eq, add_smul, add_smul, one_smul]
      rw [h3]
      conv_lhs => arg 1; arg 2; rw [hT_cyc1]
      conv_lhs => arg 2; rw [hT_cyc2]
      dsimp only [T]
      simp only [← Finset.sum_add_distrib, ← add_mul]
      refine Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun e _ ↦
        Finset.sum_eq_zero fun c _ ↦ ?_
      simp only [← algebraMap_eq_ofCoeff, ← map_add, ← Finset.sum_add_distrib]
      rw [hJacobi d e c a, map_zero, zero_mul]
    have hT0 : T = 0 := by
      have hinv3 : algebraMap ℂ A (3⁻¹ : ℂ) * (3 : A) = 1 := by
        rw [← map_ofNat (algebraMap ℂ A) 3, ← map_mul]
        norm_num
      calc T = (1 : A) • T := (one_smul _ _).symm
        _ = (algebraMap ℂ A (3⁻¹ : ℂ) * (3 : A)) • T := by rw [hinv3]
        _ = algebraMap ℂ A (3⁻¹ : ℂ) • ((3 : A) • T) := mul_smul _ _ _
        _ = 0 := by rw [h3T, smul_zero]
    rw [hT0, mul_zero]
  have hQ2_varX : ∀ l : Fin (n + m), Q (Q (varX l)) = 0 := by
    intro l
    dsimp only [Q]
    rw [brstQC_varX, map_sum]
    have hstep : ∀ a : Fin m,
        brstQC fStruct D (varC a * D a l) =
          brstQC fStruct D (varC a) * D a l -
            ∑ b : Fin m, varC a * varC b * (∑ k : Fin (n + m), D b k * partialX k (D a l)) := by
      intro a
      rw [brstQC_mul fStruct hD_even,
        seriesInvolute_eq_neg_of_mem_paritySubmodule_one (varC_mem_paritySubmodule_one a),
        brstQC_of_isPureBosonic fStruct D (hD a l), neg_mul, sub_eq_add_neg]
      congr 2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [mul_assoc]
    rw [Finset.sum_congr rfl fun a _ ↦ hstep a, Finset.sum_sub_distrib]
    let S2 : FormalBRSTSeries A n m :=
      ∑ a : Fin m, ∑ b : Fin m, varC a * varC b * (∑ k : Fin (n + m), D b k * partialX k (D a l))
    have h2S2 : S2 + S2 =
        -∑ a : Fin m, ∑ b : Fin m,
          varC a * varC b * (∑ c : Fin m, fStruct a b c • D c l) := by
      have hswap : S2 =
          -∑ a : Fin m, ∑ b : Fin m,
            varC a * varC b * (∑ k : Fin (n + m), D a k * partialX k (D b l)) := by
        dsimp only [S2]
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hanti : (varC b : FormalBRSTSeries A n m) * varC a = -(varC a * varC b) :=
          anticommute_of_mem_paritySubmodule_one
            (varC_mem_paritySubmodule_one b) (varC_mem_paritySubmodule_one a)
        rw [hanti, neg_mul]
      conv_lhs => arg 1; rw [hswap]
      dsimp only [S2]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← hAct' a b l, Finset.sum_sub_distrib, mul_sub]
      abel
    have hS2_eq : S2 = ∑ c : Fin m, brstQC fStruct D (varC c) * D c l := by
      have hhalf_S2 : halfSeries * (S2 + S2) = S2 := by
        have h2 : S2 + S2 = (2 : A) • S2 := by
          have h2eq : (2 : A) = 1 + 1 := by norm_num
          rw [h2eq, add_smul, one_smul]
        rw [h2, halfSeries_def, ← algebraMap_eq_ofCoeff, ← Algebra.smul_def, smul_smul,
          halfCoeff_mul_two, one_smul]
      rw [← hhalf_S2, h2S2, mul_neg, ← neg_mul]
      simp_rw [brstQC_varC]
      let H : Fin m → Fin m → Fin m → FormalBRSTSeries A n m := fun a b c ↦
        (-halfSeries) * (ofCoeff (fStruct a b c) * varC a * varC b) * D c l
      have hlhs : (-halfSeries) *
          (∑ a : Fin m, ∑ b : Fin m, varC a * varC b * ∑ c : Fin m, fStruct a b c • D c l) =
          ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, H a b c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        dsimp only [H]
        rw [Algebra.smul_def, algebraMap_eq_ofCoeff]
        have hc2 : Commute (varC a * varC b : FormalBRSTSeries A n m) (ofCoeff (fStruct a b c)) :=
          (commute_of_mem_paritySubmodule_zero
            (ofCoeff_mem_paritySubmodule_zero (fStruct a b c)) _).symm
        calc (-halfSeries) * (varC a * varC b * (ofCoeff (fStruct a b c) * D c l))
            = (-halfSeries) * ((varC a * varC b * ofCoeff (fStruct a b c)) * D c l) := by
                simp only [mul_assoc]
          _ = (-halfSeries) * ((ofCoeff (fStruct a b c) * (varC a * varC b)) * D c l) := by
                rw [hc2.eq]
          _ = (-halfSeries) * (ofCoeff (fStruct a b c) * varC a * varC b) * D c l := by
                simp only [mul_assoc]
      have hrhs : (∑ c : Fin m,
          (-halfSeries * ∑ a : Fin m, ∑ b : Fin m, ofCoeff (fStruct a b c) * varC a * varC b) *
            D c l) =
          ∑ c : Fin m, ∑ a : Fin m, ∑ b : Fin m, H a b c := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hlhs, hrhs]
      calc (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, H a b c)
          = ∑ a : Fin m, ∑ c : Fin m, ∑ b : Fin m, H a b c :=
              Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ c : Fin m, ∑ a : Fin m, ∑ b : Fin m, H a b c := Finset.sum_comm
    change (∑ a : Fin m, brstQC fStruct D (varC a) * D a l) - S2 = 0
    rw [hS2_eq, sub_self]
  have hQ2_ghost : ∀ u : GhostAlgebra A m, Q (Q (ofGhost u)) = 0 := by
    intro u
    induction u using CliffordAlgebra.left_induction with
    | algebraMap r =>
      have h : (ofGhost (algebraMap A (GhostAlgebra A m) r) : FormalBRSTSeries A n m) =
          ofCoeff r := by simp [ofGhost_def, ofCoeff_def]
      rw [h]
      dsimp only [Q]
      rw [brstQC_ofCoeff, map_zero]
    | add x y hx hy =>
      have h : (ofGhost (x + y) : FormalBRSTSeries A n m) = ofGhost x + ofGhost y := by
        rw [ofGhost_def, monomial_add, ← ofGhost_def, ← ofGhost_def]
      rw [h, map_add, map_add, hx, hy, add_zero]
    | ι_mul x v hx =>
      have hv : v = ∑ i : Fin (m + m), v i • ghostGenBasis A m i := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply, ghostGenBasis_apply]
      have hι : (ofGhost (CliffordAlgebra.ι (0 : QuadraticForm A (Fin (m + m) → A)) v) :
          FormalBRSTSeries A n m) =
          (∑ a : Fin m, v (Fin.castAdd m a) • (varC a : FormalBRSTSeries A n m)) +
          (∑ b : Fin m, v (Fin.natAdd m b) • (varCBar b : FormalBRSTSeries A n m)) := by
        conv_lhs => rw [hv, map_sum, Fin.sum_univ_add]
        rw [ofGhost_def, monomial_add, ← ofGhost_def, ← ofGhost_def,
          ofGhost_fin_sum, ofGhost_fin_sum]
        congr 1
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_smul, ofGhost_smul, ← ghostC_eq_iota_basis, ← varC_def]
        · refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [map_smul, ofGhost_smul, ← ghostCBar_eq_iota_basis, ← varCBar_def]
      have hQ2_ι : Q (Q (ofGhost (CliffordAlgebra.ι 0 v))) = 0 := by
        rw [hι, map_add, map_add, map_sum, map_sum, map_sum, map_sum]
        have h1 : (∑ a : Fin m, Q (Q (v (Fin.castAdd m a) • varC a))) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by
            rw [LinearMap.map_smul, LinearMap.map_smul, hQ2_varC a, smul_zero]
        have h2 : (∑ b : Fin m, Q (Q (v (Fin.natAdd m b) • varCBar b))) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by
            rw [LinearMap.map_smul, LinearMap.map_smul]
            dsimp only [Q]
            rw [brstQC_varCBar, map_zero, smul_zero]
        rw [h1, h2, add_zero]
      change Q (Q (ofGhost (CliffordAlgebra.ι 0 v * x))) = 0
      rw [← ofGhost_mul, hQ2_mul, hQ2_ι, hx, zero_mul, mul_zero, add_zero]
  have hQ2_monom_h : ∀ α : ℤ, Q (Q (monomial (α, 0) 1)) = 0 := by
    intro α
    induction α using Int.induction_on with
    | zero =>
      have h0 : (monomial (0, 0) 1 : FormalBRSTSeries A n m) = 1 := rfl
      rw [h0]; dsimp only [Q]; rw [brstQC_one, map_zero]
    | succ k ih =>
      have hstep : (monomial ((k : ℤ) + 1, 0) 1 : FormalBRSTSeries A n m) =
          varH * monomial (k, 0) 1 := by
        rw [varH_def, monomial_mul_monomial, mul_one]
        congr 1; ext <;> [(dsimp; omega); simp]
      rw [hstep, hQ2_mul, ih, mul_zero, add_zero]
      dsimp only [Q]; rw [brstQC_varH, map_zero, zero_mul]
    | pred k ih =>
      have hstep : (monomial (-(k : ℤ) - 1, 0) 1 : FormalBRSTSeries A n m) =
          varHInv * monomial (-(k : ℤ), 0) 1 := by
        rw [varHInv_def, monomial_mul_monomial, mul_one]
        congr 1; ext <;> [(dsimp; omega); simp]
      rw [hstep, hQ2_mul, ih, mul_zero, add_zero]
      dsimp only [Q]; rw [brstQC_varHInv, map_zero, zero_mul]
  have hQ2_prod_X : ∀ {N : ℕ} (s : Fin N → Fin (n + m)),
      Q (Q ((List.ofFn fun i : Fin N ↦ (varX (s i) : FormalBRSTSeries A n m)).prod)) = 0 := by
    intro N
    induction N with
    | zero =>
      intro s
      rw [List.ofFn_zero, List.prod_nil]
      dsimp only [Q]; rw [brstQC_one, map_zero]
    | succ N ih =>
      intro s
      have ih' := ih (fun i ↦ s i.succ)
      rw [List.ofFn_succ, List.prod_cons, hQ2_mul, hQ2_varX (s 0), ih',
        zero_mul, mul_zero, add_zero]
  have hQ2_monom : ∀ (idx : BosonIndex n m) (u : GhostAlgebra A m),
      Q (Q (monomial idx u)) = 0 := by
    rintro ⟨α, β⟩ u
    let Pβ := (List.ofFn fun i : Fin (finsuppList β).length ↦
      (varX (finsuppCoords β i) : FormalBRSTSeries A n m)).prod
    have hPβ : Pβ = monomial (0, β) 1 := by
      dsimp only [Pβ]
      rw [prod_varX_eq_monomial, coordsToFinsupp_finsuppCoords]
    have hdecomp : (monomial (α, β) u : FormalBRSTSeries A n m) =
        monomial (α, 0) 1 * Pβ * ofGhost u := by
      rw [hPβ, ofGhost_def, monomial_mul_monomial, monomial_mul_monomial, mul_one, one_mul]
      congr 1; ext <;> simp
    rw [hdecomp, hQ2_mul, hQ2_mul, hQ2_monom_h α, hQ2_prod_X (finsuppCoords β), hQ2_ghost u,
      zero_mul, mul_zero, add_zero, zero_mul, mul_zero, add_zero]
  obtain ⟨s, hs⟩ := exists_filtration_shift_brstQC fStruct D
  ext idx
  let d : ℤ := bosonDeg idx + 2 * max 0 s
  have hsplit : θ = truncSeries d θ + (θ - truncSeries d θ) := by abel
  have htrunc0 : Q (Q (truncSeries d θ)) = 0 := by
    rw [truncSeries_def, map_sum, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ hQ2_monom j (θ.coeff j)
  have hrem_mem : Q (Q (θ - truncSeries d θ)) ∈ filtrationSubmodule (d + 1 - s - s) :=
    hs (d + 1 - s) (hs (d + 1) (sub_truncSeries_mem_filtrationSubmodule d θ))
  have hrem0 : (Q (Q (θ - truncSeries d θ))).coeff idx = 0 := by
    by_contra hne
    have hd := mem_filtrationSubmodule_iff.mp hrem_mem idx hne
    omega
  change (Q (Q θ)).coeff idx = 0
  rw [hsplit, map_add, map_add, htrunc0, zero_add, hrem0]

omit [Algebra ℂ A] in
/-- **Definition 4.12**: Koszul--de Rham odd derivation $Q_D$ on `FormalBRSTSeries A n m` for
even, ghost-independent coefficients $M_a$:
$$Q_D(\theta) = \sum_{a=1}^m M_a \, \iota_{\partial / \partial \bar{c}_a}(\theta).$$ -/
noncomputable def brstQD
    (M : Fin m → FormalBRSTSeries A n m) :
    FormalBRSTSeries A n m →ₗ[A] FormalBRSTSeries A n m where
  toFun θ := ∑ a : Fin m, M a * liftContractCBar a θ
  map_add' θ₁ θ₂ := by
    simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' r θ := by
    simp only [LinearMap.map_smul, mul_smul_comm, Finset.smul_sum, RingHom.id_apply]

omit [Algebra ℂ A] in
theorem brstQD_apply (M : Fin m → FormalBRSTSeries A n m) (θ : FormalBRSTSeries A n m) :
    brstQD M θ = ∑ a : Fin m, M a * liftContractCBar a θ := by rfl

omit [Algebra ℂ A] in
/-- Action of $Q_D$ on any pure-bosonic formal series $g$: $Q_D(g) = 0$. -/
theorem brstQD_of_isPureBosonic (M : Fin m → FormalBRSTSeries A n m)
    {g : FormalBRSTSeries A n m} (hg : IsPureBosonic g) :
    brstQD M g = 0 := by
  rw [brstQD_apply]
  exact Finset.sum_eq_zero fun a _ ↦ by
    rw [liftContractCBar_eq_zero_of_isPureBosonic a hg, mul_zero]

omit [Algebra ℂ A] in
@[simp]
theorem brstQD_ofCoeff (M : Fin m → FormalBRSTSeries A n m) (r : A) :
    brstQD M (ofCoeff r) = 0 :=
  brstQD_of_isPureBosonic M (isPureBosonic_ofCoeff r)

omit [Algebra ℂ A] in
@[simp]
theorem brstQD_one (M : Fin m → FormalBRSTSeries A n m) :
    brstQD M 1 = 0 := by
  rw [one_eq_ofCoeff_one, brstQD_ofCoeff]

omit [Algebra ℂ A] in
@[simp]
theorem brstQD_varH (M : Fin m → FormalBRSTSeries A n m) :
    brstQD M varH = 0 :=
  brstQD_of_isPureBosonic M isPureBosonic_varH

omit [Algebra ℂ A] in
@[simp]
theorem brstQD_varHInv (M : Fin m → FormalBRSTSeries A n m) :
    brstQD M varHInv = 0 :=
  brstQD_of_isPureBosonic M isPureBosonic_varHInv

omit [Algebra ℂ A] in
/-- **Definition 4.12 on $X^k$**: $Q_D(X^k) = 0$. -/
@[simp]
theorem brstQD_varX (M : Fin m → FormalBRSTSeries A n m) (k : Fin (n + m)) :
    brstQD M (varX k) = 0 :=
  brstQD_of_isPureBosonic M (isPureBosonic_varX k)

omit [Algebra ℂ A] in
/-- **Definition 4.12 on $c^a$**: $Q_D(c^a) = 0$. -/
@[simp]
theorem brstQD_varC (M : Fin m → FormalBRSTSeries A n m) (a : Fin m) :
    brstQD M (varC a) = 0 := by
  rw [brstQD_apply]
  simp

omit [Algebra ℂ A] in
/-- **Definition 4.12 on $\bar{c}_a$**: $Q_D(\bar{c}_a) = M_a$. -/
@[simp]
theorem brstQD_varCBar (M : Fin m → FormalBRSTSeries A n m) (a : Fin m) :
    brstQD M (varCBar a) = M a := by
  rw [brstQD_apply]
  simp

omit [Algebra ℂ A] in
/-- **Definition 4.12 graded Leibniz rule**: When $M_a \in R_0$ are even,
$Q_D(\alpha \beta) = Q_D(\alpha)\beta + (-1)^{|\alpha|} \alpha Q_D(\beta)$. -/
theorem brstQD_mul {M : Fin m → FormalBRSTSeries A n m}
    (hM : ∀ a, M a ∈ paritySubmodule 0) (α β : FormalBRSTSeries A n m) :
    brstQD M (α * β) = brstQD M α * β + seriesInvolute α * brstQD M β := by
  rw [brstQD_apply, brstQD_apply, brstQD_apply, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcomm : Commute (M a) (seriesInvolute α) :=
    commute_of_mem_paritySubmodule_zero (hM a) (seriesInvolute α)
  rw [liftContractCBar_mul, mul_add, mul_assoc (M a) (liftContractCBar a α) β,
    ← mul_assoc (M a) (seriesInvolute α), hcomm.eq]
  simp only [mul_assoc]

omit [Algebra ℂ A] in
/-- Homogeneous form of the graded Leibniz rule for $Q_D$ (`Definition 4.12`). -/
theorem brstQD_mul_of_mem_paritySubmodule {M : Fin m → FormalBRSTSeries A n m}
    (hM : ∀ a, M a ∈ paritySubmodule 0) {p : ZMod 2}
    {α : FormalBRSTSeries A n m} (hα : α ∈ paritySubmodule p) (β : FormalBRSTSeries A n m) :
    brstQD M (α * β) =
      brstQD M α * β + ((-1 : ℤ) ^ p.val) • (α * brstQD M β) := by
  rw [brstQD_mul hM α β]
  rcases Superalgebra.eq_zero_or_eq_one p with rfl | rfl
  · rw [seriesInvolute_eq_self_of_mem_paritySubmodule_zero hα]
    simp
  · have hval : (1 : ZMod 2).val = 1 := rfl
    rw [seriesInvolute_eq_neg_of_mem_paritySubmodule_one hα, hval]
    simp [neg_mul]

omit [Algebra ℂ A] in
/-- Bounded filtration shift of `brstQD M` for arbitrary `M`. -/
theorem exists_filtration_shift_brstQD (M : Fin m → FormalBRSTSeries A n m) :
    ∃ s : ℤ, ∀ (l : ℤ) {r : FormalBRSTSeries A n m},
      r ∈ filtrationSubmodule l → brstQD M r ∈ filtrationSubmodule (l - s) := by
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨0, fun l {r} _ ↦ ?_⟩
    have h0 : brstQD M r = 0 := by rw [brstQD_apply]; simp
    rw [h0]
    exact (filtrationSubmodule _).zero_mem
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hne_univ : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    let dMin : ℤ := Finset.univ.inf' hne_univ (fun a ↦ minDeg (M a))
    refine ⟨-min 0 dMin, fun l {r} hr ↦ ?_⟩
    rw [brstQD_apply]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    have hMa : M a ∈ filtrationSubmodule dMin :=
      filtrationSubmodule_antitone
        (Finset.inf'_le _ (Finset.mem_univ a))
        (self_mem_filtrationSubmodule_minDeg (M a))
    have h1 := mul_mem_filtrationSubmodule hMa (liftContractCBar_mem_filtrationSubmodule a hr)
    exact filtrationSubmodule_antitone (by omega) h1

omit [Algebra ℂ A] in
/-- Exponential chain rule $Q_D(\exp(\theta)) = \exp(\theta) Q_D(\theta)$ for even
$\theta \in F_1$. -/
theorem brstQD_expSeries [Algebra ℚ A] {M : Fin m → FormalBRSTSeries A n m}
    (hM : ∀ a, M a ∈ paritySubmodule 0)
    {θ : FormalBRSTSeries A n m} (hθ : θ ∈ filtrationSubmodule 1)
    (heven : θ ∈ paritySubmodule 0) :
    brstQD M (expSeries θ) = expSeries θ * brstQD M θ := by
  obtain ⟨s, hs⟩ := exists_filtration_shift_brstQD M
  exact oddDeriv_expSeries (brstQD M) s hs (brstQD_mul hM) hθ heven

/-- **Remark 4.13**: Nilpotency $Q_D^2 = 0$ on all of $R$ whenever $M_a$ are pure-bosonic
(ghost-independent and even). -/
theorem brstQD_sq_eq_zero {M : Fin m → FormalBRSTSeries A n m}
    (hM : ∀ a, IsPureBosonic (M a)) (θ : FormalBRSTSeries A n m) :
    brstQD M (brstQD M θ) = 0 := by
  have hM_even : ∀ a, M a ∈ paritySubmodule 0 := fun a ↦
    isPureBosonic_mem_paritySubmodule_zero (hM a)
  let S : FormalBRSTSeries A n m :=
    ∑ a : Fin m, ∑ b : Fin m, M a * M b * liftContractCBar a (liftContractCBar b θ)
  have hS_eq : brstQD M (brstQD M θ) = S := by
    rw [brstQD_apply, brstQD_apply]
    dsimp only [S]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [liftContractCBar_mul, liftContractCBar_eq_zero_of_isPureBosonic a (hM b),
      zero_mul, zero_add, seriesInvolute_eq_self_of_mem_paritySubmodule_zero (hM_even b),
      mul_assoc]
  have h2S : S + S = 0 := by
    have hswap : S =
        ∑ a : Fin m, ∑ b : Fin m, M a * M b * liftContractCBar b (liftContractCBar a θ) := by
      dsimp only [S]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [(commute_of_mem_paritySubmodule_zero (hM_even b) (M a)).eq]
    conv_lhs => arg 2; rw [hswap]
    dsimp only [S]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [← mul_add, liftContractCBar_anticomm a b θ, mul_zero]
  rw [hS_eq]
  have hhalf : halfSeries * (S + S) = S := by
    have h2 : S + S = (2 : A) • S := by
      have h2eq : (2 : A) = 1 + 1 := by norm_num
      rw [h2eq, add_smul, one_smul]
    rw [h2, halfSeries_def, ← algebraMap_eq_ofCoeff, ← Algebra.smul_def, smul_smul,
      halfCoeff_mul_two, one_smul]
  rw [← hhalf, h2S, mul_zero]

end BRSTOperators

end Papers.arxiv_2609_05872
