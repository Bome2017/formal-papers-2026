module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Treschev \\ Steklov Mathematical
   Institute of Russian Academy of Sciences, "Combinatorics of Hamiltonian Normal Forms",
   arXiv:2605.02839 (v2), https://arxiv.org/abs/2605.02839, DOI:
   https://doi.org/10.1134/s1560354726050035. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2605_02839.Defs

/-!
# One Degree of Freedom: Averaging, Functional $S[H]$, and Infinitesimal Invariance

This module formalizes Section 2.1 and Section 3.3 of
D. Treschev, *Combinatorics of Hamiltonian Normal Forms* (`arXiv:2605.02839`):

- The one-degree-of-freedom ($n = 1$) phase-space monomials $x^p y^q$, frequency vector
  $\lambda \in \mathbb{C}^1$, and averaging functional
  $\langle G \rangle = \sum_{\alpha \ge 2} G_{\alpha\alpha} w^\alpha$ (equation (2.1)).
- Algebraic identities (equation (3.3)) relating $\mathcal{A}$, $\mathcal{B}$,
  $\mathcal{D}$, and $\langle \cdot \rangle$.
- Lemma 3.1:
  $\langle \{\mathcal{B} G', G''\} \rangle = -\lambda^{-1} \partial_w (\langle G' G'' \rangle -
  \langle G' \rangle \langle G'' \rangle)$.
- The nonlinear functional $S[H] = \sum_{m=1}^\infty \frac{(-1)^{m-1}}{\lambda^{m-1} m!}
  \partial_w^{m-1} \langle H_*^m \rangle$ (equation (2.3)) and explicit formula
  for $S_2$ (Section 2.1 display, `hamcomb05.tex:264`).
- Infinitesimal Lie variation of $S[H]$ along a formal Hamiltonian generator $F \in \mathcal{F}$
  (`lieVariation_opS_eq_zero`), used to prove Theorem 4, Corollary 3.1,
  Theorem 1 in `OneDofNormalForm.lean`, equation (2.4) in `OneDofInversion.lean`, and Lemma 2.1
  in `OneDofTimeAverage.lean`.
-/

namespace Papers.arxiv_2605_02839

open scoped BigOperators
open MvPowerSeries

public section

/-! ## 1. One-Degree-of-Freedom Phase Space and Averaging Operator $\langle G \rangle$ -/

/-- Phase-space multi-index $(p, q) \in \mathbb{N} \times \mathbb{N}$ for $n = 1$ degree of
freedom, representing the monomial $x^p y^q$. -/
noncomputable def monom1 (p q : ℕ) : PhaseVar 1 →₀ ℕ :=
  phaseMultiIndex (fun _ => p) (fun _ => q)

/-- Frequency vector $\lambda \in \mathbb{C}^1$ for $n = 1$ degree of freedom. -/
def lam1 (lam : ℂ) : Fin 1 → ℂ :=
  fun _ => lam

@[simp]
theorem lam1_apply (lam : ℂ) (j : Fin 1) : lam1 lam j = lam := by
  rfl

@[simp]
theorem monom1_inl (p q : ℕ) (j : Fin 1) :
    monom1 p q (Sum.inl j) = p := by
  simp [monom1]

@[simp]
theorem monom1_inr (p q : ℕ) (j : Fin 1) :
    monom1 p q (Sum.inr j) = q := by
  simp [monom1]

@[simp]
theorem monom1_zero : monom1 0 0 = 0 := by
  ext v
  rcases v with j | j <;> simp

@[simp]
theorem monom1_add (p₁ q₁ p₂ q₂ : ℕ) :
    monom1 (p₁ + p₂) (q₁ + q₂) = monom1 p₁ q₁ + monom1 p₂ q₂ := by
  ext v
  rcases v with j | j <;> simp

theorem monom1_inj {p₁ q₁ p₂ q₂ : ℕ} :
    monom1 p₁ q₁ = monom1 p₂ q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ := by
  constructor
  · intro h
    have h1 := DFunLike.congr_fun h (Sum.inl 0)
    have h2 := DFunLike.congr_fun h (Sum.inr 0)
    simpa using And.intro h1 h2
  · rintro ⟨rfl, rfl⟩
    rfl

theorem eq_monom1 (d : PhaseVar 1 →₀ ℕ) :
    d = monom1 (d (Sum.inl 0)) (d (Sum.inr 0)) := by
  ext v
  rcases v with j | j
  · rw [Subsingleton.elim j 0, monom1_inl]
  · rw [Subsingleton.elim j 0, monom1_inr]

theorem single_inl_eq_monom1 (k : ℕ) :
    Finsupp.single (Sum.inl (0 : Fin 1) : PhaseVar 1) k = monom1 k 0 := by
  ext v
  rcases v with j | j
  · rw [Subsingleton.elim j 0, monom1_inl, Finsupp.single_eq_same]
  · rw [monom1_inr, Finsupp.single_eq_of_ne]
    simp

theorem single_inr_eq_monom1 (k : ℕ) :
    Finsupp.single (Sum.inr (0 : Fin 1) : PhaseVar 1) k = monom1 0 k := by
  ext v
  rcases v with j | j
  · rw [monom1_inl, Finsupp.single_eq_of_ne]
    simp
  · rw [Subsingleton.elim j 0, monom1_inr, Finsupp.single_eq_same]

@[simp]
theorem totalDeg_monom1 (p q : ℕ) :
    totalDeg (monom1 p q) = p + q := by
  simp [monom1, totalDeg_phaseMultiIndex, multiIndexNorm_def]

@[simp]
theorem freqPairing_monom1 (lam : ℂ) (p q : ℕ) :
    freqPairing (lam1 lam) (monom1 p q) = ((p : ℂ) - (q : ℂ)) * lam := by
  simp [monom1, lam1, freqPairing_phaseMultiIndex]

theorem freqPairing_monom1_eq_zero_iff {lam : ℂ} (hlam : lam ≠ 0) (p q : ℕ) :
    freqPairing (lam1 lam) (monom1 p q) = 0 ↔ p = q := by
  rw [freqPairing_monom1, mul_eq_zero, or_iff_left hlam, sub_eq_zero, Nat.cast_inj]

/-- The one-degree-of-freedom averaging operator $\langle G \rangle = \sum_{\alpha} G_{\alpha\alpha}
w^\alpha \in \mathbb{C}\llbracket w \rrbracket$ (equation (2.1)). -/
noncomputable def aver1dof : FormalSeries 1 →ₗ[ℂ] PowerSeries ℂ where
  toFun G := PowerSeries.mk fun k => coeff (monom1 k k) G
  map_add' G₁ G₂ := by
    ext k
    simp
  map_smul' c G := by
    ext k
    simp

@[simp]
theorem coeff_aver1dof (k : ℕ) (G : FormalSeries 1) :
    PowerSeries.coeff k (aver1dof G) = coeff (monom1 k k) G := by
  simp [aver1dof]

theorem coeff_aver1dof_zero_of_mem_higherOrderSeries {G : FormalSeries 1}
    (hG : G ∈ HigherOrderSeries 1) :
    PowerSeries.coeff 0 (aver1dof G) = 0 := by
  rw [coeff_aver1dof]
  rw [mem_higherOrderSeries_iff] at hG
  apply hG
  simp

theorem coeff_aver1dof_one_of_mem_higherOrderSeries {G : FormalSeries 1}
    (hG : G ∈ HigherOrderSeries 1) :
    PowerSeries.coeff 1 (aver1dof G) = 0 := by
  rw [coeff_aver1dof]
  rw [mem_higherOrderSeries_iff] at hG
  apply hG
  simp

/-! ### Equation (3.3): Operator Identities in 1DOF -/

theorem opA_comp_opD_1dof (lam : ℂ) (F : FormalSeries 1) :
    opA (lam1 lam) (opD (lam1 lam) F) = 0 := by
  ext d
  simp only [coeff_opA, coeff_opD, map_zero]
  split_ifs with h
  · simp [h]
  · rfl

theorem opD_comp_opA_1dof (lam : ℂ) (F : FormalSeries 1) :
    opD (lam1 lam) (opA (lam1 lam) F) = 0 := by
  ext d
  simp only [coeff_opD, coeff_opA, map_zero]
  split_ifs with h
  · simp [h]
  · simp

theorem opA_comp_opB_1dof (lam : ℂ) (F : FormalSeries 1) :
    opA (lam1 lam) (opB (lam1 lam) F) = 0 := by
  ext d
  simp only [coeff_opA, coeff_opB, map_zero]
  split_ifs with h <;> rfl

theorem opB_comp_opA_1dof (lam : ℂ) (F : FormalSeries 1) :
    opB (lam1 lam) (opA (lam1 lam) F) = 0 := by
  ext d
  simp only [coeff_opB, coeff_opA, map_zero]
  split_ifs with h
  · rfl
  · simp

theorem opD_comp_opB_1dof (lam : ℂ) (F : FormalSeries 1) :
    opD (lam1 lam) (opB (lam1 lam) F) = F - opA (lam1 lam) F := by
  ext d
  simp only [coeff_opD, coeff_opB, map_sub, coeff_opA]
  split_ifs with h
  · simp
  · rw [mul_div_cancel₀ _ h, sub_zero]

theorem opB_comp_opD_1dof (lam : ℂ) (F : FormalSeries 1) :
    opB (lam1 lam) (opD (lam1 lam) F) = F - opA (lam1 lam) F := by
  ext d
  simp only [coeff_opB, coeff_opD, map_sub, coeff_opA]
  split_ifs with h
  · simp
  · rw [mul_div_cancel_left₀ _ h, sub_zero]

theorem opA_add_opB_opD_1dof (lam : ℂ) (F : FormalSeries 1) :
    opA (lam1 lam) F + opB (lam1 lam) (opD (lam1 lam) F) = F := by
  rw [opB_comp_opD_1dof, add_sub_cancel]

theorem coeff_opA_monom1 {lam : ℂ} (hlam : lam ≠ 0) (F : FormalSeries 1) (p q : ℕ) :
    coeff (monom1 p q) (opA (lam1 lam) F) =
      if p = q then PowerSeries.coeff p (aver1dof F) else 0 := by
  by_cases hpq : p = q
  · subst hpq
    simp [coeff_opA, freqPairing_monom1]
  · have hfreq : freqPairing (lam1 lam) (monom1 p q) ≠ 0 := by
      rwa [Ne, freqPairing_monom1_eq_zero_iff hlam]
    simp only [coeff_opA, hfreq, hpq, ↓reduceIte]

@[simp]
theorem aver1dof_opA (lam : ℂ) (G : FormalSeries 1) :
    aver1dof (opA (lam1 lam) G) = aver1dof G := by
  ext k
  simp [coeff_opA, freqPairing_monom1]

@[simp]
theorem aver1dof_opB (lam : ℂ) (G : FormalSeries 1) :
    aver1dof (opB (lam1 lam) G) = 0 := by
  ext k
  simp [coeff_opB, freqPairing_monom1]

@[simp]
theorem aver1dof_opD (lam : ℂ) (G : FormalSeries 1) :
    aver1dof (opD (lam1 lam) G) = 0 := by
  ext k
  simp [coeff_opD, freqPairing_monom1]

theorem opA_mem_higherOrderSeries_1dof (lam : ℂ) {F : FormalSeries 1}
    (hF : F ∈ HigherOrderSeries 1) :
    opA (lam1 lam) F ∈ HigherOrderSeries 1 := by
  rw [mem_higherOrderSeries_iff] at hF ⊢
  intro d hd
  rw [coeff_opA, hF d hd, ite_self]

theorem opB_mem_higherOrderSeries_1dof (lam : ℂ) {F : FormalSeries 1}
    (hF : F ∈ HigherOrderSeries 1) :
    opB (lam1 lam) F ∈ HigherOrderSeries 1 := by
  rw [mem_higherOrderSeries_iff] at hF ⊢
  intro d hd
  rw [coeff_opB, hF d hd, zero_div, ite_self]

theorem opD_mem_higherOrderSeries_1dof (lam : ℂ) {F : FormalSeries 1}
    (hF : F ∈ HigherOrderSeries 1) :
    opD (lam1 lam) F ∈ HigherOrderSeries 1 := by
  rw [mem_higherOrderSeries_iff] at hF ⊢
  intro d hd
  rw [coeff_opD, hF d hd, mul_zero]

/-! ## 2. Lemma 3.1: Averaged Poisson Bracket Identity -/

/-- Formal derivative $\partial_w$ on univariate formal power series $\mathbb{C}\llbracket w
\rrbracket$. -/
noncomputable def derivW : PowerSeries ℂ →ₗ[ℂ] PowerSeries ℂ where
  toFun f := PowerSeries.mk fun k => ((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) f
  map_add' f g := by
    ext k
    simp [mul_add]
  map_smul' c f := by
    ext k
    simp [mul_left_comm]

@[simp]
theorem coeff_derivW (k : ℕ) (f : PowerSeries ℂ) :
    PowerSeries.coeff k (derivW f) = ((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) f := by
  simp [derivW]

theorem coeff_monom1_mul (p q : ℕ) (F G : FormalSeries 1) :
    coeff (monom1 p q) (F * G) =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        coeff (monom1 a b) F * coeff (monom1 (p - a) (q - b)) G := by
  rw [MvPowerSeries.coeff_mul, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun ab _ => (monom1 ab.1 ab.2, monom1 (p - ab.1) (q - ab.2)))
    ?_ ?_ ?_ ?_
  · intro ab hab
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rw [Finset.mem_range, Nat.lt_succ_iff] at ha hb
    rw [Finset.mem_antidiagonal, ← monom1_add, Nat.add_sub_of_le ha, Nat.add_sub_of_le hb]
  · intro ab₁ _ ab₂ _ h
    have h1 : monom1 ab₁.1 ab₁.2 = monom1 ab₂.1 ab₂.2 := congrArg Prod.fst h
    rcases monom1_inj.mp h1 with ⟨ha, hb⟩
    exact Prod.ext ha hb
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx
    let a := x.1 (Sum.inl 0)
    let b := x.1 (Sum.inr 0)
    have ha_eq : a + x.2 (Sum.inl 0) = p := by
      have h := DFunLike.congr_fun hx (Sum.inl 0)
      simpa [a] using h
    have hb_eq : b + x.2 (Sum.inr 0) = q := by
      have h := DFunLike.congr_fun hx (Sum.inr 0)
      simpa [b] using h
    refine ⟨(a, b), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    · apply Prod.ext
      · exact (eq_monom1 x.1).symm
      · have hx2 := eq_monom1 x.2
        have h2a : x.2 (Sum.inl 0) = p - a := by omega
        have h2b : x.2 (Sum.inr 0) = q - b := by omega
        rw [h2a, h2b] at hx2
        exact hx2.symm
  · intro ab _
    rfl

theorem coeff_monom1_pderivX (p q : ℕ) (F : FormalSeries 1) :
    coeff (monom1 p q) (pderivX 0 F) = coeff (monom1 (p + 1) q) F * ((p : ℂ) + 1) := by
  rw [coeff_pderivX, single_inl_eq_monom1, ← monom1_add, add_zero, monom1_inl]

theorem coeff_monom1_pderivY (p q : ℕ) (F : FormalSeries 1) :
    coeff (monom1 p q) (pderivY 0 F) = coeff (monom1 p (q + 1)) F * ((q : ℂ) + 1) := by
  rw [coeff_pderivY, single_inr_eq_monom1, ← monom1_add, add_zero, monom1_inr]

theorem poissonBracket_1dof (F₁ F₂ : FormalSeries 1) :
    poissonBracket F₁ F₂ = pderivY 0 F₁ * pderivX 0 F₂ - pderivX 0 F₁ * pderivY 0 F₂ := by
  rw [poissonBracket_def, Fin.sum_univ_one]

theorem coeff_aver1dof_poissonBracket (k : ℕ) (F₁ F₂ : FormalSeries 1) :
    PowerSeries.coeff k (aver1dof (poissonBracket F₁ F₂)) =
      ∑ a ∈ Finset.range (k + 2), ∑ b ∈ Finset.range (k + 2),
        coeff (monom1 a b) F₁ * coeff (monom1 (k + 1 - a) (k + 1 - b)) F₂ *
          (-(((k + 1 : ℕ) : ℂ) * ((a : ℂ) - (b : ℂ)))) := by
  rw [coeff_aver1dof, poissonBracket_1dof, map_sub, coeff_monom1_mul, coeff_monom1_mul]
  have h1 :
      (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1),
        coeff (monom1 a b) (pderivY 0 F₁) * coeff (monom1 (k - a) (k - b)) (pderivX 0 F₂)) =
      ∑ a ∈ Finset.range (k + 2), ∑ b ∈ Finset.range (k + 2),
        coeff (monom1 a b) F₁ * coeff (monom1 (k + 1 - a) (k + 1 - b)) F₂ *
          ((b : ℂ) * ((k + 1 - a : ℕ) : ℂ)) := by
    have h_outer :
        (∑ a ∈ Finset.range (k + 2), ∑ b ∈ Finset.range (k + 2),
          coeff (monom1 a b) F₁ * coeff (monom1 (k + 1 - a) (k + 1 - b)) F₂ *
            ((b : ℂ) * ((k + 1 - a : ℕ) : ℂ))) =
        ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 2),
          coeff (monom1 a b) F₁ * coeff (monom1 (k + 1 - a) (k + 1 - b)) F₂ *
            ((b : ℂ) * ((k + 1 - a : ℕ) : ℂ)) := by
      rw [Finset.sum_range_succ]
      simp
    rw [h_outer]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at ha
    rw [Finset.sum_range_succ' (fun b =>
      coeff (monom1 a b) F₁ * coeff (monom1 (k + 1 - a) (k + 1 - b)) F₂ *
        ((b : ℂ) * ((k + 1 - a : ℕ) : ℂ)))]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [coeff_monom1_pderivY, coeff_monom1_pderivX]
    have hka : k - a + 1 = k + 1 - a := by omega
    have hkb : k + 1 - (b + 1) = k - b := by omega
    have hka_cast : ((k + 1 - a : ℕ) : ℂ) = ((k - a : ℕ) : ℂ) + 1 := by
      rw [← hka, Nat.cast_add, Nat.cast_one]
    rw [hka, hkb, hka_cast]
    push_cast
    ring
  have h2 :
      (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1),
        coeff (monom1 a b) (pderivX 0 F₁) * coeff (monom1 (k - a) (k - b)) (pderivY 0 F₂)) =
      ∑ a ∈ Finset.range (k + 2), ∑ b ∈ Finset.range (k + 2),
        coeff (monom1 a b) F₁ * coeff (monom1 (k + 1 - a) (k + 1 - b)) F₂ *
          ((a : ℂ) * ((k + 1 - b : ℕ) : ℂ)) := by
    rw [Finset.sum_range_succ' (fun a =>
      ∑ b ∈ Finset.range (k + 2),
        coeff (monom1 a b) F₁ * coeff (monom1 (k + 1 - a) (k + 1 - b)) F₂ *
          ((a : ℂ) * ((k + 1 - b : ℕ) : ℂ)))]
    simp only [Nat.cast_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_range_succ (fun b =>
      coeff (monom1 (a + 1) b) F₁ * coeff (monom1 (k + 1 - (a + 1)) (k + 1 - b)) F₂ *
        (((a + 1 : ℕ) : ℂ) * ((k + 1 - b : ℕ) : ℂ)))]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hb
    rw [coeff_monom1_pderivX, coeff_monom1_pderivY]
    have hka : k + 1 - (a + 1) = k - a := by omega
    have hkb : k - b + 1 = k + 1 - b := by omega
    have hkb_cast : ((k + 1 - b : ℕ) : ℂ) = ((k - b : ℕ) : ℂ) + 1 := by
      rw [← hkb, Nat.cast_add, Nat.cast_one]
    rw [hka, hkb, hkb_cast]
    push_cast
    ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at ha hb
  have hka : ((k + 1 - a : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) - (a : ℂ) := by
    exact Nat.cast_sub ha
  have hkb : ((k + 1 - b : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) - (b : ℂ) := by
    exact Nat.cast_sub hb
  rw [hka, hkb]
  ring

/-- Equation on page 9, line 641: for any $F, G$ and $\lambda \ne 0$,
$\langle \{\mathcal{A} F, G\} \rangle = 0$. -/
@[simp]
theorem aver1dof_poissonBracket_opA_eq_zero {lam : ℂ} (hlam : lam ≠ 0)
    (F G : FormalSeries 1) :
    aver1dof (poissonBracket (opA (lam1 lam) F) G) = 0 := by
  ext k
  rw [coeff_aver1dof_poissonBracket, map_zero]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  rw [coeff_opA, freqPairing_monom1]
  split_ifs with h
  · have hab : (a : ℂ) - (b : ℂ) = 0 := (mul_eq_zero.mp h).resolve_right hlam
    simp [hab]
  · simp

/-- **Lemma 3.1** (`\label{lem:1dof}`, Section 3.3, page 9):
For any two formal power series $G', G'' \in \mathbb{C}\llbracket x, y \rrbracket$ and
$\lambda \ne 0$,
$$\langle \{\mathcal{B} G', G''\} \rangle =
  -\frac{1}{\lambda} \partial_w \bigl(\langle G' G'' \rangle -
    \langle G' \rangle \langle G'' \rangle\bigr).$$ -/
theorem lem_1dof {lam : ℂ} (hlam : lam ≠ 0) (G₁ G₂ : FormalSeries 1) :
    aver1dof (poissonBracket (opB (lam1 lam) G₁) G₂) =
      -(lam⁻¹) • derivW (aver1dof (G₁ * G₂) - aver1dof G₁ * aver1dof G₂) := by
  ext k
  rw [coeff_aver1dof_poissonBracket, map_smul, coeff_derivW, smul_eq_mul,
     map_sub, coeff_aver1dof, coeff_monom1_mul, PowerSeries.coeff_mul,
     Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hdiag :
      (∑ a ∈ Finset.range (k + 2),
        PowerSeries.coeff a (aver1dof G₁) * PowerSeries.coeff (k + 1 - a) (aver1dof G₂)) =
      ∑ a ∈ Finset.range (k + 2), ∑ b ∈ Finset.range (k + 2),
        if a = b then
          coeff (monom1 a b) G₁ * coeff (monom1 (k + 1 - a) (k + 1 - b)) G₂
        else 0 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h => False.elim (h ha),
      coeff_aver1dof, coeff_aver1dof]
  rw [hdiag, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_opB, freqPairing_monom1]
  by_cases hab : a = b
  · subst hab
    simp
  · have hsub : (a : ℂ) - (b : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne hab)
    have hfreq : ((a : ℂ) - (b : ℂ)) * lam ≠ 0 := mul_ne_zero hsub hlam
    rw [ite_eq_right_iff.mpr fun h => False.elim (hfreq h),
      ite_eq_right_iff.mpr fun h => False.elim (hab h), sub_zero]
    field_simp [hsub, hlam]

/-! ## 3. The Nonlinear Operator $S[H]$ and Explicit Formula for $S_2$ -/

theorem coeff_pow_eq_zero_of_totalDeg_lt {n : ℕ} {H : FormalSeries n}
    (hH : H ∈ HigherOrderSeries n) (m : ℕ) {d : PhaseVar n →₀ ℕ} (hd : totalDeg d < 3 * m) :
    coeff d (H ^ m) = 0 := by
  induction m generalizing d with
  | zero =>
    omega
  | succ m ih =>
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hdeg : totalDeg x.1 + totalDeg x.2 = totalDeg d := by
      rw [← totalDeg_add, hx]
    by_cases h1 : totalDeg x.1 < 3 * m
    · rw [ih h1, zero_mul]
    · have h2 : totalDeg x.2 < 3 := by omega
      rw [mem_higherOrderSeries_iff] at hH
      rw [hH x.2 h2, mul_zero]

theorem coeff_aver1dof_pow_eq_zero {H : FormalSeries 1} (hH : H ∈ HigherOrderSeries 1)
    (m k : ℕ) (hk : 2 * k < 3 * m) :
    PowerSeries.coeff k (aver1dof (H ^ m)) = 0 := by
  rw [coeff_aver1dof]
  apply coeff_pow_eq_zero_of_totalDeg_lt hH m
  rw [totalDeg_monom1]
  omega

theorem coeff_iterate_derivW_mul_factorial (r j : ℕ) (f : PowerSeries ℂ) :
    PowerSeries.coeff j ((derivW ^[r]) f) * (j.factorial : ℂ) =
      ((j + r).factorial : ℂ) * PowerSeries.coeff (j + r) f := by
  induction r generalizing j with
  | zero =>
    simp [mul_comm]
  | succ r ih =>
    rw [Function.iterate_succ_apply', coeff_derivW, mul_right_comm, ← Nat.cast_mul,
      ← Nat.factorial_succ, mul_comm (((j + 1).factorial : ℂ)), ih (j + 1),
      Nat.add_right_comm j 1 r, Nat.add_assoc]

theorem coeff_iterate_derivW (r j : ℕ) (f : PowerSeries ℂ) :
    PowerSeries.coeff j ((derivW ^[r]) f) =
      (((j + r).factorial : ℂ) / (j.factorial : ℂ)) * PowerSeries.coeff (j + r) f := by
  have hfac : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [div_mul_eq_mul_div, eq_div_iff hfac]
  exact coeff_iterate_derivW_mul_factorial r j f

/-- The $m$-th summand $\frac{(-1)^{m-1}}{\lambda^{m-1} m!} \partial_w^{m-1} \langle H_*^m \rangle$
of the nonlinear operator $S[H]$ (equation (2.3)). -/
noncomputable def opSTerm (lam : ℂ) (H : FormalSeries 1) (m : ℕ) : PowerSeries ℂ :=
  if m = 0 then 0
  else
    ((-1 : ℂ) ^ (m - 1) / (lam ^ (m - 1) * (m.factorial : ℂ))) •
      ((derivW ^[m - 1]) (aver1dof (H ^ m)))

@[simp]
theorem opSTerm_zero (lam : ℂ) (H : FormalSeries 1) :
    opSTerm lam H 0 = 0 := by
  simp [opSTerm]

theorem coeff_opSTerm (lam : ℂ) (H : FormalSeries 1) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    PowerSeries.coeff j (opSTerm lam H m) =
      ((-1 : ℂ) ^ (m - 1) / (lam ^ (m - 1) * (m.factorial : ℂ))) *
        (((j + (m - 1)).factorial : ℂ) / (j.factorial : ℂ)) *
        PowerSeries.coeff (j + (m - 1)) (aver1dof (H ^ m)) := by
  have hm0 : m ≠ 0 := by omega
  simp only [opSTerm, hm0, ↓reduceIte, map_smul, smul_eq_mul, coeff_iterate_derivW, mul_assoc]

theorem coeff_opSTerm_eq_zero_of_gt (lam : ℂ) {H : FormalSeries 1}
    (hH : H ∈ HigherOrderSeries 1) (j m : ℕ) (hm : 2 * j - 2 < m) :
    PowerSeries.coeff j (opSTerm lam H m) = 0 := by
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · have hm1 : 1 ≤ m := by omega
    rw [coeff_opSTerm lam H hm1 j, coeff_aver1dof_pow_eq_zero hH m (j + (m - 1)), mul_zero]
    omega

/-- The nonlinear operator
$$S[H](w) = \sum_{m=1}^\infty \frac{(-1)^{m-1}}{\lambda^{m-1} m!}
  \partial_w^{m-1} \langle H_*^m \rangle \in \mathbb{C}\llbracket w \rrbracket$$
(equation (2.3), Section 2.1, `hamcomb05.tex:257-260`). For $H_* \in \mathcal{F}$,
all terms with $m > 2j - 2$ have vanishing $w^j$-coefficient. -/
noncomputable def opS (lam : ℂ) (H : FormalSeries 1) : PowerSeries ℂ :=
  PowerSeries.mk fun j =>
    ∑ m ∈ Finset.Icc 1 (2 * j - 2), PowerSeries.coeff j (opSTerm lam H m)

@[simp]
theorem coeff_opS (lam : ℂ) (H : FormalSeries 1) (j : ℕ) :
    PowerSeries.coeff j (opS lam H) =
      ∑ m ∈ Finset.Icc 1 (2 * j - 2), PowerSeries.coeff j (opSTerm lam H m) := by
  simp [opS]

theorem coeff_opS_eq_sum_Icc (lam : ℂ) {H : FormalSeries 1} (hH : H ∈ HigherOrderSeries 1)
    (j M : ℕ) (hM : 2 * j - 2 ≤ M) :
    PowerSeries.coeff j (opS lam H) =
      ∑ m ∈ Finset.Icc 1 M, PowerSeries.coeff j (opSTerm lam H m) := by
  rw [coeff_opS]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hM) fun m hm hnot => ?_
  rw [Finset.mem_Icc] at hm hnot
  push Not at hnot
  exact coeff_opSTerm_eq_zero_of_gt lam hH j m (hnot hm.1)

theorem coeff_opS_zero (lam : ℂ) (H : FormalSeries 1) :
    PowerSeries.coeff 0 (opS lam H) = 0 := by
  simp [coeff_opS]

theorem coeff_opS_one (lam : ℂ) (H : FormalSeries 1) :
    PowerSeries.coeff 1 (opS lam H) = 0 := by
  simp [coeff_opS]

@[simp]
theorem opS_zero (lam : ℂ) :
    opS lam 0 = 0 := by
  ext j
  rw [coeff_opS, map_zero]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  have hm0 : m ≠ 0 := by omega
  rw [coeff_opSTerm lam 0 hm.1 j, zero_pow hm0, map_zero, map_zero, mul_zero]

/-- Explicit formula for the $x^3 y^3$-coefficient of $H_*^2$ when $H_* \in \mathcal{F}$. -/
theorem coeff_monom1_three_three_sq {H : FormalSeries 1} (hH : H ∈ HigherOrderSeries 1) :
    coeff (monom1 3 3) (H ^ 2) =
      2 * (coeff (monom1 0 3) H * coeff (monom1 3 0) H +
        coeff (monom1 1 2) H * coeff (monom1 2 1) H) := by
  rw [sq, coeff_monom1_mul]
  rw [mem_higherOrderSeries_iff] at hH
  have hz : ∀ p q : ℕ, p + q < 3 → coeff (monom1 p q) H = 0 := by
    intro p q hpq
    apply hH
    simpa using hpq
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [hz 0 0 (by omega), hz 0 1 (by omega), hz 0 2 (by omega),
    hz 1 0 (by omega), hz 1 1 (by omega), hz 2 0 (by omega)]
  ring

/-- **Section 2.1 display for $S_2$ (`hamcomb05.tex:264`)**:
For $\lambda \ne 0$, the quadratic coefficient $S_2$ of $S[H] = \sum_{j=2}^\infty S_j w^j$ is
$$S_2 = H_{22} - \frac{3}{\lambda} (H_{03} H_{30} + H_{12} H_{21}).$$ -/
theorem coeff_two_opS (lam : ℂ) (hlam : lam ≠ 0) {H : FormalSeries 1}
    (hH : H ∈ HigherOrderSeries 1) :
    PowerSeries.coeff 2 (opS lam H) =
      coeff (monom1 2 2) H -
        (3 / lam) * (coeff (monom1 0 3) H * coeff (monom1 3 0) H +
          coeff (monom1 1 2) H * coeff (monom1 2 1) H) := by
  rw [coeff_opS]
  have hIcc : Finset.Icc 1 (2 * 2 - 2) = {1, 2} := rfl
  rw [hIcc, Finset.sum_pair (by decide)]
  rw [coeff_opSTerm lam H (by omega) 2, coeff_opSTerm lam H (by omega) 2]
  norm_num [Nat.factorial, coeff_aver1dof, coeff_monom1_three_three_sq hH]
  field_simp [hlam]
  ring

/-- Specialization of the $S_2$ display to $\lambda = 1$ (Section 2.1, `hamcomb05.tex:264`):
$$S_2 = H_{22} - 3 (H_{03} H_{30} + H_{12} H_{21}).$$ -/
theorem coeff_two_opS_lam_one {H : FormalSeries 1} (hH : H ∈ HigherOrderSeries 1) :
    PowerSeries.coeff 2 (opS 1 H) =
      coeff (monom1 2 2) H -
        3 * (coeff (monom1 0 3) H * coeff (monom1 3 0) H +
          coeff (monom1 1 2) H * coeff (monom1 2 1) H) := by
  rw [coeff_two_opS 1 one_ne_zero hH, div_one]

/-! ## 4. Infinitesimal Lie Variation for Theorem 4 -/

/-- Infinitesimal variation $\{F, H_2\} + \{F, H_*\} = -\mathcal{D} F + \{F, H_*\}$ of a
perturbation $H_* \in \mathcal{F}$ along a formal Hamiltonian generator $F \in \mathcal{F}$
(Section 3.3, equation on line 635). -/
noncomputable def lieVarPerturbation (lam : ℂ) (F H : FormalSeries 1) : FormalSeries 1 :=
  -opD (lam1 lam) F + poissonBracket F H

/-- Infinitesimal variation $m (-\mathcal{D} F + \{F, H_*\}) H_*^{m-1}$ of $H_*^m$ along a formal
Hamiltonian generator $F \in \mathcal{F}$ (Section 3.3, equation on line 645). -/
noncomputable def lieVarPow (lam : ℂ) (F H : FormalSeries 1) (m : ℕ) : FormalSeries 1 :=
  (m : ℂ) • (lieVarPerturbation lam F H * H ^ (m - 1))

@[simp]
theorem lieVarPow_zero (lam : ℂ) (F H : FormalSeries 1) :
    lieVarPow lam F H 0 = 0 := by
  simp [lieVarPow]

theorem lieVarPow_eq (lam : ℂ) (F H : FormalSeries 1) (m : ℕ) :
    lieVarPow lam F H m =
      -(m : ℂ) • (opD (lam1 lam) F * H ^ (m - 1)) + poissonBracket F (H ^ m) := by
  simp only [lieVarPow, lieVarPerturbation, add_mul, neg_mul, smul_add, smul_neg, neg_smul,
    poissonBracket_pow_right]

/-- Equations on lines 648–652 of Section 3.3:
For $\lambda \ne 0$, letting $F'' = \mathcal{D} F$, the averaged variation of $H_*^m$ equals
$$\langle \delta(H_*^m) \rangle =
  -m \langle F'' H_*^{m-1} \rangle - \frac{1}{\lambda} \partial_w \langle F'' H_*^m \rangle.$$ -/
theorem aver1dof_lieVarPow {lam : ℂ} (hlam : lam ≠ 0) (F H : FormalSeries 1) (m : ℕ) :
    aver1dof (lieVarPow lam F H m) =
      -(m : ℂ) • aver1dof (opD (lam1 lam) F * H ^ (m - 1)) -
        (lam⁻¹) • derivW (aver1dof (opD (lam1 lam) F * H ^ m)) := by
  rw [lieVarPow_eq, map_add, map_smul]
  conv_lhs =>
    rhs
    rw [← opA_add_opB_opD_1dof lam F, poissonBracket_add_left, map_add,
      aver1dof_poissonBracket_opA_eq_zero hlam, zero_add,
      lem_1dof hlam (opD (lam1 lam) F) (H ^ m), aver1dof_opD, zero_mul, sub_zero]
  rw [neg_smul, neg_smul, sub_eq_add_neg]

/-- The $m$-th summand $\frac{(-1)^{m-1}}{\lambda^{m-1} m!} \partial_w^{m-1}
\langle \delta(H_*^m) \rangle$ of the Lie variation of $S[H]$ (Section 3.3, lines 654–658). -/
noncomputable def lieVarOpSTerm (lam : ℂ) (F H : FormalSeries 1) (m : ℕ) : PowerSeries ℂ :=
  if m = 0 then 0
  else
    ((-1 : ℂ) ^ (m - 1) / (lam ^ (m - 1) * (m.factorial : ℂ))) •
      ((derivW ^[m - 1]) (aver1dof (lieVarPow lam F H m)))

/-- Auxiliary telescoping potential
$\psi_m = \frac{(-1)^m}{\lambda^m m!} \partial_w^m \langle (\mathcal{D} F) H_*^m \rangle$
for the sum on lines 654–660 of Section 3.3. -/
noncomputable def lieVarPotential (lam : ℂ) (F H : FormalSeries 1) (m : ℕ) : PowerSeries ℂ :=
  ((-1 : ℂ) ^ m / (lam ^ m * (m.factorial : ℂ))) •
    ((derivW ^[m]) (aver1dof (opD (lam1 lam) F * H ^ m)))

@[simp]
theorem lieVarPotential_zero (lam : ℂ) (F H : FormalSeries 1) :
    lieVarPotential lam F H 0 = 0 := by
  simp [lieVarPotential]

theorem lieVarOpSTerm_succ {lam : ℂ} (hlam : lam ≠ 0) (F H : FormalSeries 1) (m : ℕ) :
    lieVarOpSTerm lam F H (m + 1) =
      lieVarPotential lam F H (m + 1) - lieVarPotential lam F H m := by
  ext j
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hfac : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hjfac : ((j.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  simp only [lieVarOpSTerm, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
    aver1dof_lieVarPow hlam F H (m + 1), lieVarPotential,
    map_sub, map_smul, smul_eq_mul, coeff_iterate_derivW,
    coeff_derivW, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hadd : j + (m + 1) = j + m + 1 := by omega
  rw [hadd, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hlam, hm1, hfac, hjfac]
  push_cast
  ring

theorem coeff_lieVarPotential_eq_zero_of_gt (lam : ℂ) {F H : FormalSeries 1}
    (hF : F ∈ HigherOrderSeries 1) (hH : H ∈ HigherOrderSeries 1) (j m : ℕ)
    (hm : 2 * j < m + 3) :
    PowerSeries.coeff j (lieVarPotential lam F H m) = 0 := by
  simp only [lieVarPotential, map_smul, smul_eq_mul, coeff_iterate_derivW, coeff_aver1dof]
  have hzero : coeff (monom1 (j + m) (j + m)) (opD (lam1 lam) F * H ^ m) = 0 := by
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hdeg : totalDeg x.1 + totalDeg x.2 = 2 * (j + m) := by
      have h := congrArg totalDeg hx
      rw [totalDeg_add, totalDeg_monom1] at h
      omega
    by_cases h1 : totalDeg x.1 < 3
    · have hopD := opD_mem_higherOrderSeries_1dof lam hF
      rw [mem_higherOrderSeries_iff] at hopD
      rw [hopD x.1 h1, zero_mul]
    · have h2 : totalDeg x.2 < 3 * m := by omega
      rw [coeff_pow_eq_zero_of_totalDeg_lt hH m h2, mul_zero]
  rw [hzero, mul_zero, mul_zero]

/-- The first-order Lie variation of $S[H]$ along $F \in \mathcal{F}$ (Section 3.3, lines 654–659):
$$\delta S[H](F) = \sum_{m=1}^\infty \frac{(-1)^{m-1}}{\lambda^{m-1} m!}
  \partial_w^{m-1} \langle \delta(H_*^m) \rangle.$$ -/
noncomputable def lieVarOpS (lam : ℂ) (F H : FormalSeries 1) : PowerSeries ℂ :=
  PowerSeries.mk fun j =>
    ∑ m ∈ Finset.Icc 1 (2 * j - 2), PowerSeries.coeff j (lieVarOpSTerm lam F H m)

@[simp]
theorem coeff_lieVarOpS (lam : ℂ) (F H : FormalSeries 1) (j : ℕ) :
    PowerSeries.coeff j (lieVarOpS lam F H) =
      ∑ m ∈ Finset.Icc 1 (2 * j - 2), PowerSeries.coeff j (lieVarOpSTerm lam F H m) := by
  simp [lieVarOpS]

/-- Equations on lines 654–661 of Section 3.3:
For any $\lambda \ne 0$ and any $F, H_* \in \mathcal{F}$, the first-order Lie variation of $S[H]$
along $F$ vanishes identically:
$$\frac{d}{d\varepsilon}\Big|_{\varepsilon = 0} S[H \circ \Phi_\varepsilon] = 0.$$ -/
theorem lieVariation_opS_eq_zero {lam : ℂ} (hlam : lam ≠ 0) {F H : FormalSeries 1}
    (hF : F ∈ HigherOrderSeries 1) (hH : H ∈ HigherOrderSeries 1) :
    lieVarOpS lam F H = 0 := by
  ext j
  rw [coeff_lieVarOpS, map_zero]
  have hIcc : Finset.Icc 1 (2 * j - 2) =
      (Finset.range (2 * j - 2)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro hm
      refine ⟨m - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩
      omega
  rw [hIcc, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have htele :
      (∑ m ∈ Finset.range (2 * j - 2),
        PowerSeries.coeff j (lieVarOpSTerm lam F H (Nat.succ m))) =
      ∑ m ∈ Finset.range (2 * j - 2),
        (PowerSeries.coeff j (lieVarPotential lam F H (m + 1)) -
          PowerSeries.coeff j (lieVarPotential lam F H m)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.succ_eq_add_one, lieVarOpSTerm_succ hlam F H m, map_sub]
  rw [htele, Finset.sum_range_sub (fun m => PowerSeries.coeff j (lieVarPotential lam F H m)),
    lieVarPotential_zero, map_zero, sub_zero]
  apply coeff_lieVarPotential_eq_zero_of_gt lam hF hH j (2 * j - 2)
  omega

end

end Papers.arxiv_2605_02839
