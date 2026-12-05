module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patthadon Tantiameorn, Grittin Nuntasombat,
   Jittat Fakcharoenphol, "An Improved Linear Extractable Sketch Data Structure for Flow Count
   Statistics", arXiv:2607.20830, https://arxiv.org/abs/2607.20830, DOI:
   https://doi.org/10.1109/ICSEC67360.2025.11298010. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2607_20830.SolvabilityCounterexamples
public import Papers.arxiv_2607_20830.SolvabilityRepair

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Assumption-Free Symbolic Solvability Bounds & `k = 3` Repair (Section 4.2)

Develops the assumption-free algebraic solvability framework for the Random-Sets Model
(`main.tex` Section 4.2) under standard Lean axioms:

1. **Multilinear without-replacement Schwartz–Zippel lemma
   (`card_embedding_multilinear_zero_le`)**: For any nonzero multilinear polynomial
   `P : MvPolynomial α (ZMod p)` supported on `S : Finset α` with `totalDegree ≤ d`,
   `#{φ : α ↪ (ZMod p)ˣ | eval (φ ·) P = 0} * (p - S.card) ≤ d * |α ↪ (ZMod p)ˣ|`.
2. **General symbolic-determinant lower bound (`randomSets_fullRank_prob_ge_symbolic`)**:
   For all `k ≥ 1`, `L ≥ 1`, and prime `p` with `k * L ≤ p - 1` and `k ^ 2 < p`,
   `Pr[M is full-rank] ≥ 1 - Pr_U[symbolicDet U = 0] - k / (p - k^2)` with zero extra assumptions.
3. **Unconditional `k = 3` lower bound (`randomSets_fullRank_prob_ge_k3`)**: Exact
   characterization of algebraically singular `3 × 3` patterns (`HasEqualCols U ∨
   HasTwoConstRows U`), yielding `Pr[M is full-rank] ≥ 1 - 3 / L^3 - 3 / L^4 - 3 / (p - 9)` with
   zero extra assumptions, together with the concrete non-vacuity instantiation
   `randomSets_repair_nonvacuity` at `k = 3, L = 4, p = 101`.
-/

public section

namespace Papers.arxiv_2607_20830

/-! ## Multilinear Without-Replacement Schwartz–Zippel Lemma -/

private theorem eval_eq_of_eq_on_vars {σ R : Type*} [CommSemiring R]
    (f g : σ → R) (P : MvPolynomial σ R) (h : ∀ v ∈ P.vars, f v = g v) :
    MvPolynomial.eval f P = MvPolynomial.eval g P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [h v ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨d, hd, hv⟩)]

/-- Multilinear without-replacement Schwartz–Zippel lemma: if `P : MvPolynomial α (ZMod p)` is
nonzero, supported on `S : Finset α`, has total degree `≤ d`, and has degree `≤ 1` in every
variable, then the number of injections `φ : α ↪ (ZMod p)ˣ` on which `P` vanishes satisfies
`#{φ | eval (φ ·) P = 0} * (p - S.card) ≤ d * |α ↪ (ZMod p)ˣ|`. -/
theorem card_embedding_multilinear_zero_le
    {α : Type*} [Fintype α] {p : ℕ} [Fact p.Prime] :
    ∀ (d : ℕ) (S : Finset α) (P : MvPolynomial α (ZMod p)),
      P ≠ 0 →
      P.vars ⊆ S →
      P.totalDegree ≤ d →
      (∀ v : α, P.degreeOf v ≤ 1) →
      (Finset.univ.filter (fun φ : α ↪ (ZMod p)ˣ ↦
        MvPolynomial.eval (fun a ↦ (φ a : ZMod p)) P = 0)).card * (p - S.card) ≤
        d * Fintype.card (α ↪ (ZMod p)ˣ) := by
  classical
  intro d
  induction d with
  | zero =>
    intro S P hne _ hdeg _
    have hC : P = MvPolynomial.C (P.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
    have hc0 : P.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hC
      exact hne hC
    have hemp : Finset.univ.filter (fun φ : α ↪ (ZMod p)ˣ ↦
        MvPolynomial.eval (fun a ↦ (φ a : ZMod p)) P = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro φ _
      rw [hC, MvPolynomial.eval_C]
      exact hc0
    simp [hemp]
  | succ d ih =>
    intro S P hne hvars hdeg hml
    by_cases hv : P.vars.Nonempty
    · obtain ⟨v, hv_mem⟩ := hv
      have hvS : v ∈ S := hvars hv_mem
      let Q : MvPolynomial α (ZMod p) :=
        ∑ m ∈ P.support.filter (fun m ↦ m v = 1),
          MvPolynomial.monomial (m - Finsupp.single v (1 : ℕ)) (P.coeff m)
      let R : MvPolynomial α (ZMod p) :=
        ∑ m ∈ P.support.filter (fun m ↦ m v = 0),
          MvPolynomial.monomial m (P.coeff m)
      have hm_le : ∀ m ∈ P.support, m v ≤ 1 := fun m hm ↦
        (MvPolynomial.le_degreeOf_of_mem_support (i := v) hm).trans (hml v)
      have hP_eq : P = MvPolynomial.X v * Q + R := by
        conv_lhs => rw [P.as_sum]
        rw [← Finset.sum_filter_add_sum_filter_not P.support (fun m ↦ m v = 1)]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm1 : m v = 1 := (Finset.mem_filter.mp hm).2
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
          refine congrArg (fun e ↦ MvPolynomial.monomial e (P.coeff m)) ?_
          ext w
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hw : v = w
          · subst hw; simp [hm1]
          · simp [hw]
        · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext m
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hm, hne1⟩
            have hle := hm_le m hm
            exact ⟨hm, by omega⟩
          · rintro ⟨hm, h0⟩
            exact ⟨hm, by omega⟩
      have hQ_supp : ∀ m' ∈ Q.support,
          ∃ m ∈ P.support, m v = 1 ∧ m' = m - Finsupp.single v (1 : ℕ) := by
        intro m' hm'
        obtain ⟨m, hm_f, hm'_s⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm')
        have ⟨hmP, hm1⟩ := Finset.mem_filter.mp hm_f
        have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm'_s)
        exact ⟨m, hmP, hm1, heq⟩
      have hR_supp : ∀ m ∈ R.support, m ∈ P.support ∧ m v = 0 := by
        intro m hm
        obtain ⟨m₀, hm₀_f, hm_s⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
        have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm_s)
        subst heq
        exact Finset.mem_filter.mp hm₀_f
      have hQ_ne : Q ≠ 0 := by
        intro hQ0
        rw [hQ0, mul_zero, zero_add] at hP_eq
        obtain ⟨m, hmP, hmv⟩ := (MvPolynomial.mem_vars_iff_mem_support v).mp hv_mem
        rw [hP_eq] at hmP
        exact Finsupp.mem_support_iff.mp hmv (hR_supp m hmP).2
      have hQ_vars : Q.vars ⊆ S.erase v := by
        intro w hw
        obtain ⟨m', hm'Q, hmw⟩ := (MvPolynomial.mem_vars_iff_mem_support w).mp hw
        obtain ⟨m, hmP, hm1, rfl⟩ := hQ_supp m' hm'Q
        have hmw_ne : (m - Finsupp.single v (1 : ℕ)) w ≠ 0 := Finsupp.mem_support_iff.mp hmw
        refine Finset.mem_erase.mpr ⟨?_, hvars ((MvPolynomial.mem_vars_iff_mem_support w).mpr
          ⟨m, hmP, Finsupp.mem_support_iff.mpr ?_⟩)⟩
        · intro heq
          subst heq
          simp [Finsupp.tsub_apply, hm1] at hmw_ne
        · intro h0
          apply hmw_ne
          simp [Finsupp.tsub_apply, h0]
      have hR_vars : R.vars ⊆ S.erase v := by
        intro w hw
        obtain ⟨m, hmR, hmw⟩ := (MvPolynomial.mem_vars_iff_mem_support w).mp hw
        obtain ⟨hmP, hm0⟩ := hR_supp m hmR
        refine Finset.mem_erase.mpr ⟨?_, hvars ((MvPolynomial.mem_vars_iff_mem_support w).mpr
          ⟨m, hmP, hmw⟩)⟩
        intro heq
        subst heq
        exact Finsupp.mem_support_iff.mp hmw hm0
      have hQ_deg : Q.totalDegree ≤ d := by
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun m' hm'Q ↦ ?_
        obtain ⟨m, hmP, hm1, rfl⟩ := hQ_supp m' hm'Q
        have hm_le_d : m.sum (fun _ e ↦ e) ≤ d + 1 :=
          (Finset.le_sup (f := fun s : α →₀ ℕ ↦ s.sum fun _ e ↦ e) hmP).trans hdeg
        have hsum_eq :
            (m - Finsupp.single v (1 : ℕ)).sum (fun _ e ↦ e) + 1 = m.sum (fun _ e ↦ e) := by
          have hadd : (m - Finsupp.single v (1 : ℕ)) + Finsupp.single v (1 : ℕ) = m := by
            ext w
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hw : v = w
            · subst hw; simp [hm1]
            · simp [hw]
          have hsum_add :
              ((m - Finsupp.single v (1 : ℕ)) + Finsupp.single v (1 : ℕ)).sum (fun _ e ↦ e) =
              (m - Finsupp.single v (1 : ℕ)).sum (fun _ e ↦ e) +
                (Finsupp.single v (1 : ℕ)).sum (fun _ e ↦ e) :=
            Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
          rw [hadd] at hsum_add
          simpa using hsum_add.symm
        omega
      have hQ_ml : ∀ w : α, Q.degreeOf w ≤ 1 := by
        intro w
        rw [MvPolynomial.degreeOf_eq_sup]
        refine Finset.sup_le fun m' hm'Q ↦ ?_
        obtain ⟨m, hmP, _, rfl⟩ := hQ_supp m' hm'Q
        calc
          (m - Finsupp.single v (1 : ℕ)) w ≤ m w := Nat.sub_le _ _
          _ ≤ P.degreeOf w := MvPolynomial.le_degreeOf_of_mem_support (i := w) hmP
          _ ≤ 1 := hml w
      let ZP := Finset.univ.filter fun φ : α ↪ (ZMod p)ˣ ↦
        MvPolynomial.eval (fun a ↦ (φ a : ZMod p)) P = 0
      let ZQ := Finset.univ.filter fun φ : α ↪ (ZMod p)ˣ ↦
        MvPolynomial.eval (fun a ↦ (φ a : ZMod p)) Q = 0
      let ZRest := Finset.univ.filter fun φ : α ↪ (ZMod p)ˣ ↦
        MvPolynomial.eval (fun a ↦ (φ a : ZMod p)) Q ≠ 0 ∧
        MvPolynomial.eval (fun a ↦ (φ a : ZMod p)) P = 0
      have hsplit : ZP.card ≤ ZQ.card + ZRest.card := by
        have hsub : ZP ⊆ ZQ ∪ ZRest := by
          intro φ hφ
          have hP0 := (Finset.mem_filter.mp hφ).2
          by_cases hQ0 : MvPolynomial.eval (fun a ↦ (φ a : ZMod p)) Q = 0
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ0⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ0, hP0⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hIH := ih (S.erase v) Q hQ_ne hQ_vars hQ_deg hQ_ml
      have hsub_le : p - S.card ≤ p - (S.erase v).card := by
        rw [Finset.card_erase_of_mem hvS]
        omega
      have hZQ_le : ZQ.card * (p - S.card) ≤ d * Fintype.card (α ↪ (ZMod p)ˣ) :=
        (Nat.mul_le_mul_left _ hsub_le).trans hIH
      have hZRest_le : ZRest.card * (p - S.card) ≤ Fintype.card (α ↪ (ZMod p)ˣ) := by
        have hbase := card_embedding_filter_le_of_adaptive_unique
          (α := α) (β := (ZMod p)ˣ) ∅ S (Finset.empty_subset S)
          (fun φ ↦ MvPolynomial.eval (fun a ↦ (φ a : ZMod p)) Q ≠ 0 ∧
            MvPolynomial.eval (fun a ↦ (φ a : ZMod p)) P = 0)
          (fun _ ↦ v)
          (fun _ _ ↦ hvS)
          (fun _ _ ↦ Finset.notMem_empty v)
          (fun _ _ _ _ _ ↦ rfl)
          (fun φ₁ φ₂ h₁ h₂ hagree ↦ by
            have hQeq : MvPolynomial.eval (fun a ↦ (φ₁ a : ZMod p)) Q =
                MvPolynomial.eval (fun a ↦ (φ₂ a : ZMod p)) Q :=
              eval_eq_of_eq_on_vars _ _ Q fun w hw ↦
                congrArg Units.val (hagree w (hQ_vars hw))
            have hReq : MvPolynomial.eval (fun a ↦ (φ₁ a : ZMod p)) R =
                MvPolynomial.eval (fun a ↦ (φ₂ a : ZMod p)) R :=
              eval_eq_of_eq_on_vars _ _ R fun w hw ↦
                congrArg Units.val (hagree w (hR_vars hw))
            have h1 : (φ₁ v : ZMod p) * MvPolynomial.eval (fun a ↦ (φ₁ a : ZMod p)) Q +
                MvPolynomial.eval (fun a ↦ (φ₁ a : ZMod p)) R = 0 := by
              simpa [hP_eq, map_add, map_mul, MvPolynomial.eval_X] using h₁.2
            have h2 : (φ₂ v : ZMod p) * MvPolynomial.eval (fun a ↦ (φ₁ a : ZMod p)) Q +
                MvPolynomial.eval (fun a ↦ (φ₁ a : ZMod p)) R = 0 := by
              rw [hQeq, hReq]
              simpa [hP_eq, map_add, map_mul, MvPolynomial.eval_X] using h₂.2
            have hmul : ((φ₁ v : ZMod p) - (φ₂ v : ZMod p)) *
                MvPolynomial.eval (fun a ↦ (φ₁ a : ZMod p)) Q = 0 := by
              linear_combination h1 - h2
            exact Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h₁.1)))
        have hSpos : 1 ≤ S.card := Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨v, hvS⟩)
        have hcard_u : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
        have heq_den : Fintype.card (ZMod p)ˣ - (S.card - 1) = p - S.card := by
          rw [hcard_u]
          omega
        rwa [heq_den] at hbase
      calc
        ZP.card * (p - S.card) ≤ (ZQ.card + ZRest.card) * (p - S.card) :=
          Nat.mul_le_mul_right _ hsplit
        _ = ZQ.card * (p - S.card) + ZRest.card * (p - S.card) := add_mul _ _ _
        _ ≤ d * Fintype.card (α ↪ (ZMod p)ˣ) + Fintype.card (α ↪ (ZMod p)ˣ) :=
          Nat.add_le_add hZQ_le hZRest_le
        _ = (d + 1) * Fintype.card (α ↪ (ZMod p)ˣ) := by ring
    · have hdeg0 : P.totalDegree = 0 := by
        refine Nat.eq_zero_of_le_zero ?_
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun m hm ↦ ?_
        have hm0 : m = 0 := by
          ext w
          by_contra hw
          exact hv ⟨w, (MvPolynomial.mem_vars_iff_mem_support w).mpr
            ⟨m, hm, Finsupp.mem_support_iff.mpr hw⟩⟩
        simp [hm0]
      have hC : P = MvPolynomial.C (P.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
      have hc0 : P.coeff 0 ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hC
        exact hne hC
      have hemp : Finset.univ.filter (fun φ : α ↪ (ZMod p)ˣ ↦
          MvPolynomial.eval (fun a ↦ (φ a : ZMod p)) P = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro φ _
        rw [hC, MvPolynomial.eval_C]
        exact hc0
      simp [hemp]

/-! ## General Symbolic Determinant Solvability Lower Bound -/

/-- Symbolic determinant polynomial `D_U ∈ MvPolynomial (Fin k × Fin L) (ZMod p)` associated
with an index matrix `U : Fin k × Fin k → Fin L`. -/
noncomputable def symbolicDet {k L p : ℕ} (U : Fin k × Fin k → Fin L) :
    MvPolynomial (Fin k × Fin L) (ZMod p) :=
  (Matrix.of fun r t : Fin k ↦ MvPolynomial.X (R := ZMod p) (r, U (r, t))).det

/-- Evaluating `symbolicDet U` at an injection `φ` yields `(randomMatrix U φ).det`. -/
theorem eval_symbolicDet {k L p : ℕ} (U : Fin k × Fin k → Fin L)
    (φ : Fin k × Fin L ↪ (ZMod p)ˣ) :
    MvPolynomial.eval (fun x ↦ (φ x : ZMod p)) (symbolicDet (p := p) U) =
      (randomMatrix U φ).det := by
  rw [symbolicDet, RingHom.map_det]
  congr 1
  ext r t
  simp [randomMatrix_apply]

private theorem symbolicDet_properties {k L p : ℕ} [Fact p.Prime] (U : Fin k × Fin k → Fin L) :
    let S_U : Finset (Fin k × Fin L) := Finset.univ.image fun rc : Fin k × Fin k ↦ (rc.1, U rc)
    (symbolicDet (p := p) U).vars ⊆ S_U ∧
    S_U.card ≤ k ^ 2 ∧
    (symbolicDet (p := p) U).totalDegree ≤ k ∧
    ∀ v : Fin k × Fin L, (symbolicDet (p := p) U).degreeOf v ≤ 1 := by
  intro S_U
  have hS_card : S_U.card ≤ k ^ 2 := by
    calc
      S_U.card ≤ (Finset.univ : Finset (Fin k × Fin k)).card := Finset.card_image_le
      _ = k ^ 2 := by simp [Fintype.card_prod, sq]
  have hdet_eq : symbolicDet (p := p) U =
      ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k × Fin L) (ZMod p)) *
          ∏ i : Fin k, MvPolynomial.X (R := ZMod p) (σ i, U (σ i, i)) := by
    rw [symbolicDet, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  have hterm_supp : ∀ (σ : Equiv.Perm (Fin k)),
      ∏ i : Fin k, MvPolynomial.X (R := ZMod p) (σ i, U (σ i, i)) =
      MvPolynomial.monomial (∑ i : Fin k, Finsupp.single (σ i, U (σ i, i)) (1 : ℕ)) (1 : ZMod p) :=
    fun σ ↦ by
      induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
      | empty => simp [MvPolynomial.monomial_zero']
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
  have hterm_mem : ∀ m ∈ (symbolicDet (p := p) U).support,
      ∃ σ : Equiv.Perm (Fin k), m = ∑ i : Fin k, Finsupp.single (σ i, U (σ i, i)) (1 : ℕ) := by
    intro m hm
    rw [hdet_eq] at hm
    obtain ⟨σ, _, hmσ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have hint : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k × Fin L) (ZMod p)) =
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ZMod p) := by
      exact (map_intCast (MvPolynomial.C : ZMod p →+* MvPolynomial (Fin k × Fin L) (ZMod p))
        (Equiv.Perm.sign σ : ℤ)).symm
    rw [hterm_supp σ, hint, MvPolynomial.C_mul_monomial, mul_one] at hmσ
    exact ⟨σ, Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmσ)⟩
  refine ⟨?_, hS_card, ?_, ?_⟩
  · intro v hv
    obtain ⟨m, hm, hmv⟩ := (MvPolynomial.mem_vars_iff_mem_support v).mp hv
    obtain ⟨σ, rfl⟩ := hterm_mem m hm
    have hex : ∃ i : Fin k, (σ i, U (σ i, i)) = v := by
      by_contra hall
      push Not at hall
      apply Finsupp.mem_support_iff.mp hmv
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [hall i]
    obtain ⟨i, rfl⟩ := hex
    exact Finset.mem_image.mpr ⟨(σ i, i), Finset.mem_univ _, rfl⟩
  · rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm ↦ ?_
    obtain ⟨σ, rfl⟩ := hterm_mem m hm
    have hsum_s : ∀ s : Finset (Fin k),
        (∑ i ∈ s, Finsupp.single (σ i, U (σ i, i)) (1 : ℕ)).sum (fun _ e ↦ e) = s.card := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ih,
          Finset.card_cons]
        simp [Nat.add_comm]
    have hsum := hsum_s Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    exact le_of_eq hsum
  · intro ⟨r₀, u₀⟩
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    obtain ⟨σ, rfl⟩ := hterm_mem m hm
    rw [Finsupp.finsetSum_apply]
    have hsing :
        ∑ i : Fin k, Finsupp.single (σ i, U (σ i, i)) (1 : ℕ) (r₀, u₀) =
        Finsupp.single (σ (σ.symm r₀), U (σ (σ.symm r₀), σ.symm r₀)) (1 : ℕ) (r₀, u₀) := by
      rw [Finset.sum_eq_single (σ.symm r₀)]
      · intro i _ hne
        have hrow : σ i ≠ r₀ := fun h ↦ hne (σ.symm_apply_eq.mpr h.symm).symm
        have hpair : (σ i, U (σ i, i)) ≠ (r₀, u₀) := fun h ↦ hrow (Prod.mk.inj h).1
        simp [hpair]
      · intro hnot; exact (hnot (Finset.mem_univ (σ.symm r₀))).elim
    rw [hsing, Finsupp.single_apply]
    split_ifs <;> omega

/-- General unconditional solvability lower bound in the Random-Sets Model (zero assumptions):
for every `k ≥ 1`, `L ≥ 1`, and prime `p` with `k * L ≤ p - 1` and `k ^ 2 < p`,
`Pr[M is full-rank] ≥ 1 - Pr_U[symbolicDet U = 0] - k / (p - k^2)`. -/
theorem randomSets_fullRank_prob_ge_symbolic {k L p : ℕ} [Fact p.Prime]
    (hL : 1 ≤ L) (hkl : k * L ≤ p - 1) (hpk : k ^ 2 < p) :
    have : Nonempty (RandomSetsSample k L p) := nonempty_randomSetsSample hL hkl
    have : Nonempty (Fin k × Fin k → Fin L) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
    1 - ((Cslib.Probability.PMF.uniformOfFintype (Fin k × Fin k → Fin L)).toOuterMeasure
        {U | symbolicDet (p := p) U = 0}).toReal -
      (k : ℝ) / ((p : ℝ) - (k : ℝ) ^ 2) ≤
      ((randomSetsPMF k L p).toOuterMeasure {x | (randomMatrix x.1 x.2).rank = k}).toReal := by
  intro hneS hneU
  let μ := randomSetsPMF k L p
  have hcompl :
      (μ.toOuterMeasure {x | (randomMatrix x.1 x.2).rank = k}).toReal +
      (μ.toOuterMeasure {x | (randomMatrix x.1 x.2).rank ≠ k}).toReal = 1 := by
    have := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
      {x | (randomMatrix x.1 x.2).rank = k}
    simpa [Set.compl_ofPred] using this
  suffices hsing :
      (μ.toOuterMeasure {x | (randomMatrix x.1 x.2).rank ≠ k}).toReal ≤
      ((Cslib.Probability.PMF.uniformOfFintype (Fin k × Fin k → Fin L)).toOuterMeasure
        {U | symbolicDet (p := p) U = 0}).toReal +
      (k : ℝ) / ((p : ℝ) - (k : ℝ) ^ 2) by
    linarith
  have : DecidablePred (· ∈ {x : RandomSetsSample k L p | (randomMatrix x.1 x.2).rank ≠ k}) :=
    Classical.decPred _
  have : DecidablePred (· ∈ {U : Fin k × Fin k → Fin L | symbolicDet (p := p) U = 0}) :=
    Classical.decPred _
  rw [show μ = Cslib.Probability.PMF.uniformOfFintype (RandomSetsSample k L p) from
      randomSetsPMF_eq_uniform k L p,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  let N_U := Fintype.card (Fin k × Fin k → Fin L)
  let N_φ := Fintype.card (Fin k × Fin L ↪ (ZMod p)ˣ)
  let AlgSing := Finset.univ.filter fun U : Fin k × Fin k → Fin L ↦
    U ∈ {V | symbolicDet (p := p) V = 0}
  let Sing := Finset.univ.filter fun x : RandomSetsSample k L p ↦
    x ∈ {y | (randomMatrix y.1 y.2).rank ≠ k}
  have hN_tot : Fintype.card (RandomSetsSample k L p) = N_U * N_φ := Fintype.card_prod _ _
  have hN_U_pos : (0 : ℝ) < (N_U : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin k × Fin k → Fin L)
  have hN_φ_pos : (0 : ℝ) < (N_φ : ℝ) := by
    have : Nonempty (Fin k × Fin L ↪ (ZMod p)ˣ) := ⟨hneS.some.2⟩
    exact_mod_cast Fintype.card_pos (α := Fin k × Fin L ↪ (ZMod p)ˣ)
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - (k : ℝ) ^ 2 := by
    have : (k ^ 2 : ℝ) < (p : ℝ) := by exact_mod_cast hpk
    linarith
  have hslice : Sing.card = ∑ U : Fin k × Fin k → Fin L,
      (Finset.univ.filter fun φ : Fin k × Fin L ↪ (ZMod p)ˣ ↦
        (randomMatrix U φ).det = 0).card := by
    have heq : Sing = (Finset.univ : Finset (Fin k × Fin k → Fin L)).biUnion fun U ↦
        (Finset.univ.filter fun φ : Fin k × Fin L ↪ (ZMod p)ˣ ↦
          (randomMatrix U φ).det = 0).image fun φ ↦ (U, φ) := by
      ext ⟨U, φ⟩
      simp [Sing, FlowSketch.fullRank_iff_det_ne_zero]
    rw [heq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun U _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
    · intro U₁ _ U₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hx₂
      exact hne (Prod.mk.inj h2).1.symm
  have hnat : Sing.card * (p - k ^ 2) ≤ AlgSing.card * N_φ * (p - k ^ 2) + k * (N_U * N_φ) := by
    rw [hslice, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun U : Fin k × Fin k → Fin L ↦ U ∈ {V | symbolicDet (p := p) V = 0})]
    refine Nat.add_le_add ?_ ?_
    · calc
        ∑ U ∈ AlgSing, (Finset.univ.filter fun φ : Fin k × Fin L ↪ (ZMod p)ˣ ↦
            (randomMatrix U φ).det = 0).card * (p - k ^ 2)
          ≤ ∑ _U ∈ AlgSing, N_φ * (p - k ^ 2) :=
            Finset.sum_le_sum fun _ _ ↦ Nat.mul_le_mul_right _
              ((Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ)
        _ = AlgSing.card * N_φ * (p - k ^ 2) := by
            rw [Finset.sum_const, smul_eq_mul]; ring
    · calc
        ∑ U ∈ Finset.univ.filter (fun U : Fin k × Fin k → Fin L ↦
            ¬ U ∈ {V | symbolicDet (p := p) V = 0}),
            (Finset.univ.filter fun φ : Fin k × Fin L ↪ (ZMod p)ˣ ↦
              (randomMatrix U φ).det = 0).card * (p - k ^ 2)
          ≤ ∑ _U ∈ Finset.univ.filter (fun U : Fin k × Fin k → Fin L ↦
              ¬ U ∈ {V | symbolicDet (p := p) V = 0}),
              k * N_φ := by
            refine Finset.sum_le_sum fun U hU ↦ ?_
            have hne : symbolicDet (p := p) U ≠ 0 := (Finset.mem_filter.mp hU).2
            have ⟨hvars, hScard, hdeg, hml⟩ := symbolicDet_properties (p := p) U
            have hsz := card_embedding_multilinear_zero_le k _ (symbolicDet (p := p) U)
              hne hvars hdeg hml
            have hsub_le : p - k ^ 2 ≤ p - (Finset.univ.image fun rc : Fin k × Fin k ↦
                (rc.1, U rc)).card := by omega
            have hfilt_eq :
                (Finset.univ.filter fun φ : Fin k × Fin L ↪ (ZMod p)ˣ ↦
                  (randomMatrix U φ).det = 0) =
                (Finset.univ.filter fun φ : Fin k × Fin L ↪ (ZMod p)ˣ ↦
                  MvPolynomial.eval (fun a ↦ (φ a : ZMod p)) (symbolicDet (p := p) U) = 0) := by
              ext φ
              simp [eval_symbolicDet]
            rw [hfilt_eq]
            exact (Nat.mul_le_mul_left _ hsub_le).trans hsz
        _ ≤ ∑ _U : Fin k × Fin k → Fin L, k * N_φ :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = k * (N_U * N_φ) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  have hreal : (Sing.card : ℝ) * ((p : ℝ) - (k : ℝ) ^ 2) ≤
      (AlgSing.card : ℝ) * (N_φ : ℝ) * ((p : ℝ) - (k : ℝ) ^ 2) +
      (k : ℝ) * ((N_U : ℝ) * (N_φ : ℝ)) := by
    have hcast : ((p - k ^ 2 : ℕ) : ℝ) = (p : ℝ) - (k : ℝ) ^ 2 := by
      rw [Nat.cast_sub hpk.le, Nat.cast_pow]
    rw [← hcast]
    exact_mod_cast hnat
  rw [hN_tot]
  have hden : (0 : ℝ) < (N_U : ℝ) * (N_φ : ℝ) * ((p : ℝ) - (k : ℝ) ^ 2) := by positivity
  have hdiv :
      (Sing.card : ℝ) / ((N_U * N_φ : ℕ) : ℝ) ≤
      ((AlgSing.card : ℝ) * (N_φ : ℝ) * ((p : ℝ) - (k : ℝ) ^ 2) +
        (k : ℝ) * ((N_U : ℝ) * (N_φ : ℝ))) /
        ((N_U : ℝ) * (N_φ : ℝ) * ((p : ℝ) - (k : ℝ) ^ 2)) := by
    rw [Nat.cast_mul, div_le_div_iff₀ (by positivity) hden]
    nlinarith
  have hrhs :
      ((AlgSing.card : ℝ) * (N_φ : ℝ) * ((p : ℝ) - (k : ℝ) ^ 2) +
        (k : ℝ) * ((N_U : ℝ) * (N_φ : ℝ))) /
        ((N_U : ℝ) * (N_φ : ℝ) * ((p : ℝ) - (k : ℝ) ^ 2)) =
      (AlgSing.card : ℝ) / (N_U : ℝ) + (k : ℝ) / ((p : ℝ) - (k : ℝ) ^ 2) := by
    have hNU0 : (N_U : ℝ) ≠ 0 := hN_U_pos.ne'
    have hNφ0 : (N_φ : ℝ) ≠ 0 := hN_φ_pos.ne'
    have hp0 : (p : ℝ) - (k : ℝ) ^ 2 ≠ 0 := hp_sub_pos.ne'
    field_simp [hNU0, hNφ0, hp0]
  exact hdiv.trans_eq hrhs

/-! ## Unconditional `k = 3` Solvability Bound (Zero Assumptions) -/

/-- Index matrix `U : Fin 3 × Fin 3 → Fin L` has at least two constant rows. -/
def HasTwoConstRows {L : ℕ} (U : Fin 3 × Fin 3 → Fin L) : Prop :=
  ∃ r₁ r₂ : Fin 3, r₁ ≠ r₂ ∧
    (∀ t : Fin 3, U (r₁, t) = U (r₁, 0)) ∧
    (∀ t : Fin 3, U (r₂, t) = U (r₂, 0))

private theorem fin3_exists_third {a b : Fin 3} (h : a ≠ b) :
    ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b
  · exact (h rfl).elim
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact (h rfl).elim
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact (h rfl).elim

private theorem fin3_exists_others (a : Fin 3) :
    ∃ b c : Fin 3, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  fin_cases a
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

private theorem fin3_exhaustive {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin 3) : x = a ∨ x = b ∨ x = c := by
  have hab' : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
  have hac' : a.1 ≠ c.1 := fun h ↦ hac (Fin.ext h)
  have hbc' : b.1 ≠ c.1 := fun h ↦ hbc (Fin.ext h)
  have ha := a.2
  have hb := b.2
  have hc := c.2
  have hx := x.2
  by_cases h1 : x = a
  · exact Or.inl h1
  · by_cases h2 : x = b
    · exact Or.inr (Or.inl h2)
    · right; right
      have h1' : x.1 ≠ a.1 := fun h ↦ h1 (Fin.ext h)
      have h2' : x.1 ≠ b.1 := fun h ↦ h2 (Fin.ext h)
      exact Fin.ext (by omega)

private theorem fin3_pair_eq {s c₁ c₂ a b : Fin 3} (hc1 : c₁ ≠ s) (hc2 : c₂ ≠ s) (hc12 : c₁ ≠ c₂)
    (ha : a ≠ s) (hb : b ≠ s) (hab : a ≠ b) : (a = c₁ ∧ b = c₂) ∨ (a = c₂ ∧ b = c₁) := by
  have htot := fin3_exhaustive hc1.symm hc2.symm hc12
  rcases htot a with rfl | rfl | rfl
  · exact (ha rfl).elim
  · rcases htot b with rfl | rfl | rfl
    · exact (hb rfl).elim
    · exact (hab rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
  · rcases htot b with rfl | rfl | rfl
    · exact (hb rfl).elim
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hab rfl).elim

private noncomputable def tripleEquiv (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun i : Fin 3 ↦ match i with | 0 => a | 1 => b | 2 => c)
    ((Finite.injective_iff_bijective).mp fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all)

private theorem det_ne_zero_of_submatrix_perm {p : ℕ} [Fact p.Prime]
    (M : Matrix (Fin 3) (Fin 3) (ZMod p)) (σr σc : Equiv.Perm (Fin 3))
    (h : (M.submatrix σr σc).det ≠ 0) : M.det ≠ 0 := by
  have h1 : ((M.submatrix σr id).submatrix id σc).det ≠ 0 := h
  rw [Matrix.det_permute', Matrix.det_permute] at h1
  intro h0
  rw [h0] at h1
  simp at h1

private theorem symbolicDet_ne_zero_three_of_good {L p : ℕ} [Fact p.Prime]
    (U : Fin 3 × Fin 3 → Fin L) (hnoEq : ¬ HasEqualCols U) (hnoRows : ¬ HasTwoConstRows U) :
    symbolicDet (p := p) U ≠ 0 := by
  classical
  suffices hex : ∃ val : Fin 3 × Fin L → ZMod p,
      (Matrix.of fun r t : Fin 3 ↦ val (r, U (r, t))).det ≠ 0 by
    obtain ⟨val, hval⟩ := hex
    intro hzero
    have hev := congrArg (MvPolynomial.eval val) hzero
    rw [map_zero, symbolicDet, RingHom.map_det] at hev
    have hm : (MvPolynomial.eval val).mapMatrix
        (Matrix.of fun r t : Fin 3 ↦ MvPolynomial.X (R := ZMod p) (r, U (r, t))) =
        Matrix.of fun r t : Fin 3 ↦ val (r, U (r, t)) := by
      ext r t
      simp [RingHom.mapMatrix_apply]
    rw [hm] at hev
    exact hval hev
  let rowConst (r : Fin 3) : Prop := ∀ t : Fin 3, U (r, t) = U (r, 0)
  let rowInj (r : Fin 3) : Prop := Function.Injective fun t : Fin 3 ↦ U (r, t)
  by_cases h3 : ∃ r₀ : Fin 3, rowInj r₀
  · -- Case 1: some row r₀ has 3 distinct entries
    obtain ⟨r₀, hr₀⟩ := h3
    have hnonconst : ∃ r₁ : Fin 3, r₁ ≠ r₀ ∧ ¬ rowConst r₁ := by
      by_contra hall
      push Not at hall
      obtain ⟨r₁, r₂, h10, h20, h12⟩ := fin3_exists_others r₀
      exact hnoRows ⟨r₁, r₂, h12, hall r₁ h10, hall r₂ h20⟩
    obtain ⟨r₁, hr10, hnc1⟩ := hnonconst
    obtain ⟨r₂, hr20, hr21⟩ := fin3_exists_third hr10.symm
    obtain ⟨t₁, ht₁⟩ : ∃ t₁ : Fin 3, U (r₁, t₁) ≠ U (r₁, 0) := by
      unfold rowConst at hnc1
      push Not at hnc1
      exact hnc1
    have ht1_ne0 : t₁ ≠ 0 := fun h ↦ ht₁ (h ▸ rfl)
    obtain ⟨t₂, ht2_0, ht2_1⟩ := fin3_exists_third ht1_ne0.symm
    let target : Fin 3 := if U (r₁, t₂) = U (r₁, t₁) then t₁ else t₂
    let val : Fin 3 × Fin L → ZMod p := fun ru ↦
      if ru.1 = r₀ then (if ru.2 = U (r₀, target) then 1 else 0)
      else if ru.1 = r₁ then (if ru.2 = U (r₁, t₁) then 1 else 0)
      else 1
    refine ⟨val, ?_⟩
    let σr := tripleEquiv r₀ r₁ r₂ hr10.symm hr20.symm hr21.symm
    let σc := tripleEquiv 0 t₁ t₂ ht1_ne0.symm ht2_0.symm ht2_1.symm
    refine det_ne_zero_of_submatrix_perm _ σr σc ?_
    have hr₀_eq : ∀ t : Fin 3, (U (r₀, t) = U (r₀, target)) ↔ t = target := fun t ↦
      ⟨fun h ↦ hr₀ h, fun h ↦ h ▸ rfl⟩
    have hv0 : ∀ t : Fin 3, val (r₀, U (r₀, t)) = if t = target then 1 else 0 := fun t ↦ by
      simp [val, hr₀_eq t]
    have hv10 : val (r₁, U (r₁, 0)) = 0 := by simp [val, hr10, Ne.symm ht₁]
    have hv11 : val (r₁, U (r₁, t₁)) = 1 := by simp [val, hr10]
    have hv2 : ∀ t : Fin 3, val (r₂, U (r₂, t)) = 1 := fun t ↦ by simp [val, hr20, hr21]
    rw [Matrix.det_fin_three]
    by_cases hcase : U (r₁, t₂) = U (r₁, t₁)
    · have htarget : target = t₁ := by simp [target, hcase]
      have hv12 : val (r₁, U (r₁, t₂)) = 1 := by simp [val, hr10, hcase]
      simp only [Matrix.submatrix_apply, Matrix.of_apply, σr, σc, tripleEquiv,
        Equiv.ofBijective_apply, hv0, hv10, hv11, hv12, hv2, htarget,
        ht1_ne0.symm, ht2_1, ↓reduceIte]
      norm_num
    · have htarget : target = t₂ := by simp [target, hcase]
      have hv12 : val (r₁, U (r₁, t₂)) = 0 := by simp [val, hr10, hcase]
      simp only [Matrix.submatrix_apply, Matrix.of_apply, σr, σc, tripleEquiv,
        Equiv.ofBijective_apply, hv0, hv10, hv11, hv12, hv2, htarget,
        ht2_0.symm, ht2_1.symm, ↓reduceIte]
      norm_num
  · -- Case 2: no row has 3 distinct values; find two rows with distinct singleton columns
    push Not at h3
    have hex_sing : ∀ r : Fin 3, ¬ rowConst r →
        ∃ s : Fin 3, ∀ t : Fin 3, t ≠ s → U (r, t) ≠ U (r, s) := by
      intro r hnc
      have hni := h3 r
      unfold rowInj Function.Injective at hni
      push Not at hni
      obtain ⟨a, b, hab, hne⟩ := hni
      obtain ⟨s, hsa, hsb⟩ := fin3_exists_third hne
      have htot := fin3_exhaustive hne hsa.symm hsb.symm
      have hne_s : U (r, s) ≠ U (r, a) := by
        intro heq
        apply hnc
        intro t
        have h0 : U (r, 0) = U (r, a) := by
          rcases htot 0 with h | h | h <;> simp [h, hab, heq]
        rcases htot t with h | h | h <;> simp [h, hab, heq, h0]
      refine ⟨s, fun t hts ↦ ?_⟩
      rcases htot t with rfl | rfl | rfl
      · exact hne_s.symm
      · rw [← hab]; exact hne_s.symm
      · exact (hts rfl).elim
    have hex_pair : ∃ (r₁ r₂ : Fin 3) (s₁ s₂ : Fin 3),
        r₁ ≠ r₂ ∧ s₁ ≠ s₂ ∧
        (∀ t : Fin 3, t ≠ s₁ → U (r₁, t) ≠ U (r₁, s₁)) ∧
        (∀ t : Fin 3, t ≠ s₂ → U (r₂, t) ≠ U (r₂, s₂)) := by
      have htwo : ∃ r₁ r₂ : Fin 3, r₁ ≠ r₂ ∧ ¬ rowConst r₁ ∧ ¬ rowConst r₂ := by
        by_cases h0 : rowConst 0
        · refine ⟨1, 2, by decide, ?_, ?_⟩
          · intro h1; exact hnoRows ⟨0, 1, by decide, h0, h1⟩
          · intro h2; exact hnoRows ⟨0, 2, by decide, h0, h2⟩
        · by_cases h1 : rowConst 1
          · refine ⟨0, 2, by decide, h0, ?_⟩
            intro h2; exact hnoRows ⟨1, 2, by decide, h1, h2⟩
          · exact ⟨0, 1, by decide, h0, h1⟩
      obtain ⟨r₁, r₂, hr12, hnc1, hnc2⟩ := htwo
      obtain ⟨s₁, hs₁⟩ := hex_sing r₁ hnc1
      obtain ⟨s₂, hs₂⟩ := hex_sing r₂ hnc2
      by_cases hs : s₁ = s₂
      · subst hs
        obtain ⟨r₃, hr31, hr32⟩ := fin3_exists_third hr12
        obtain ⟨c₁, c₂, hc1s, hc2s, hc12⟩ := fin3_exists_others s₁
        have hpair_eq : ∀ r : Fin 3, (∀ t : Fin 3, t ≠ s₁ → U (r, t) ≠ U (r, s₁)) →
            U (r, c₁) = U (r, c₂) := by
          intro r hrs
          have hni := h3 r
          unfold rowInj Function.Injective at hni
          push Not at hni
          obtain ⟨a, b, hab, hne⟩ := hni
          have ha : a ≠ s₁ := fun h ↦ hrs b (h ▸ hne.symm) (h ▸ hab.symm)
          have hb : b ≠ s₁ := fun h ↦ hrs a (h ▸ hne) (h ▸ hab)
          rcases fin3_pair_eq hc1s hc2s hc12 ha hb hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab
          · exact hab.symm
        have htot_r := fin3_exhaustive hr12 hr31.symm hr32.symm
        have hnc3 : ¬ rowConst r₃ := by
          intro hc3
          apply hnoEq
          rw [hasEqualCols_iff]
          refine ⟨c₁, c₂, hc12, fun r ↦ ?_⟩
          rcases htot_r r with h | h | h
          · rw [h]; exact hpair_eq r₁ hs₁
          · rw [h]; exact hpair_eq r₂ hs₂
          · rw [h, hc3 c₁, hc3 c₂]
        obtain ⟨s₃, hs₃⟩ := hex_sing r₃ hnc3
        have hs3_ne : s₃ ≠ s₁ := by
          intro heq
          subst heq
          apply hnoEq
          rw [hasEqualCols_iff]
          refine ⟨c₁, c₂, hc12, fun r ↦ ?_⟩
          rcases htot_r r with h | h | h
          · rw [h]; exact hpair_eq r₁ hs₁
          · rw [h]; exact hpair_eq r₂ hs₂
          · rw [h]; exact hpair_eq r₃ hs₃
        exact ⟨r₁, r₃, s₁, s₃, hr31.symm, hs3_ne.symm, hs₁, hs₃⟩
      · exact ⟨r₁, r₂, s₁, s₂, hr12, hs, hs₁, hs₂⟩
    obtain ⟨r₁, r₂, s₁, s₂, hr12, hs12, hs₁, hs₂⟩ := hex_pair
    obtain ⟨r₃, hr31, hr32⟩ := fin3_exists_third hr12
    obtain ⟨s₃, hs31, hs32⟩ := fin3_exists_third hs12
    let val : Fin 3 × Fin L → ZMod p := fun ru ↦
      if ru.1 = r₁ then (if ru.2 = U (r₁, s₁) then 1 else 0)
      else if ru.1 = r₂ then (if ru.2 = U (r₂, s₂) then 1 else 0)
      else 1
    refine ⟨val, ?_⟩
    let σr := tripleEquiv r₁ r₂ r₃ hr12 hr31.symm hr32.symm
    let σc := tripleEquiv s₁ s₂ s₃ hs12 hs31.symm hs32.symm
    refine det_ne_zero_of_submatrix_perm _ σr σc ?_
    have hv1 : ∀ t : Fin 3, val (r₁, U (r₁, t)) = if t = s₁ then 1 else 0 := fun t ↦ by
      by_cases ht : t = s₁
      · subst ht; simp [val]
      · simp [val, ht, hs₁ t ht]
    have hv2 : ∀ t : Fin 3, val (r₂, U (r₂, t)) = if t = s₂ then 1 else 0 := fun t ↦ by
      by_cases ht : t = s₂
      · subst ht; simp [val, hr12.symm]
      · simp [val, hr12.symm, ht, hs₂ t ht]
    have hv3 : ∀ t : Fin 3, val (r₃, U (r₃, t)) = 1 := fun t ↦ by simp [val, hr31, hr32]
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, Matrix.of_apply, σr, σc, tripleEquiv,
      Equiv.ofBijective_apply, hv1, hv2, hv3, hs12, hs12.symm, hs31, hs32, ↓reduceIte]
    norm_num

private theorem card_hasTwoConstRows_mul_pow_le (L : ℕ)
    [DecidablePred (HasTwoConstRows (L := L))] :
    (Finset.univ.filter (fun U : Fin 3 × Fin 3 → Fin L ↦ HasTwoConstRows U)).card * L ^ 4 ≤
      3 * L ^ 9 := by
  let singleConst (r₁ r₂ : Fin 3) : Finset (Fin 3 × Fin 3 → Fin L) :=
    Finset.univ.filter fun U ↦
      (∀ t : Fin 3, U (r₁, t) = U (r₁, 0)) ∧ (∀ t : Fin 3, U (r₂, t) = U (r₂, 0))
  have hcard_pair : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ → (singleConst r₁ r₂).card * L ^ 4 = L ^ 9 := by
    intro r₁ r₂ hne
    obtain ⟨r₃, hr31, hr32⟩ := fin3_exists_third hne
    have htot := fin3_exhaustive hne hr31.symm hr32.symm
    have hbij : (singleConst r₁ r₂).card = Fintype.card (Fin L × Fin L × (Fin 3 → Fin L)) := by
      refine Finset.card_bij (fun U _ ↦ (U (r₁, 0), U (r₂, 0), fun t ↦ U (r₃, t)))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro U₁ hU₁ U₂ hU₂ heq
        have h1 := (Finset.mem_filter.mp hU₁).2
        have h2 := (Finset.mem_filter.mp hU₂).2
        have ha : U₁ (r₁, 0) = U₂ (r₁, 0) := congrArg Prod.fst heq
        have hb : U₁ (r₂, 0) = U₂ (r₂, 0) := congrArg (fun x ↦ x.2.1) heq
        have hc : (fun t ↦ U₁ (r₃, t)) = (fun t ↦ U₂ (r₃, t)) :=
          congrArg (fun x ↦ x.2.2) heq
        funext ⟨r, t⟩
        rcases htot r with rfl | rfl | rfl
        · rw [h1.1 t, h2.1 t, ha]
        · rw [h1.2 t, h2.2 t, hb]
        · exact congrFun hc t
      · rintro ⟨a, b, f⟩ _
        let U : Fin 3 × Fin 3 → Fin L := fun rc ↦
          if rc.1 = r₁ then a else if rc.1 = r₂ then b else f rc.2
        refine ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · intro t; simp [U]
        · intro t; simp [U, hne.symm]
        · ext
          · simp [U]
          · simp [U, hne.symm]
          · simp [U, hr31, hr32]
    rw [hbij]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring
  have hsub :
      Finset.univ.filter (fun U : Fin 3 × Fin 3 → Fin L ↦ HasTwoConstRows U) ⊆
      singleConst 0 1 ∪ singleConst 0 2 ∪ singleConst 1 2 := by
    intro U hU
    obtain ⟨r₁, r₂, hne, h1, h2⟩ := (Finset.mem_filter.mp hU).2
    fin_cases r₁ <;> fin_cases r₂
    · exact (hne rfl).elim
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩))
    · exact (hne rfl).elim
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩)
    · exact (hne rfl).elim
  have hle :
      (Finset.univ.filter (fun U : Fin 3 × Fin 3 → Fin L ↦ HasTwoConstRows U)).card ≤
      (singleConst 0 1).card + (singleConst 0 2).card + (singleConst 1 2).card := by
    calc
      _ ≤ (singleConst 0 1 ∪ singleConst 0 2 ∪ singleConst 1 2).card := Finset.card_le_card hsub
      _ ≤ (singleConst 0 1 ∪ singleConst 0 2).card + (singleConst 1 2).card :=
          Finset.card_union_le _ _
      _ ≤ (singleConst 0 1).card + (singleConst 0 2).card + (singleConst 1 2).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
  calc
    (Finset.univ.filter (fun U : Fin 3 × Fin 3 → Fin L ↦ HasTwoConstRows U)).card * L ^ 4
      ≤ ((singleConst 0 1).card + (singleConst 0 2).card + (singleConst 1 2).card) * L ^ 4 :=
        Nat.mul_le_mul_right _ hle
    _ = (singleConst 0 1).card * L ^ 4 + (singleConst 0 2).card * L ^ 4 +
        (singleConst 1 2).card * L ^ 4 := by ring
    _ = L ^ 9 + L ^ 9 + L ^ 9 := by
        rw [hcard_pair 0 1 (by decide), hcard_pair 0 2 (by decide), hcard_pair 1 2 (by decide)]
    _ = 3 * L ^ 9 := by ring

/-- Unconditional `k = 3` solvability lower bound in the Random-Sets Model (zero extra
assumptions): for every `L ≥ 1` and prime `p` with `3 * L ≤ p - 1` and `9 < p`,
`Pr[M is full-rank] ≥ 1 - 3 / L^3 - 3 / L^4 - 3 / (p - 9)`. -/
theorem randomSets_fullRank_prob_ge_k3 {L p : ℕ} [Fact p.Prime]
    (hL : 1 ≤ L) (h3L : 3 * L ≤ p - 1) (hp9 : 9 < p) :
    have : Nonempty (RandomSetsSample 3 L p) := nonempty_randomSetsSample hL h3L
    1 - (3 : ℝ) / (L : ℝ) ^ 3 - (3 : ℝ) / (L : ℝ) ^ 4 - (3 : ℝ) / ((p : ℝ) - 9) ≤
      ((randomSetsPMF 3 L p).toOuterMeasure {x | (randomMatrix x.1 x.2).rank = 3}).toReal := by
  intro hneS
  have hneU : Nonempty (Fin 3 × Fin 3 → Fin L) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hsym := randomSets_fullRank_prob_ge_symbolic (k := 3) (L := L) (p := p) hL h3L (by omega)
  dsimp only at hsym
  suffices halg :
      ((Cslib.Probability.PMF.uniformOfFintype (Fin 3 × Fin 3 → Fin L)).toOuterMeasure
        {U | symbolicDet (p := p) U = 0}).toReal ≤
      (3 : ℝ) / (L : ℝ) ^ 3 + (3 : ℝ) / (L : ℝ) ^ 4 by
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    have h9 : (3 : ℝ) ^ 2 = 9 := by norm_num
    rw [h3, h9] at hsym
    linarith
  have : DecidablePred (· ∈ {U : Fin 3 × Fin 3 → Fin L | symbolicDet (p := p) U = 0}) :=
    Classical.decPred _
  have : DecidablePred (HasEqualCols (k := 3) (L := L)) := Classical.decPred _
  have : DecidablePred (HasTwoConstRows (L := L)) := Classical.decPred _
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  let Alg := Finset.univ.filter fun U : Fin 3 × Fin 3 → Fin L ↦
    U ∈ {V | symbolicDet (p := p) V = 0}
  let EqC := Finset.univ.filter fun U : Fin 3 × Fin 3 → Fin L ↦ HasEqualCols U
  let TwoR := Finset.univ.filter fun U : Fin 3 × Fin 3 → Fin L ↦ HasTwoConstRows U
  have hsub : Alg ⊆ EqC ∪ TwoR := by
    intro U hU
    have h0 : symbolicDet (p := p) U = 0 := (Finset.mem_filter.mp hU).2
    by_cases h1 : HasEqualCols U
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · by_cases h2 : HasTwoConstRows U
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      · exact (symbolicDet_ne_zero_three_of_good (p := p) U h1 h2 h0).elim
  have hcard_le : Alg.card ≤ EqC.card + TwoR.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcardU : Fintype.card (Fin 3 × Fin 3 → Fin L) = L ^ 9 := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hEq_nat : EqC.card * L ^ 3 ≤ 3 * L ^ 9 := by
    simpa [Nat.choose] using card_hasEqualCols_mul_pow_le 3 L
  have hTwo_nat : TwoR.card * L ^ 4 ≤ 3 * L ^ 9 := card_hasTwoConstRows_mul_pow_le L
  have hEq_r : (EqC.card : ℝ) / (L : ℝ) ^ 9 ≤ 3 / (L : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hEq_nat
  have hTwo_r : (TwoR.card : ℝ) / (L : ℝ) ^ 9 ≤ 3 / (L : ℝ) ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hTwo_nat
  rw [hcardU]
  have hcast : (Alg.card : ℝ) ≤ (EqC.card : ℝ) + (TwoR.card : ℝ) := by exact_mod_cast hcard_le
  calc
    (Alg.card : ℝ) / ((L ^ 9 : ℕ) : ℝ)
      = (Alg.card : ℝ) / (L : ℝ) ^ 9 := by push_cast; rfl
    _ ≤ ((EqC.card : ℝ) + (TwoR.card : ℝ)) / (L : ℝ) ^ 9 :=
        div_le_div_of_nonneg_right hcast (by positivity)
    _ = (EqC.card : ℝ) / (L : ℝ) ^ 9 + (TwoR.card : ℝ) / (L : ℝ) ^ 9 := add_div _ _ _
    _ ≤ 3 / (L : ℝ) ^ 3 + 3 / (L : ℝ) ^ 4 := add_le_add hEq_r hTwo_r

/-- Intended-domain joint non-vacuity witness for `randomSets_fullRank_prob_ge` and
`randomSets_fullRank_prob_ge_k3` at non-degenerate parameters `k = 3, L = 4, p = 101`: the sample
space is nonempty and the full-rank probability strictly exceeds `9 / 10`. -/
theorem randomSets_repair_nonvacuity :
    have : Fact (Nat.Prime 101) := ⟨by decide⟩
    have : Nonempty (RandomSetsSample 3 4 101) :=
      nonempty_randomSetsSample (by decide) (by decide)
    (9 / 10 : ℝ) <
      ((randomSetsPMF 3 4 101).toOuterMeasure {x | (randomMatrix x.1 x.2).rank = 3}).toReal := by
  intro hp101 hne
  have hbound := randomSets_fullRank_prob_ge_k3 (L := 4) (p := 101) (by decide) (by decide)
    (by decide)
  dsimp only at hbound
  have hnum : (9 / 10 : ℝ) <
      1 - (3 : ℝ) / ((4 : ℕ) : ℝ) ^ 3 - (3 : ℝ) / ((4 : ℕ) : ℝ) ^ 4 -
        (3 : ℝ) / (((101 : ℕ) : ℝ) - 9) := by
    norm_num
  exact lt_of_lt_of_le hnum hbound

end Papers.arxiv_2607_20830

end
