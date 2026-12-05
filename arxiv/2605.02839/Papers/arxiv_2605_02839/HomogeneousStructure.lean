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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2605_02839.Defs
public import Papers.arxiv_2605_02839.ThreeOperators
public import Papers.arxiv_2605_02839.Normalization
import Mathlib.Data.Finsupp.Weight
import all Papers.arxiv_2605_02839.Normalization

/-!
# Homogeneous Polynomial Structure of Normal Form Coefficients

Formalization of Sections 2.2 and 6 of D. Treschev, *Combinatorics of Hamiltonian Normal Forms*
(`arXiv:2605.02839` v2): Definition 2.1, polynomial lifting of operators
(`genericHom`, `polyPoissonBracket`, `polyDiagOp`, `polyOpB`, `polyOpA`, `polyIdSubOpA`,
`polyOpLambdaGen`, `polyOpLambdaTrue`, `polyHomEval`, `evalPolySeries`), Lemma 6.1
(`\label{lem:homo}`, `lem_homo_gen` and `lem_homo_true` with superscript $m - 2 + 2s$), Theorem 2
(`\label{theo:N}`, `theo_N`), and finiteness (`finite_structured_monomials`). All proofs use
standard Lean axioms only.
-/

namespace Papers.arxiv_2605_02839
open scoped BigOperators
open MvPowerSeries
public section
variable {n : ℕ}

/-! ## 1. Definition 2.1: Taylor-Coefficient Polynomials, Degree, Weight, and Structure -/

/-- Polynomial ring $\mathbb{C}[H_{\alpha'\beta'}]$ in the formal Taylor coefficients of $H_*$. -/
abbrev CoeffPoly (n : ℕ) : Type := MvPolynomial (PhaseVar n →₀ ℕ) ℂ
/-- Formal power series in $(x_1,\ldots,x_n,y_1,\ldots,y_n)$ with coefficients in `CoeffPoly n`. -/
abbrev PolySeries (n : ℕ) : Type := MvPowerSeries (PhaseVar n) (CoeffPoly n)

/-- Degree $\deg_{H_*}(M) = \sum_{\alpha',\beta'} u_{\alpha'\beta'}$ of a monomial $M$ in the
Taylor-coefficient indeterminates $H_{\alpha'\beta'}$ (Definition 2.1). -/
def degH (u : (PhaseVar n →₀ ℕ) →₀ ℕ) : ℕ := u.sum fun _ k => k
theorem degH_def (u : (PhaseVar n →₀ ℕ) →₀ ℕ) : degH u = u.sum fun _ k => k := by rfl
@[simp] theorem degH_zero : degH (0 : (PhaseVar n →₀ ℕ) →₀ ℕ) = 0 := by simp [degH]
@[simp] theorem degH_single (e : PhaseVar n →₀ ℕ) (k : ℕ) : degH (Finsupp.single e k) = k := by
  simp [degH]
@[simp] theorem degH_add (u₁ u₂ : (PhaseVar n →₀ ℕ) →₀ ℕ) : degH (u₁ + u₂) = degH u₁ + degH u₂ :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

/-- Weight $w(M) = \sum_j (\alpha^{(j)}, \beta^{(j)}) \in \mathbb{Z}_+^{2n}$ of a monomial $M$ in
the Taylor-coefficient indeterminates $H_{\alpha'\beta'}$ (Definition 2.1). -/
noncomputable def weightH (u : (PhaseVar n →₀ ℕ) →₀ ℕ) : PhaseVar n →₀ ℕ := u.sum fun e k => k • e
theorem weightH_def (u : (PhaseVar n →₀ ℕ) →₀ ℕ) : weightH u = u.sum fun e k => k • e := by rfl
@[simp] theorem weightH_zero : weightH (0 : (PhaseVar n →₀ ℕ) →₀ ℕ) = 0 := by simp [weightH]
@[simp] theorem weightH_single (e : PhaseVar n →₀ ℕ) (k : ℕ) :
    weightH (Finsupp.single e k) = k • e := by simp [weightH]
@[simp] theorem weightH_add (u₁ u₂ : (PhaseVar n →₀ ℕ) →₀ ℕ) :
    weightH (u₁ + u₂) = weightH u₁ + weightH u₂ :=
  Finsupp.sum_add_index' (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)

/-- Monomial structure condition (eq. (2.5)): all factors $H_{\alpha'\beta'}$
have $|\alpha'| + |\beta'| \ge 3$, $\deg_{H_*}(u) = s$, and $w(u) = d + T$ for some
$T \in \mathbb{Z}_+^{2n}$ with $\delta(T) = 0$ and $|T| = 2s - 2$. -/
def SatisfiesWeightCond (s : ℕ) (d : PhaseVar n →₀ ℕ) (u : (PhaseVar n →₀ ℕ) →₀ ℕ) : Prop :=
  (∀ e ∈ u.support, 3 ≤ totalDeg e) ∧ degH u = s ∧
    ∃ T : PhaseVar n →₀ ℕ, weightH u = d + T ∧ deltaOf T = 0 ∧ totalDeg T = 2 * s - 2
theorem satisfiesWeightCond_iff (s : ℕ) (d : PhaseVar n →₀ ℕ) (u : (PhaseVar n →₀ ℕ) →₀ ℕ) :
    SatisfiesWeightCond s d u ↔
      (∀ e ∈ u.support, 3 ≤ totalDeg e) ∧ degH u = s ∧
        ∃ T : PhaseVar n →₀ ℕ, weightH u = d + T ∧ deltaOf T = 0 ∧ totalDeg T = 2 * s - 2 :=
  Iff.rfl

/-- A polynomial-coefficient formal series `P : PolySeries n` is `(s, m)`-structured if it is
homogeneous of phase-space degree $m$ and every monomial in every coefficient satisfies
`SatisfiesWeightCond s d u`. -/
def IsStructuredPolySeries (s m : ℕ) (P : PolySeries n) : Prop :=
  (∀ d, totalDeg d ≠ m → MvPowerSeries.coeff d P = 0) ∧
    (∀ d, ∀ u ∈ (MvPowerSeries.coeff d P).support, SatisfiesWeightCond s d u)
theorem isStructuredPolySeries_iff (s m : ℕ) (P : PolySeries n) :
    IsStructuredPolySeries s m P ↔
      (∀ d, totalDeg d ≠ m → MvPowerSeries.coeff d P = 0) ∧
        (∀ d, ∀ u ∈ (MvPowerSeries.coeff d P).support, SatisfiesWeightCond s d u) := Iff.rfl

private theorem coeff_polySmul (c : ℂ) (P : PolySeries n) (d : PhaseVar n →₀ ℕ) :
    MvPowerSeries.coeff d (c • P) = c • MvPowerSeries.coeff d P := by rfl
private theorem support_C_mul_subset (c : ℂ) (p : CoeffPoly n) :
    (MvPolynomial.C c * p).support ⊆ p.support := fun _ hu => by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hu
  exact MvPolynomial.mem_support_iff.mpr fun h => hu (by simp [h])

theorem isStructuredPolySeries_zero (s m : ℕ) : IsStructuredPolySeries s m (0 : PolySeries n) :=
  ⟨fun _ _ => map_zero _, fun _ _ hu => by simp at hu⟩
theorem isStructuredPolySeries_add {s m : ℕ} {P Q : PolySeries n}
    (hP : IsStructuredPolySeries s m P) (hQ : IsStructuredPolySeries s m Q) :
    IsStructuredPolySeries s m (P + Q) :=
  ⟨fun d hd => by rw [map_add, hP.1 d hd, hQ.1 d hd, add_zero], fun d u hu => by
    rw [map_add] at hu
    exact (Finset.mem_union.mp (MvPolynomial.support_add hu)).elim (hP.2 d u) (hQ.2 d u)⟩
theorem isStructuredPolySeries_sub {s m : ℕ} {P Q : PolySeries n}
    (hP : IsStructuredPolySeries s m P) (hQ : IsStructuredPolySeries s m Q) :
    IsStructuredPolySeries s m (P - Q) :=
  ⟨fun d hd => by rw [map_sub, hP.1 d hd, hQ.1 d hd, sub_zero], fun d u hu => by
    rw [map_sub, show MvPowerSeries.coeff d P - MvPowerSeries.coeff d Q =
        MvPowerSeries.coeff d P + MvPolynomial.C (-1) * MvPowerSeries.coeff d Q by
          simp [sub_eq_add_neg]] at hu
    exact (Finset.mem_union.mp (MvPolynomial.support_add hu)).elim (hP.2 d u)
      fun h => hQ.2 d u (support_C_mul_subset (-1) _ h)⟩
theorem isStructuredPolySeries_smul {s m : ℕ} (c : ℂ) {P : PolySeries n}
    (hP : IsStructuredPolySeries s m P) : IsStructuredPolySeries s m (c • P) :=
  ⟨fun d hd => by rw [coeff_polySmul, hP.1 d hd, smul_zero], fun d u hu => by
    rw [coeff_polySmul, MvPolynomial.smul_eq_C_mul] at hu
    exact hP.2 d u (support_C_mul_subset c _ hu)⟩
theorem isStructuredPolySeries_sum {ι : Type*} (t : Finset ι) (s m : ℕ)
    (f : ι → PolySeries n) (hf : ∀ i ∈ t, IsStructuredPolySeries s m (f i)) :
    IsStructuredPolySeries s m (∑ i ∈ t, f i) := by
  classical induction t using Finset.induction_on with
  | empty => simpa using isStructuredPolySeries_zero s m
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isStructuredPolySeries_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ## 2. Polynomial Lifting of Operators and Evaluation Homomorphism -/

/-- Generic degree-$j$ homogeneous polynomial $\sum_{|\alpha|+|\beta|=j} H_{\alpha\beta}
x^\alpha y^\beta$ in `PolySeries n`. -/
noncomputable def genericHom (j : ℕ) : PolySeries n :=
  fun d => if totalDeg d = j then MvPolynomial.X d else 0
@[simp] theorem coeff_genericHom (j : ℕ) (d : PhaseVar n →₀ ℕ) :
    MvPowerSeries.coeff d (genericHom j) =
      if totalDeg d = j then MvPolynomial.X d else 0 := by rfl
/-- Evaluation ring homomorphism `PolySeries n →+* FormalSeries n` specializing each indeterminate
$H_{\alpha'\beta'}$ to the Taylor coefficient `coeff e H` of a concrete series `H`. -/
noncomputable def evalPolySeries (H : FormalSeries n) : PolySeries n →+* FormalSeries n :=
  MvPowerSeries.map (MvPolynomial.eval fun e => coeff e H)
@[simp] theorem coeff_evalPolySeries (H : FormalSeries n) (P : PolySeries n)
    (d : PhaseVar n →₀ ℕ) :
    coeff d (evalPolySeries H P) =
      MvPolynomial.eval (fun e => coeff e H) (MvPowerSeries.coeff d P) :=
  MvPowerSeries.coeff_map _ _ _
theorem evalPolySeries_smul (H : FormalSeries n) (c : ℂ) (P : PolySeries n) :
    evalPolySeries H (c • P) = c • evalPolySeries H P := by
  ext d; rw [coeff_evalPolySeries, coeff_polySmul, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.eval_C, map_smul, coeff_evalPolySeries, smul_eq_mul]
theorem evalPolySeries_genericHom (H : FormalSeries n) (j : ℕ) :
    evalPolySeries H (genericHom j) = homPart j H := by
  ext d; rw [coeff_evalPolySeries, coeff_genericHom, coeff_homPart]; split_ifs <;> simp
theorem isStructuredPolySeries_genericHom {m : ℕ} (hm : 3 ≤ m) :
    IsStructuredPolySeries 1 m (genericHom m : PolySeries n) := by
  refine ⟨fun d hd => by simp [coeff_genericHom, hd], fun d u hu => ?_⟩
  rw [coeff_genericHom] at hu; split_ifs at hu with hd
  · rw [MvPolynomial.support_X, Finset.mem_singleton] at hu; subst hu
    refine ⟨fun e he => ?_, by simp, 0, by simp, by ext j; simp, by simp⟩
    have hed : e = d := Finset.mem_singleton.mp (Finsupp.support_single_subset he); subst hed; omega
  · simp at hu

/-- Canonical Poisson bracket lifted to `PolySeries n`. -/
noncomputable def polyPoissonBracket (P₁ P₂ : PolySeries n) : PolySeries n :=
  ∑ j : Fin n,
    (MvPowerSeries.pderiv (Sum.inr j) P₁ * MvPowerSeries.pderiv (Sum.inl j) P₂ -
      MvPowerSeries.pderiv (Sum.inl j) P₁ * MvPowerSeries.pderiv (Sum.inr j) P₂)
theorem polyPoissonBracket_def (P₁ P₂ : PolySeries n) :
    polyPoissonBracket P₁ P₂ =
      ∑ j : Fin n,
        (MvPowerSeries.pderiv (Sum.inr j) P₁ * MvPowerSeries.pderiv (Sum.inl j) P₂ -
          MvPowerSeries.pderiv (Sum.inl j) P₁ * MvPowerSeries.pderiv (Sum.inr j) P₂) := by rfl
private theorem evalPolySeries_pderiv (H : FormalSeries n) (v : PhaseVar n) (P : PolySeries n) :
    evalPolySeries H (MvPowerSeries.pderiv v P) = MvPowerSeries.pderiv v (evalPolySeries H P) := by
  ext d; simp [coeff_evalPolySeries, MvPowerSeries.coeff_pderiv]
theorem evalPolySeries_polyPoissonBracket (H : FormalSeries n) (P₁ P₂ : PolySeries n) :
    evalPolySeries H (polyPoissonBracket P₁ P₂) =
      poissonBracket (evalPolySeries H P₁) (evalPolySeries H P₂) := by
  rw [polyPoissonBracket_def, poissonBracket_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    simp only [map_sub, map_mul, evalPolySeries_pderiv, pderivX_apply, pderivY_apply]

/-- Diagonal operator on `PolySeries n` multiplying the `d`-th coefficient by `c d : ℂ`. -/
noncomputable def polyDiagOp (c : (PhaseVar n →₀ ℕ) → ℂ) (P : PolySeries n) : PolySeries n :=
  fun d => MvPolynomial.C (c d) * MvPowerSeries.coeff d P
@[simp] theorem coeff_polyDiagOp (c : (PhaseVar n →₀ ℕ) → ℂ) (P : PolySeries n)
    (d : PhaseVar n →₀ ℕ) :
    MvPowerSeries.coeff d (polyDiagOp c P) =
      MvPolynomial.C (c d) * MvPowerSeries.coeff d P := by rfl
/-- Polynomial lifting of $\mathcal{B}$. -/
noncomputable def polyOpB (lam : Fin n → ℂ) (P : PolySeries n) : PolySeries n :=
  polyDiagOp (fun d => if freqPairing lam d = 0 then 0 else (freqPairing lam d)⁻¹) P
/-- Polynomial lifting of $\mathcal{A}$. -/
noncomputable def polyOpA (lam : Fin n → ℂ) (P : PolySeries n) : PolySeries n :=
  polyDiagOp (fun d => if freqPairing lam d = 0 then 1 else 0) P
/-- Polynomial lifting of $I - \mathcal{A}$. -/
noncomputable def polyIdSubOpA (lam : Fin n → ℂ) (P : PolySeries n) : PolySeries n :=
  polyDiagOp (fun d => if freqPairing lam d = 0 then 0 else 1) P
private theorem coeff_evalPolySeries_polyDiagOp (H : FormalSeries n)
    (c : (PhaseVar n →₀ ℕ) → ℂ) (P : PolySeries n) (d : PhaseVar n →₀ ℕ) :
    coeff d (evalPolySeries H (polyDiagOp c P)) = c d * coeff d (evalPolySeries H P) := by
  simp [coeff_evalPolySeries, coeff_polyDiagOp]

theorem evalPolySeries_polyDiagOp_one (H : FormalSeries n) (P : PolySeries n) :
    evalPolySeries H (polyDiagOp (fun _ => 1) P) =
      (LinearMap.id : FormalSeries n →ₗ[ℂ] FormalSeries n) (evalPolySeries H P) := by
  ext d; simp
theorem evalPolySeries_polyOpB (H : FormalSeries n) (lam : Fin n → ℂ) (P : PolySeries n) :
    evalPolySeries H (polyOpB lam P) = opB lam (evalPolySeries H P) := by
  ext d; rw [polyOpB, coeff_evalPolySeries_polyDiagOp, coeff_opB]
  split_ifs <;> simp [div_eq_inv_mul]
theorem evalPolySeries_polyOpA (H : FormalSeries n) (lam : Fin n → ℂ) (P : PolySeries n) :
    evalPolySeries H (polyOpA lam P) = opA lam (evalPolySeries H P) := by
  ext d; rw [polyOpA, coeff_evalPolySeries_polyDiagOp, coeff_opA]; split_ifs <;> simp
theorem evalPolySeries_polyIdSubOpA (H : FormalSeries n) (lam : Fin n → ℂ) (P : PolySeries n) :
    evalPolySeries H (polyIdSubOpA lam P) =
      ((LinearMap.id : FormalSeries n →ₗ[ℂ] FormalSeries n) - opA lam) (evalPolySeries H P) := by
  ext d; rw [polyIdSubOpA, coeff_evalPolySeries_polyDiagOp, LinearMap.sub_apply,
    LinearMap.id_apply, map_sub, coeff_opA]; split_ifs <;> simp
theorem isStructuredPolySeries_polyDiagOp (c : (PhaseVar n →₀ ℕ) → ℂ) {s m : ℕ}
    {P : PolySeries n} (hP : IsStructuredPolySeries s m P) :
    IsStructuredPolySeries s m (polyDiagOp c P) :=
  ⟨fun d hd => by rw [coeff_polyDiagOp, hP.1 d hd, mul_zero],
    fun d u hu => hP.2 d u (support_C_mul_subset (c d) _ hu)⟩
theorem isStructuredPolySeries_polyOpA (lam : Fin n → ℂ) {s m : ℕ} {P : PolySeries n}
    (hP : IsStructuredPolySeries s m P) : IsStructuredPolySeries s m (polyOpA lam P) :=
  isStructuredPolySeries_polyDiagOp _ hP
theorem isStructuredPolySeries_polyOpB (lam : Fin n → ℂ) {s m : ℕ} {P : PolySeries n}
    (hP : IsStructuredPolySeries s m P) : IsStructuredPolySeries s m (polyOpB lam P) :=
  isStructuredPolySeries_polyDiagOp _ hP

private theorem deltaOf_pair_single (j : Fin n) :
    deltaOf (Finsupp.single (Sum.inl j : PhaseVar n) 1 +
      Finsupp.single (Sum.inr j : PhaseVar n) 1) = 0 := by
  ext k; simp only [deltaOf_apply, Finsupp.add_apply, Pi.zero_apply]
  by_cases hkj : j = k
  · subst hkj; simp
  · simp [Finsupp.single_eq_of_ne, hkj]
private theorem isStructuredPolySeries_pderiv_mul {s₁ s₂ m₁ m₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    {P Q : PolySeries n} (hP : IsStructuredPolySeries s₁ m₁ P) (hQ : IsStructuredPolySeries s₂ m₂ Q)
    (v₁ v₂ : PhaseVar n) (j : Fin n)
    (hv : Finsupp.single v₁ 1 + Finsupp.single v₂ 1 =
      Finsupp.single (Sum.inl j : PhaseVar n) 1 + Finsupp.single (Sum.inr j : PhaseVar n) 1) :
    IsStructuredPolySeries (s₁ + s₂) (m₁ + m₂ - 2)
      (MvPowerSeries.pderiv v₁ P * MvPowerSeries.pderiv v₂ Q) := by
  classical
  have h1s : totalDeg (Finsupp.single v₁ 1) = 1 := by rcases v₁ with k | k <;> simp
  have h2s : totalDeg (Finsupp.single v₂ 1) = 1 := by rcases v₂ with k | k <;> simp
  refine ⟨fun d hd => ?_, fun d u hu => ?_⟩
  · rw [MvPowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp => ?_
    rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv]
    have : totalDeg p.1 + totalDeg p.2 = totalDeg d := by
      rw [← totalDeg_add, Finset.mem_antidiagonal.mp hp]
    by_cases h1 : totalDeg (p.1 + Finsupp.single v₁ 1) = m₁
    · simp [hQ.1 _ (show totalDeg (p.2 + Finsupp.single v₂ 1) ≠ m₂ by
        rw [totalDeg_add, h1s] at h1; rw [totalDeg_add, h2s]; omega)]
    · simp [hP.1 _ h1]
  · rw [MvPowerSeries.coeff_mul] at hu
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hu) with ⟨p, hp, hup⟩
    rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv,
      show MvPowerSeries.coeff (p.1 + Finsupp.single v₁ 1) P * ((p.1 v₁ : CoeffPoly n) + 1) *
          (MvPowerSeries.coeff (p.2 + Finsupp.single v₂ 1) Q * ((p.2 v₂ : CoeffPoly n) + 1)) =
        MvPolynomial.C (((p.1 v₁ : ℂ) + 1) * ((p.2 v₂ : ℂ) + 1)) *
          (MvPowerSeries.coeff (p.1 + Finsupp.single v₁ 1) P *
            MvPowerSeries.coeff (p.2 + Finsupp.single v₂ 1) Q) by
        simp only [map_mul, map_add, map_natCast, map_one]; ring] at hup
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ (support_C_mul_subset _ _ hup)) with
      ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rcases hP.2 _ u₁ hu₁ with ⟨hdeg₁, hs₁_eq, T₁, hw₁, hdT₁, htT₁⟩
    rcases hQ.2 _ u₂ hu₂ with ⟨hdeg₂, hs₂_eq, T₂, hw₂, hdT₂, htT₂⟩
    set E := Finsupp.single (Sum.inl j : PhaseVar n) 1 + Finsupp.single (Sum.inr j : PhaseVar n) 1
    have hd_sum : (p.1 + Finsupp.single v₁ 1) + (p.2 + Finsupp.single v₂ 1) = d + E := by
      rw [← Finset.mem_antidiagonal.mp hp, ← hv]; abel
    refine ⟨fun e he => (Finset.mem_union.mp (Finsupp.support_add he)).elim (hdeg₁ e) (hdeg₂ e),
      by rw [degH_add, hs₁_eq, hs₂_eq], T₁ + T₂ + E,
      by rw [weightH_add, hw₁, hw₂, ← add_assoc, add_right_comm (p.1 + _) T₁, add_assoc _ T₁,
          hd_sum]; abel,
      by rw [deltaOf_add, deltaOf_add, hdT₁, hdT₂, deltaOf_pair_single j]; simp,
      by rw [totalDeg_add, totalDeg_add, htT₁, htT₂, totalDeg_add, totalDeg_single_inl,
        totalDeg_single_inr]; omega⟩

/-- Closure of `IsStructuredPolySeries` under the canonical Poisson bracket:
$(s_1, m_1)$ and $(s_2, m_2)$ combine to $(s_1 + s_2, m_1 + m_2 - 2)$. -/
theorem isStructuredPolySeries_polyPoissonBracket {s₁ s₂ m₁ m₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) {P Q : PolySeries n}
    (hP : IsStructuredPolySeries s₁ m₁ P) (hQ : IsStructuredPolySeries s₂ m₂ Q) :
    IsStructuredPolySeries (s₁ + s₂) (m₁ + m₂ - 2) (polyPoissonBracket P Q) := by
  rw [polyPoissonBracket_def]
  exact isStructuredPolySeries_sum Finset.univ _ _ _ fun j _ =>
    isStructuredPolySeries_sub
      (isStructuredPolySeries_pderiv_mul hs₁ hs₂ hP hQ (Sum.inr j) (Sum.inl j) j (add_comm _ _))
      (isStructuredPolySeries_pderiv_mul hs₁ hs₂ hP hQ (Sum.inl j) (Sum.inr j) j rfl)

/-! ## 3. Polynomial Lifting of `opLambdaGen` and Lemma 6.1 -/

private theorem nestOpBLast_nil_eq (lam : Fin n → ℂ)
    (P Q : ℕ → (ℕ → FormalSeries n) → FormalSeries n) (G) : nestOpBLast lam P Q [] G = 0 := by rfl
private theorem nestOpBLast_singleton_eq (lam : Fin n → ℂ)
    (P Q : ℕ → (ℕ → FormalSeries n) → FormalSeries n) (c G) :
    nestOpBLast lam P Q [c] G = Q c G := by rfl
private theorem nestOpBLast_cons_cons_eq (lam : Fin n → ℂ)
    (P Q : ℕ → (ℕ → FormalSeries n) → FormalSeries n) (c c' cs G) :
    nestOpBLast lam P Q (c :: c' :: cs) G = poissonBracket (opB lam (P c G))
      (nestOpBLast lam P Q (c' :: cs) (fun i => G (i + c))) := by rfl
private theorem homEval_eq (P : (ℕ → FormalSeries n) → FormalSeries n) (H s k) :
    homEval P H s k = ∑ js ∈ comps 3 s k, P (fun i => homPart (js.getD i 0) H) := by rfl

/-- Nested polynomial $\mathcal{B}$-brackets along a composition `cs` with rightmost
operator `Q`. -/
noncomputable def polyNestOpBLast (lam : Fin n → ℂ)
    (P Q : ℕ → (ℕ → PolySeries n) → PolySeries n) :
    List ℕ → (ℕ → PolySeries n) → PolySeries n
  | [], _ => 0 | [c], G => Q c G
  | c :: c' :: cs, G =>
    polyPoissonBracket (polyOpB lam (P c G))
      (polyNestOpBLast lam P Q (c' :: cs) (fun i => G (i + c)))
private theorem polyNestOpBLast_congr (lam : Fin n → ℂ)
    {P₁ P₂ Q₁ Q₂ : ℕ → (ℕ → PolySeries n) → PolySeries n} {cs : List ℕ} {G : ℕ → PolySeries n}
    (hP : ∀ c ∈ cs.dropLast, ∀ G', P₁ c G' = P₂ c G')
    (hQ : ∀ h : cs ≠ [], ∀ G', Q₁ (cs.getLast h) G' = Q₂ (cs.getLast h) G') :
    polyNestOpBLast lam P₁ Q₁ cs G = polyNestOpBLast lam P₂ Q₂ cs G := by
  match cs with
  | [] => rfl | [c] => exact hQ (by simp) G
  | c :: c' :: r =>
    simp only [polyNestOpBLast, hP c (by simp)]
    rw [polyNestOpBLast_congr lam (fun x hx => hP x (by simp [List.dropLast_cons_of_ne_nil, hx]))
      (fun _ G' => by simpa [List.getLast_cons (List.cons_ne_nil c' r)] using hQ (by simp) G')]
private theorem evalPolySeries_polyNestOpBLast (H : FormalSeries n) (lam : Fin n → ℂ)
    {P Q : ℕ → (ℕ → PolySeries n) → PolySeries n}
    {P' Q' : ℕ → (ℕ → FormalSeries n) → FormalSeries n} {cs : List ℕ} {G : ℕ → PolySeries n}
    (hP : ∀ c ∈ cs.dropLast, ∀ G',
      evalPolySeries H (P c G') = P' c (fun i => evalPolySeries H (G' i)))
    (hQ : ∀ h : cs ≠ [], ∀ G',
      evalPolySeries H (Q (cs.getLast h) G') =
        Q' (cs.getLast h) (fun i => evalPolySeries H (G' i))) :
    evalPolySeries H (polyNestOpBLast lam P Q cs G) =
      nestOpBLast lam P' Q' cs (fun i => evalPolySeries H (G i)) := by
  match cs with
  | [] => rw [polyNestOpBLast, nestOpBLast_nil_eq, map_zero]
  | [c] => rw [polyNestOpBLast, nestOpBLast_singleton_eq]; exact hQ (by simp) G
  | c :: c' :: r =>
    rw [polyNestOpBLast, nestOpBLast_cons_cons_eq, evalPolySeries_polyPoissonBracket,
      evalPolySeries_polyOpB, hP c (by simp)]
    exact congrArg _ <| evalPolySeries_polyNestOpBLast H lam
      (fun x hx => hP x (by simp [List.dropLast_cons_of_ne_nil, hx]))
      (fun _ G' => by simpa [List.getLast_cons (List.cons_ne_nil c' r)] using hQ (by simp) G')

/-- Polynomial lifting of the generalized recursive $s$-linear operator $\Lambda_s^{(L)}$. -/
noncomputable def polyOpLambdaGen (lam : Fin n → ℂ) (Lc : (PhaseVar n →₀ ℕ) → ℂ) :
    ℕ → (ℕ → PolySeries n) → PolySeries n
  | 0, _ => 0 | 1, G => G 0
  | s + 2, G =>
    let prev := fun k G' => if k < s + 2 then polyOpLambdaGen lam Lc k G' else 0
    (∑ r ∈ Finset.Icc 1 (s + 1), (1 / (r.factorial : ℂ)) •
        ∑ cs ∈ comps 1 r (s + 1), polyNestOpBLast lam prev (fun _ G' => G' 0) (cs ++ [1]) G) -
      ∑ r ∈ Finset.Icc 2 (s + 2), (1 / (r.factorial : ℂ)) •
        ∑ cs ∈ comps 1 r (s + 2),
          polyNestOpBLast lam prev (fun k G' => polyDiagOp Lc (prev k G')) cs G
termination_by s => s
/-- Polynomial lifting of the genuine Birkhoff $s$-linear operator $\Lambda_s^{\mathrm{true}}$. -/
noncomputable def polyOpLambdaTrue (lam : Fin n → ℂ) (s : ℕ) (G : ℕ → PolySeries n) :
    PolySeries n :=
  polyOpLambdaGen lam (fun d => if freqPairing lam d = 0 then 0 else 1) s G
theorem polyOpLambdaGen_zero (lam : Fin n → ℂ) (Lc : (PhaseVar n →₀ ℕ) → ℂ)
    (G : ℕ → PolySeries n) : polyOpLambdaGen lam Lc 0 G = 0 := by rw [polyOpLambdaGen]
theorem polyOpLambdaGen_one (lam : Fin n → ℂ) (Lc : (PhaseVar n →₀ ℕ) → ℂ)
    (G : ℕ → PolySeries n) : polyOpLambdaGen lam Lc 1 G = G 0 := by rw [polyOpLambdaGen]
private theorem list_sum_ge_length {l : List ℕ} (hmin : ∀ a ∈ l, 1 ≤ a) : l.length ≤ l.sum := by
  induction l with | nil => simp | cons a r ih =>
    have := hmin a (by simp); have := ih fun x hx => hmin x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.sum_cons]; omega
private theorem mem_list_add_le_sum {l : List ℕ} (hmin : ∀ x ∈ l, 1 ≤ x) {a : ℕ} (ha : a ∈ l) :
    l.length - 1 + a ≤ l.sum := by
  rcases List.append_of_mem ha with ⟨l₁, l₂, rfl⟩
  have := list_sum_ge_length (l := l₁) fun x hx => hmin x (by simp [hx])
  have := list_sum_ge_length (l := l₂) fun x hx => hmin x (by simp [hx])
  simp only [List.length_append, List.length_cons, List.sum_append, List.sum_cons]; omega
theorem polyOpLambdaGen_succ_succ (lam : Fin n → ℂ) (Lc : (PhaseVar n →₀ ℕ) → ℂ) (s : ℕ)
    (G : ℕ → PolySeries n) :
    polyOpLambdaGen lam Lc (s + 2) G =
      (∑ r ∈ Finset.Icc 1 (s + 1), (1 / (r.factorial : ℂ)) • ∑ cs ∈ comps 1 r (s + 1),
          polyNestOpBLast lam (polyOpLambdaGen lam Lc) (fun _ G' => G' 0) (cs ++ [1]) G) -
        ∑ r ∈ Finset.Icc 2 (s + 2), (1 / (r.factorial : ℂ)) • ∑ cs ∈ comps 1 r (s + 2),
          polyNestOpBLast lam (polyOpLambdaGen lam Lc)
            (fun k G' => polyDiagOp Lc (polyOpLambdaGen lam Lc k G')) cs G := by
  rw [polyOpLambdaGen]; dsimp only; congr 1
  · refine Finset.sum_congr rfl fun r _ => congrArg _ <| Finset.sum_congr rfl fun cs hcs => ?_
    rcases (mem_comps_iff 1 r (s + 1) cs).mp hcs with ⟨_, hsum, hmin⟩
    exact polyNestOpBLast_congr lam (fun c hc _ => by
      rw [List.dropLast_concat] at hc
      have := mem_list_add_le_sum hmin hc; rw [ite_eq_left_iff.mpr (by omega)]) (fun _ _ => rfl)
  · refine Finset.sum_congr rfl fun r hr => congrArg _ <| Finset.sum_congr rfl fun cs hcs => ?_
    have hr2 := (Finset.mem_Icc.mp hr).1
    rcases (mem_comps_iff 1 r (s + 2) cs).mp hcs with ⟨hlen, hsum, hmin⟩
    exact polyNestOpBLast_congr lam
      (fun c hc _ => by have := mem_list_add_le_sum hmin (List.mem_of_mem_dropLast hc)
                        rw [ite_eq_left_iff.mpr (by omega)])
      (fun h _ => by have := mem_list_add_le_sum hmin (List.getLast_mem h)
                     rw [ite_eq_left_iff.mpr (by omega)])

theorem evalPolySeries_polyOpLambdaGen (H : FormalSeries n) (lam : Fin n → ℂ)
    (Lc : (PhaseVar n →₀ ℕ) → ℂ) (L : FormalSeries n →ₗ[ℂ] FormalSeries n)
    (hL : ∀ P, evalPolySeries H (polyDiagOp Lc P) = L (evalPolySeries H P))
    (s : ℕ) (G : ℕ → PolySeries n) :
    evalPolySeries H (polyOpLambdaGen lam Lc s G) =
      opLambdaGen lam L s (fun i => evalPolySeries H (G i)) := by
  induction s using Nat.strong_induction_on generalizing G with | ind s ih =>
    rcases s with _ | _ | s
    · simp [polyOpLambdaGen_zero, opLambdaGen_zero]
    · simp [polyOpLambdaGen_one, opLambdaGen_one]
    · rw [polyOpLambdaGen_succ_succ, opLambdaGen_succ_succ, map_sub]; congr 1
      · rw [map_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [evalPolySeries_smul, map_sum]
        refine congrArg _ <| Finset.sum_congr rfl fun cs hcs => ?_
        rcases (mem_comps_iff 1 r (s + 1) cs).mp hcs with ⟨_, hsum, hmin⟩
        exact evalPolySeries_polyNestOpBLast H lam (fun c hc G' => by
          rw [List.dropLast_concat] at hc
          exact ih c (by have := mem_list_add_le_sum hmin hc; omega) G') (fun _ _ => rfl)
      · rw [map_sum]; refine Finset.sum_congr rfl fun r hr => ?_
        have hr2 := (Finset.mem_Icc.mp hr).1; rw [evalPolySeries_smul, map_sum]
        refine congrArg _ <| Finset.sum_congr rfl fun cs hcs => ?_
        rcases (mem_comps_iff 1 r (s + 2) cs).mp hcs with ⟨hlen, hsum, hmin⟩
        exact evalPolySeries_polyNestOpBLast H lam
          (fun c hc G' => ih c (by
            have := mem_list_add_le_sum hmin (List.mem_of_mem_dropLast hc); omega) G')
          (fun h G' => by
            have := mem_list_add_le_sum hmin (List.getLast_mem h); rw [hL, ih _ (by omega) G'])
theorem evalPolySeries_polyOpLambdaTrue (H : FormalSeries n) (lam : Fin n → ℂ) (s : ℕ)
    (G : ℕ → PolySeries n) :
    evalPolySeries H (polyOpLambdaTrue lam s G) =
      opLambdaTrue lam s (fun i => evalPolySeries H (G i)) :=
  evalPolySeries_polyOpLambdaGen H lam _ (LinearMap.id - opA lam)
    (evalPolySeries_polyIdSubOpA H lam) s G

/-- Homogeneous polynomial evaluation
$P_s^k = \sum_{j_1 + \cdots + j_s = k,\; j_i \ge 3} P_s(H_{j_1}, \ldots, H_{j_s})$. -/
noncomputable def polyHomEval (P : (ℕ → PolySeries n) → PolySeries n) (s k : ℕ) : PolySeries n :=
  ∑ js ∈ comps 3 s k, P (fun i => genericHom (js.getD i 0))
theorem polyHomEval_def (P : (ℕ → PolySeries n) → PolySeries n) (s k : ℕ) :
    polyHomEval P s k = ∑ js ∈ comps 3 s k, P (fun i => genericHom (js.getD i 0)) := by rfl
theorem evalPolySeries_polyHomEval (H : FormalSeries n)
    {P : (ℕ → PolySeries n) → PolySeries n} {P' : (ℕ → FormalSeries n) → FormalSeries n}
    (hP : ∀ G, evalPolySeries H (P G) = P' (fun i => evalPolySeries H (G i))) (s k : ℕ) :
    evalPolySeries H (polyHomEval P s k) = homEval P' H s k := by
  rw [polyHomEval_def, homEval_eq, map_sum]
  exact Finset.sum_congr rfl fun js _ => by
    rw [hP]; exact congrArg P' (funext fun i => evalPolySeries_genericHom H (js.getD i 0))

private theorem isStructuredPolySeries_polyNestOpBLast (lam : Fin n → ℂ)
    {P Q : ℕ → (ℕ → PolySeries n) → PolySeries n} {cs : List ℕ} (hcs_ne : cs ≠ [])
    (hcs_pos : ∀ c ∈ cs, 1 ≤ c)
    (hP : ∀ c ∈ cs.dropLast, ∀ (ms : ℕ → ℕ) (G : ℕ → PolySeries n),
      (∀ i < c, 3 ≤ ms i) → (∀ i < c, IsStructuredPolySeries 1 (ms i) (G i)) →
      IsStructuredPolySeries c ((∑ i ∈ Finset.range c, ms i) + 2 - 2 * c) (P c G))
    (hQ : ∀ h : cs ≠ [], ∀ (ms : ℕ → ℕ) (G : ℕ → PolySeries n),
      (∀ i < cs.getLast h, 3 ≤ ms i) →
      (∀ i < cs.getLast h, IsStructuredPolySeries 1 (ms i) (G i)) →
      IsStructuredPolySeries (cs.getLast h)
        ((∑ i ∈ Finset.range (cs.getLast h), ms i) + 2 - 2 * cs.getLast h) (Q (cs.getLast h) G))
    {ms : ℕ → ℕ} {G : ℕ → PolySeries n}
    (hms : ∀ i < cs.sum, 3 ≤ ms i) (hG : ∀ i < cs.sum, IsStructuredPolySeries 1 (ms i) (G i)) :
    IsStructuredPolySeries cs.sum ((∑ i ∈ Finset.range cs.sum, ms i) + 2 - 2 * cs.sum)
      (polyNestOpBLast lam P Q cs G) := by
  match cs with
  | [] => exact (hcs_ne rfl).elim
  | [c] => simpa [polyNestOpBLast] using hQ (by simp) ms G (by simpa using hms) (by simpa using hG)
  | c :: c' :: r =>
    simp only [polyNestOpBLast]
    have hc_pos : 1 ≤ c := hcs_pos c (by simp)
    have hr_pos : 1 ≤ (c' :: r).sum := by
      have := hcs_pos c' (by simp); simp only [List.sum_cons]; omega
    have hsum_eq : (c :: c' :: r).sum = c + (c' :: r).sum := List.sum_cons
    have hbr := isStructuredPolySeries_polyPoissonBracket hc_pos hr_pos
      (isStructuredPolySeries_polyOpB lam <|
        hP c (by simp) ms G (fun i hi => hms i (by omega)) (fun i hi => hG i (by omega)))
      (isStructuredPolySeries_polyNestOpBLast lam (List.cons_ne_nil c' r)
        (fun x hx => hcs_pos x (List.mem_cons_of_mem c hx))
        (fun x hx => hP x (by simp [List.dropLast_cons_of_ne_nil, hx]))
        (fun _ => by simpa [List.getLast_cons (List.cons_ne_nil c' r)] using hQ (by simp))
        (fun i hi => hms (i + c) (by omega)) (fun i hi => hG (i + c) (by omega)))
    have hsplit : ∑ i ∈ Finset.range (c + (c' :: r).sum), ms i =
        (∑ i ∈ Finset.range c, ms i) + ∑ i ∈ Finset.range (c' :: r).sum, ms (i + c) := by
      rw [Finset.sum_range_add]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [add_comm])
    have hge1 : 3 * c ≤ ∑ i ∈ Finset.range c, ms i := by
      simpa [mul_comm] using Finset.sum_le_sum (s := Finset.range c)
        fun i hi => hms i (by rw [Finset.mem_range] at hi; omega)
    have hge2 : 3 * (c' :: r).sum ≤ ∑ i ∈ Finset.range (c' :: r).sum, ms (i + c) := by
      simpa [mul_comm] using Finset.sum_le_sum (s := Finset.range (c' :: r).sum)
        fun i hi => hms (i + c) (by rw [Finset.mem_range] at hi; omega)
    rwa [← hsum_eq, show ((∑ i ∈ Finset.range c, ms i) + 2 - 2 * c) +
        ((∑ i ∈ Finset.range (c' :: r).sum, ms (i + c)) + 2 - 2 * (c' :: r).sum) - 2 =
        (∑ i ∈ Finset.range (c :: c' :: r).sum, ms i) + 2 - 2 * (c :: c' :: r).sum by
      rw [hsum_eq, hsplit]; omega] at hbr

private theorem isStructuredPolySeries_polyOpLambdaGen (lam : Fin n → ℂ)
    (Lc : (PhaseVar n →₀ ℕ) → ℂ) :
    ∀ s, 1 ≤ s → ∀ (ms : ℕ → ℕ) (G : ℕ → PolySeries n),
      (∀ i < s, 3 ≤ ms i) → (∀ i < s, IsStructuredPolySeries 1 (ms i) (G i)) →
      IsStructuredPolySeries s ((∑ i ∈ Finset.range s, ms i) + 2 - 2 * s)
        (polyOpLambdaGen lam Lc s G) := by
  intro s; induction s using Nat.strong_induction_on with | ind s ih =>
    intro hs ms G hms hG; rcases s with _ | _ | s
    · omega
    · rw [polyOpLambdaGen_one, show (∑ i ∈ Finset.range 1, ms i) + 2 - 2 * 1 = ms 0 by simp]
      exact hG 0 (by omega)
    · rw [polyOpLambdaGen_succ_succ]; refine isStructuredPolySeries_sub ?_ ?_
      · refine isStructuredPolySeries_sum _ _ _ _ fun r _ =>
          isStructuredPolySeries_smul _ <| isStructuredPolySeries_sum _ _ _ _ fun cs hcs => ?_
        rcases (mem_comps_iff 1 r (s + 1) cs).mp hcs with ⟨_, hsum, hmin⟩
        have hsum' : (cs ++ [1]).sum = s + 2 := by simp [hsum]
        simpa [hsum'] using isStructuredPolySeries_polyNestOpBLast lam
          (P := polyOpLambdaGen lam Lc) (Q := fun _ G' => G' 0) (cs := cs ++ [1]) (by simp)
          (fun c hc => (List.mem_append.mp hc).elim (hmin c) fun h => by simp at h; omega)
          (fun c hc ms' G' hms' hG' => by
            rw [List.dropLast_concat] at hc
            exact ih c (by have := mem_list_add_le_sum hmin hc; omega) (hmin c hc) ms' G' hms' hG')
          (fun _ ms' G' hms' hG' => by
            rw [List.getLast_concat] at hms' hG' ⊢
            rw [show (∑ i ∈ Finset.range 1, ms' i) + 2 - 2 * 1 = ms' 0 by simp]
            exact hG' 0 (by omega))
          (fun i hi => hms i (by omega)) (fun i hi => hG i (by omega))
      · refine isStructuredPolySeries_sum _ _ _ _ fun r hr =>
          isStructuredPolySeries_smul _ <| isStructuredPolySeries_sum _ _ _ _ fun cs hcs => ?_
        have hr2 := (Finset.mem_Icc.mp hr).1
        rcases (mem_comps_iff 1 r (s + 2) cs).mp hcs with ⟨hlen, hsum, hmin⟩
        have hne : cs ≠ [] := fun h => by subst h; simp at hlen; omega
        simpa [hsum] using isStructuredPolySeries_polyNestOpBLast lam
          (P := polyOpLambdaGen lam Lc)
          (Q := fun k G' => polyDiagOp Lc (polyOpLambdaGen lam Lc k G')) hne hmin
          (fun c hc ms' G' hms' hG' => by
            have hc' := List.mem_of_mem_dropLast hc
            exact ih c (by have := mem_list_add_le_sum hmin hc'; omega) (hmin c hc') ms' G'
              hms' hG')
          (fun h ms' G' hms' hG' => by
            have hc' := List.getLast_mem h
            exact isStructuredPolySeries_polyDiagOp Lc <|
              ih _ (by have := mem_list_add_le_sum hmin hc'; omega) (hmin _ hc') ms' G' hms' hG')
          (fun i hi => hms i (by omega)) (fun i hi => hG i (by omega))

private theorem sum_range_getD_eq_sum (l : List ℕ) :
    ∑ i ∈ Finset.range l.length, l.getD i 0 = l.sum := by
  induction l with | nil => simp | cons a r ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm, ← ih]; simp

/-- **Lemma 6.1 (generalized, repaired superscript $m - 2 + 2s$)** (`\label{lem:homo}`, Section 6):
for any $1 \le s$, $3 \le m$, and diagonal right-slot operator `Lc`/`L`, the polynomial evaluation
`polyHomEval (polyOpLambdaGen lam Lc s) s (m - 2 + 2 * s)` is `(s, m)`-structured and evaluates at
every formal series `H` to `homEval (opLambdaGen lam L s) H s (m - 2 + 2 * s)`. -/
theorem lem_homo_gen (lam : Fin n → ℂ) (Lc : (PhaseVar n →₀ ℕ) → ℂ)
    (L : FormalSeries n →ₗ[ℂ] FormalSeries n)
    (hL : ∀ H P, evalPolySeries H (polyDiagOp Lc P) = L (evalPolySeries H P))
    {s m : ℕ} (hs : 1 ≤ s) (hm : 3 ≤ m) :
    IsStructuredPolySeries s m (polyHomEval (polyOpLambdaGen lam Lc s) s (m - 2 + 2 * s)) ∧
      ∀ H : FormalSeries n,
        evalPolySeries H (polyHomEval (polyOpLambdaGen lam Lc s) s (m - 2 + 2 * s)) =
          homEval (opLambdaGen lam L s) H s (m - 2 + 2 * s) := by
  refine ⟨?_, fun H => evalPolySeries_polyHomEval H
    (evalPolySeries_polyOpLambdaGen H lam Lc L (hL H) s) s (m - 2 + 2 * s)⟩
  rw [polyHomEval_def]; refine isStructuredPolySeries_sum _ _ _ _ fun js hjs => ?_
  rcases (mem_comps_iff 3 s (m - 2 + 2 * s) js).mp hjs with ⟨hlen, hsum, hmin⟩
  have hget : ∀ i < s, 3 ≤ js.getD i 0 := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hmin _ (List.getElem_mem _)
  have hstruct := isStructuredPolySeries_polyOpLambdaGen lam Lc s hs
    (fun i => js.getD i 0) (fun i => genericHom (js.getD i 0)) hget
    (fun i hi => isStructuredPolySeries_genericHom (hget i hi))
  rwa [show (∑ i ∈ Finset.range s, js.getD i 0) + 2 - 2 * s = m by
    rw [← hlen, sum_range_getD_eq_sum, hsum]; omega] at hstruct

/-- **Lemma 6.1 for the genuine Birkhoff operator $\Lambda_s^{\mathrm{true}}$** (repaired
superscript $m - 2 + 2s$). -/
theorem lem_homo_true (lam : Fin n → ℂ) {s m : ℕ} (hs : 1 ≤ s) (hm : 3 ≤ m) :
    IsStructuredPolySeries s m (polyHomEval (polyOpLambdaTrue lam s) s (m - 2 + 2 * s)) ∧
      ∀ H : FormalSeries n,
        evalPolySeries H (polyHomEval (polyOpLambdaTrue lam s) s (m - 2 + 2 * s)) =
          homEval (opLambdaTrue lam s) H s (m - 2 + 2 * s) :=
  lem_homo_gen lam _ (LinearMap.id - opA lam) (fun H => evalPolySeries_polyIdSubOpA H lam) hs hm

/-! ## 4. Theorem 2 and Finiteness of Structured Monomials -/

/-- The universal polynomial $N_{\alpha\beta}(H_*) \in \mathbb{C}[H_{\alpha'\beta'}]$ giving the
$d$-th Taylor coefficient of the genuine Birkhoff normal form `NNormSeries lam H`. -/
noncomputable def normCoeffPoly (lam : Fin n → ℂ) (d : PhaseVar n →₀ ℕ) : CoeffPoly n :=
  if totalDeg d < 3 then 0
  else ∑ s ∈ Finset.Icc 1 (totalDeg d - 2), MvPowerSeries.coeff d
    (polyOpA lam (polyHomEval (polyOpLambdaTrue lam s) s (totalDeg d - 2 + 2 * s)))
theorem normCoeffPoly_of_lt_three (lam : Fin n → ℂ) {d : PhaseVar n →₀ ℕ} (hd : totalDeg d < 3) :
    normCoeffPoly lam d = 0 := by rw [normCoeffPoly, ite_eq_left_iff.mpr fun h => (h hd).elim]
theorem normCoeffPoly_eq_of_isResonant (lam : Fin n → ℂ) {d : PhaseVar n →₀ ℕ}
    (hres : IsResonant lam d) (hd : 3 ≤ totalDeg d) :
    normCoeffPoly lam d = ∑ s ∈ Finset.Icc 1 (totalDeg d - 2),
      MvPowerSeries.coeff d (polyHomEval (polyOpLambdaTrue lam s) s (totalDeg d - 2 + 2 * s)) := by
  rw [normCoeffPoly, ite_eq_right_iff.mpr (by omega)]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [polyOpA, coeff_polyDiagOp,
      ite_eq_left_iff.mpr fun h => (h ((isResonant_iff lam d).mp hres)).elim, map_one, one_mul]
theorem normCoeffPoly_eq_zero_of_not_isResonant (lam : Fin n → ℂ) {d : PhaseVar n →₀ ℕ}
    (hnot : ¬ IsResonant lam d) : normCoeffPoly lam d = 0 := by
  rw [normCoeffPoly]; split_ifs with hd
  · rfl
  · exact Finset.sum_eq_zero fun _ _ => by
      rw [polyOpA, coeff_polyDiagOp,
        ite_eq_right_iff.mpr fun h => (hnot ((isResonant_iff lam d).mpr h)).elim,
        map_zero, zero_mul]

/-- **Theorem 2** (`\label{theo:N}`, Section 2.2): for every multi-index $d = (\alpha, \beta)$, the
coefficient $N_{\alpha\beta}$ of the genuine Birkhoff normal form `NNormSeries lam H` is given by
evaluating the universal polynomial `normCoeffPoly lam d` at the Taylor coefficients of $H_*$, and
every monomial $M$ appearing in `normCoeffPoly lam d` satisfies
$1 \le \deg_{H_*}(M) \le |\alpha| + |\beta| - 2$ and equation (2.5). -/
theorem theo_N (lam : Fin n → ℂ) (d : PhaseVar n →₀ ℕ) :
    (∀ H : FormalSeries n,
      coeff d (NNormSeries lam H) =
        MvPolynomial.eval (fun e => coeff e H) (normCoeffPoly lam d)) ∧
    (∀ u ∈ (normCoeffPoly lam d).support,
      1 ≤ degH u ∧ degH u ≤ totalDeg d - 2 ∧ SatisfiesWeightCond (degH u) d u) := by
  by_cases hd : totalDeg d < 3
  · refine ⟨fun H => ?_, fun u hu => by rw [normCoeffPoly_of_lt_three lam hd] at hu; simp at hu⟩
    rw [normCoeffPoly_of_lt_three lam hd, map_zero, coeff_NNormSeries,
      NNorm_of_lt_three lam H hd, map_zero]
  · have hm : 3 ≤ totalDeg d := Nat.le_of_not_lt hd
    have hpoly : normCoeffPoly lam d = ∑ s ∈ Finset.Icc 1 (totalDeg d - 2), MvPowerSeries.coeff d
        (polyOpA lam (polyHomEval (polyOpLambdaTrue lam s) s (totalDeg d - 2 + 2 * s))) := by
      rw [normCoeffPoly, ite_eq_right_iff.mpr (by omega)]
    refine ⟨fun H => ?_, fun u hu => ?_⟩
    · rw [coeff_NNormSeries, (lem_Lambda_true lam H hm).2, hpoly, map_sum, map_sum]
      exact Finset.sum_congr rfl fun s hs => by
        rw [← (lem_homo_true lam (Finset.mem_Icc.mp hs).1 hm).2 H, ← evalPolySeries_polyOpA,
          coeff_evalPolySeries]
    · rw [hpoly] at hu
      rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hu) with ⟨s, hs, hus⟩
      rcases Finset.mem_Icc.mp hs with ⟨hs1, hs2⟩
      have hwc := (isStructuredPolySeries_polyOpA lam (lem_homo_true lam hs1 hm).1).2 d u hus
      have hdeg : degH u = s := hwc.2.1; exact ⟨by omega, by omega, hdeg ▸ hwc⟩

private theorem totalDeg_weightH (u : (PhaseVar n →₀ ℕ) →₀ ℕ) :
    totalDeg (weightH u) = u.sum fun e k => k * totalDeg e := by
  have hns : ∀ (k : ℕ) (e : PhaseVar n →₀ ℕ), totalDeg (k • e) = k * totalDeg e := fun k e => by
    induction k with | zero => simp | succ k ih =>
      rw [add_smul, one_smul, totalDeg_add, ih, Nat.add_mul, one_mul]
  induction u using Finsupp.induction_linear with
  | zero => simp | single e k => simp [hns]
  | add u₁ u₂ ih₁ ih₂ =>
    rw [weightH_add, totalDeg_add, ih₁, ih₂]
    exact (Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)).symm
private theorem totalDeg_eq_finsupp_degree (e : PhaseVar n →₀ ℕ) : totalDeg e = e.degree := by
  rw [totalDeg_eq_sum_univ, Finsupp.degree_apply]
  exact (Finset.sum_subset (Finset.subset_univ _) fun _ _ hv =>
    Finsupp.notMem_support_iff.mp hv).symm

/-- Finiteness remark (Section 2.2, page 6): for any multi-index $d = (\alpha, \beta)$, the set of
monomials $M$ satisfying $1 \le \deg_{H_*}(M) \le |\alpha| + |\beta| - 2$ and eq. (2.5) is finite.
-/
theorem finite_structured_monomials (d : PhaseVar n →₀ ℕ) :
    {u : (PhaseVar n →₀ ℕ) →₀ ℕ |
      1 ≤ degH u ∧ degH u ≤ totalDeg d - 2 ∧ SatisfiesWeightCond (degH u) d u}.Finite := by
  let B := 3 * totalDeg d; let E : Set (PhaseVar n →₀ ℕ) := {e | totalDeg e ≤ B}
  have hE : E.Finite := by
    simpa [E, totalDeg_eq_finsupp_degree] using Finsupp.finite_of_degree_le (σ := PhaseVar n) B
  have : Finite E := hE.to_subtype
  let φ : ((PhaseVar n →₀ ℕ) →₀ ℕ) → (E → Fin (totalDeg d + 1)) :=
    fun u e => ⟨min (u e.1) (totalDeg d), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hbound : ∀ u ∈ {u : (PhaseVar n →₀ ℕ) →₀ ℕ |
      1 ≤ degH u ∧ degH u ≤ totalDeg d - 2 ∧ SatisfiesWeightCond (degH u) d u},
      (∀ e ∈ u.support, e ∈ E) ∧ (∀ e, u e ≤ totalDeg d) := by
    rintro u ⟨_, h2, _, _, T, hw, _, hT⟩
    have hwt : totalDeg (weightH u) ≤ B := by rw [hw, totalDeg_add, hT]; omega
    refine ⟨fun e he => ?_, fun e => ?_⟩
    · have hue : 1 ≤ u e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
      have hle : u e * totalDeg e ≤ totalDeg (weightH u) := by
        rw [totalDeg_weightH]
        exact Finset.single_le_sum (f := fun e' => u e' * totalDeg e') (fun _ _ => Nat.zero_le _) he
      change totalDeg e ≤ B; nlinarith
    · by_cases he : e ∈ u.support
      · have := Finset.single_le_sum (f := fun e' => u e') (fun _ _ => Nat.zero_le _) he
        change u e ≤ degH u at this; omega
      · rw [Finsupp.notMem_support_iff.mp he]; exact Nat.zero_le _
  refine Set.Finite.of_finite_image (f := φ) (Set.toFinite _) fun u₁ hu₁ u₂ hu₂ hEq => ?_
  ext e; by_cases he : e ∈ E
  · have hval := congrArg Fin.val (congrFun hEq ⟨e, he⟩); dsimp only [φ] at hval
    rwa [Nat.min_eq_left ((hbound u₁ hu₁).2 e), Nat.min_eq_left ((hbound u₂ hu₂).2 e)] at hval
  · rw [Finsupp.notMem_support_iff.mp fun h => he ((hbound u₁ hu₁).1 e h),
      Finsupp.notMem_support_iff.mp fun h => he ((hbound u₂ hu₂).1 e h)]

end
end Papers.arxiv_2605_02839
