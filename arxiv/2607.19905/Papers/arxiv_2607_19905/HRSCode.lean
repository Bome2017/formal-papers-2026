module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongchang Li, Zhihao Zhu, Weijun Fang, Jun
   Zhang, Sihuang Hu, "Duality and Reverse Self-Dual Constructions for Hyperderivative
   Reed-Solomon Codes", arXiv:2607.19905 (v1), https://arxiv.org/abs/2607.19905. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_19905/README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Taylor
public import Papers.arxiv_2607_19905.NRTMetric

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots

/-!
# Hyperderivatives and Hyperderivative Reed–Solomon (HRS) Codes

This module formalizes polynomial hyperderivatives (Hasse derivatives), the multi-factor Hasse
product rule, root-multiplicity characterizations via vanishing Hasse derivatives, the evaluation
definition of Hyperderivative Reed–Solomon (HRS) codes `HRS_k(A, V, s, r)`, their `s = 1`
specialization to Generalized Reed–Solomon codes, and the proof that every HRS code with
`1 ≤ k ≤ r * s` is an `[r * s, k]` MDS code under the NRT metric.

## Main declarations

* `Papers.arxiv_2607_19905.hyperderiv`: the `j`-th hyperderivative `∂^{(j)} f` of a polynomial
  `f : R[X]`, defined via `Polynomial.hasseDeriv j f`.
* `Papers.arxiv_2607_19905.hyperderiv_prod`, `Papers.arxiv_2607_19905.hyperderiv_fin_prod`:
  multi-factor Leibniz product rule for hyperderivatives.
* `Papers.arxiv_2607_19905.hyperderiv_X_sub_C_pow`,
  `Papers.arxiv_2607_19905.dvd_X_sub_C_pow_iff_forall_hyperderiv_eval_eq_zero`,
  `Papers.arxiv_2607_19905.eq_sum_hyperderiv_mul_X_sub_C_pow`,
  `Papers.arxiv_2607_19905.rootMultiplicity_eq_iff_hyperderiv`: hyperderivatives of `(X - c)^t`,
  root multiplicity characterizations, and the formal Hasse–Taylor expansion.
* `Papers.arxiv_2607_19905.hrsEvalLinearMap`, `Papers.arxiv_2607_19905.hrsCode`,
  `Papers.arxiv_2607_19905.hrsCode_one_eq_comap_grsCode`, `Papers.arxiv_2607_19905.nrtRSCode`:
  the HRS evaluation map, HRS code `HRS_k(A, V, s, r)`, `s = 1` GRS specialization, and
  all-ones multiplier reduction to NRT Reed–Solomon codes.
* `Papers.arxiv_2607_19905.injective_hrsEvalLinearMap`,
  `Papers.arxiv_2607_19905.finrank_hrsCode`,
  `Papers.arxiv_2607_19905.nrtMinDist_hrsCode`, `Papers.arxiv_2607_19905.isMDSNRTCode_hrsCode`,
  `Papers.arxiv_2607_19905.isMDSNRTCode_nrtRSCode`:
  dimension `k`, minimum NRT distance `r * s - k + 1`, and MDS NRT-metric optimality of HRS and
  NRT Reed–Solomon codes.

## Source correspondence

* `Duality_of_HRS_Codes.tex` (`arXiv:2607.19905v1`):
  Section II.B, Definition 3 (hyperderivatives), Lemma 4 (`\label{product-rule}`, Dvir et al.),
  Definition 5 (`\label{HRS-def}`, Hyperderivative Reed–Solomon code), and Theorem 6 (MDS property
  of HRS codes with respect to the NRT metric).
-/

public section

namespace Papers.arxiv_2607_19905

open Polynomial
open scoped BigOperators

/-! ### Hyperderivatives, multi-factor product rule, and multiplicities -/

section Hyperderivatives

variable {R : Type*} [Semiring R]

/-- The `j`-th hyperderivative (Hasse derivative) `∂^{(j)} f` of a polynomial `f : R[X]`. -/
noncomputable def hyperderiv (j : ℕ) (f : R[X]) : R[X] :=
  Polynomial.hasseDeriv j f

/-- Defining equation for `hyperderiv`. -/
theorem hyperderiv_def (j : ℕ) (f : R[X]) :
    hyperderiv j f = Polynomial.hasseDeriv j f := (rfl)

/-- The zeroth hyperderivative is the identity: `∂^{(0)} f = f`. -/
@[simp]
theorem hyperderiv_zero (f : R[X]) : hyperderiv 0 f = f := by
  rw [hyperderiv_def, Polynomial.hasseDeriv_zero, LinearMap.id_apply]

/-- The first hyperderivative coincides with the usual derivative: `∂^{(1)} f = f'`. -/
@[simp]
theorem hyperderiv_one (f : R[X]) : hyperderiv 1 f = f.derivative := by
  rw [hyperderiv_def, Polynomial.hasseDeriv_one]

/-- Additivity of `hyperderiv`. -/
@[simp]
theorem hyperderiv_add (j : ℕ) (f g : R[X]) :
    hyperderiv j (f + g) = hyperderiv j f + hyperderiv j g := by
  rw [hyperderiv_def, hyperderiv_def, hyperderiv_def, map_add]

/-- Scalar linearity of `hyperderiv`. -/
@[simp]
theorem hyperderiv_smul (j : ℕ) (c : R) (f : R[X]) :
    hyperderiv j (c • f) = c • hyperderiv j f := by
  rw [hyperderiv_def, hyperderiv_def, map_smul]

/-- Hyperderivatives of the zero polynomial vanish. -/
@[simp]
theorem hyperderiv_zero_poly (j : ℕ) : hyperderiv j (0 : R[X]) = 0 := by
  rw [hyperderiv_def, map_zero]

/-- Coefficient formula `(∂^{(j)} f)_n = C(n + j, j) * f_{n + j}`. -/
theorem hyperderiv_coeff (j : ℕ) (f : R[X]) (n : ℕ) :
    (hyperderiv j f).coeff n = (n + j).choose j * f.coeff (n + j) :=
  Polynomial.hasseDeriv_coeff j f n

/-- Taylor coefficient identity: the `j`-th coefficient of `f(X + u)` is `(∂^{(j)} f)(u)`. -/
theorem taylor_coeff_eq_eval_hyperderiv (u : R) (f : R[X]) (j : ℕ) :
    (Polynomial.taylor u f).coeff j = (hyperderiv j f).eval u :=
  Polynomial.taylor_coeff u f j

end Hyperderivatives

section CommHyperderivatives

variable {R : Type*} [CommSemiring R]

/-- **Multi-factor Hasse product rule** (Dvir et al. 2013): for any finite family of polynomials
`g : ι → R[X]` over a `Finset s`, `∂^{(n)} (∏ i ∈ s, g i)` equals the sum over tuples
`m : s → ℕ` in `s.attach → Finset.range (n + 1)` with `∑ i : s, m i = n` of
`∏ i : s, ∂^{(m i)} (g i.1)`. -/
theorem hyperderiv_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → R[X]) (n : ℕ) :
    hyperderiv n (∏ i ∈ s, g i) =
      ∑ m ∈ (Finset.univ.pi fun _ : s ↦ Finset.range (n + 1)).filter
          (fun m ↦ ∑ i : s, m i (Finset.mem_univ i) = n),
        ∏ i : s, hyperderiv (m i (Finset.mem_univ i)) (g i.1) := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    dsimp only [hyperderiv]
    simp only [Finset.prod_empty, Finset.univ_eq_empty, Finset.sum_empty]
    rcases n with _ | n
    · have huniv :
          ((Finset.univ : Finset (∅ : Finset ι)).pi fun _ ↦ Finset.range 1).filter
            (fun _ ↦ 0 = 0) = {fun i _ ↦ (Finset.notMem_empty i.1 i.2).elim} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_pi, Finset.mem_univ, forall_true_left,
          and_true, Finset.mem_singleton]
        constructor
        · intro _; funext i h; exact (Finset.notMem_empty i.1 i.2).elim
        · intro _ i; exact (Finset.notMem_empty i.1 i.2).elim
      rw [huniv, Finset.sum_singleton]
      simp [Polynomial.hasseDeriv_zero]
    · have hemp :
          ((Finset.univ : Finset (∅ : Finset ι)).pi fun _ ↦ Finset.range (n + 2)).filter
            (fun _ ↦ 0 = n + 1) = ∅ := by
        ext m; simp
      rw [hemp, Finset.sum_empty]
      simp [Polynomial.hasseDeriv_apply_one]
  | @insert a s ha ih =>
    dsimp only [hyperderiv] at ih ⊢
    rw [Finset.prod_insert ha, Polynomial.hasseDeriv_mul]
    simp_rw [ih, Finset.mul_sum]
    rw [← Finset.sum_sigma (f := fun x : Σ ij : ℕ × ℕ,
      (a_1 : ↥s) → a_1 ∈ Finset.univ → ℕ ↦
        (hasseDeriv x.1.1) (g a) * ∏ i : s, (hasseDeriv (x.2 i (Finset.mem_univ i))) (g i.1))]
    let eS : Option s ≃ (insert a s : Finset ι) :=
      { toFun := fun o ↦ match o with
          | none => ⟨a, Finset.mem_insert_self a s⟩
          | some i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩
        invFun := fun x ↦
          if hxa : x.1 = a then none else some ⟨x.1, Finset.mem_of_mem_insert_of_ne x.2 hxa⟩
        left_inv := fun o ↦ by
          rcases o with _ | i
          · simp
          · have hne : i.1 ≠ a := fun h ↦ ha (h ▸ i.2)
            simp [hne]
        right_inv := fun x ↦ by
          dsimp only
          split_ifs with hxa
          · exact Subtype.ext hxa.symm
          · rfl }
    let liftFun (x : Σ ij : ℕ × ℕ, (a_1 : ↥s) → a_1 ∈ Finset.univ → ℕ) :
        (y : (insert a s : Finset ι)) → y ∈ Finset.univ → ℕ :=
      fun y _ ↦ match eS.symm y with
        | none => x.1.1
        | some i => x.2 i (Finset.mem_univ i)
    refine Finset.sum_bij (fun x _ ↦ liftFun x) ?_ ?_ ?_ ?_
    · rintro ⟨⟨k₁, k₂⟩, m⟩ hx
      rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter, Finset.mem_pi] at hx
      dsimp only at hx
      obtain ⟨hk, hm1, hm2⟩ := hx
      rw [Finset.mem_filter, Finset.mem_pi]
      refine ⟨fun y _ ↦ ?_, ?_⟩
      · dsimp only [liftFun]
        rcases eS.symm y with _ | i
        · dsimp only; rw [Finset.mem_range]; omega
        · dsimp only
          have hmi := Finset.mem_range.mp (hm1 i (Finset.mem_univ i))
          rw [Finset.mem_range]; omega
      · rw [← Equiv.sum_comp eS, Fintype.sum_option]
        dsimp only [liftFun]
        simp only [Equiv.symm_apply_apply, hm2, hk]
    · rintro ⟨⟨k₁, k₂⟩, m₁⟩ hx₁ ⟨⟨l₁, l₂⟩, m₂⟩ hx₂ heq
      rw [Finset.mem_sigma, Finset.mem_antidiagonal] at hx₁ hx₂
      dsimp only at hx₁ hx₂
      have hk1 : k₁ = l₁ := by
        have h0 := congrFun (congrFun heq (eS none)) (Finset.mem_univ _)
        simpa [liftFun] using h0
      subst hk1
      have hk2 : k₂ = l₂ := by omega
      subst hk2
      have hm12 : m₁ = m₂ := by
        funext i _
        have h0 := congrFun (congrFun heq (eS (some i))) (Finset.mem_univ _)
        simpa [liftFun] using h0
      subst hm12
      rfl
    · rintro m hm
      rw [Finset.mem_filter, Finset.mem_pi] at hm
      let k₁ := m (eS none) (Finset.mem_univ _)
      let k₂ := ∑ i : s, m (eS (some i)) (Finset.mem_univ _)
      let m' : (i : s) → i ∈ Finset.univ → ℕ := fun i _ ↦ m (eS (some i)) (Finset.mem_univ _)
      have hk12 : (k₁, k₂) ∈ Finset.antidiagonal n := by
        rw [Finset.mem_antidiagonal]
        have hsum := hm.2
        rw [← Equiv.sum_comp eS, Fintype.sum_option] at hsum
        exact hsum
      have hm' : m' ∈ (Finset.univ.pi fun _ : s ↦ Finset.range (k₂ + 1)).filter
          (fun f ↦ ∑ i : s, f i (Finset.mem_univ i) = k₂) := by
        rw [Finset.mem_filter, Finset.mem_pi]
        refine ⟨fun i _ ↦ ?_, rfl⟩
        rw [Finset.mem_range]
        have hle : m' i (Finset.mem_univ i) ≤ k₂ :=
          Finset.single_le_sum (f := fun j : s ↦ m (eS (some j)) (Finset.mem_univ _))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      refine ⟨⟨(k₁, k₂), m'⟩, Finset.mem_sigma.mpr ⟨hk12, hm'⟩, ?_⟩
      funext y _
      dsimp only [liftFun]
      obtain ⟨o, rfl⟩ := eS.surjective y
      rcases o with _ | i
      · simp [k₁]
      · simp [m']
    · rintro ⟨⟨k₁, k₂⟩, m⟩ _
      dsimp only
      rw [← Equiv.prod_comp eS, Fintype.prod_option]
      dsimp only [liftFun]
      simp
      rfl

/-- Indexed `Fin l` form of the multi-factor Hasse product rule. -/
theorem hyperderiv_fin_prod (l : ℕ) (g : Fin l → R[X]) (n : ℕ) :
    hyperderiv n (∏ i : Fin l, g i) =
      ∑ m ∈ (Finset.univ.pi fun _ : Fin l ↦ Finset.range (n + 1)).filter
          (fun m ↦ ∑ i : Fin l, m i (Finset.mem_univ i) = n),
        ∏ i : Fin l, hyperderiv (m i (Finset.mem_univ i)) (g i) := by
  rw [hyperderiv_prod Finset.univ g n]
  let e : Fin l ≃ (Finset.univ : Finset (Fin l)) :=
    { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Finset.sum_bij (fun m _ i _ ↦ m (e i) (Finset.mem_univ _)) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_pi] at hm ⊢
    refine ⟨fun i _ ↦ hm.1 (e i) (Finset.mem_univ _), ?_⟩
    rw [Equiv.sum_comp e (fun x ↦ m x (Finset.mem_univ x))]
    exact hm.2
  · intro m₁ _ m₂ _ heq
    funext x _
    obtain ⟨i, rfl⟩ := e.surjective x
    exact congrFun (congrFun heq i) (Finset.mem_univ i)
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_pi] at hm
    refine ⟨fun x _ ↦ m (e.symm x) (Finset.mem_univ _), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_pi]
      refine ⟨fun x _ ↦ hm.1 (e.symm x) (Finset.mem_univ _), ?_⟩
      rw [← Equiv.sum_comp e (fun x ↦ m (e.symm x) (Finset.mem_univ _))]
      simpa using hm.2
    · funext i _
      simp
  · intro m _
    dsimp only
    rw [← Equiv.prod_comp e (fun x ↦ hyperderiv (m x (Finset.mem_univ x)) (g x.1))]
    rfl

end CommHyperderivatives

section RingHyperderivatives

variable {R : Type*} [CommRing R]

private lemma hyperderiv_comp_X_sub_C (p : R[X]) (c : R) (n : ℕ) :
    hyperderiv n (p.comp (X - C c)) = (hyperderiv n p).comp (X - C c) := by
  rw [← Polynomial.taylor_zero (hyperderiv n (p.comp (X - C c))),
    ← Polynomial.taylor_zero ((hyperderiv n p).comp (X - C c))]
  ext k
  rw [Polynomial.taylor_coeff, Polynomial.taylor_coeff]
  have h1 : (hyperderiv k (hyperderiv n (p.comp (X - C c)))).eval 0 =
      ((k + n).choose k : R) * (hyperderiv (k + n) (p.comp (X - C c))).eval 0 := by
    have happ : (hasseDeriv k) ((hasseDeriv n) (p.comp (X - C c))) =
        ((k + n).choose k) • (hasseDeriv (k + n) (p.comp (X - C c))) :=
      LinearMap.congr_fun (Polynomial.hasseDeriv_comp (R := R) k n) (p.comp (X - C c))
    rw [hyperderiv_def, hyperderiv_def, hyperderiv_def, happ, Polynomial.eval_smul, nsmul_eq_mul]
  have h2 : (hyperderiv k ((hyperderiv n p).comp (X - C c))).eval 0 =
      ((k + n).choose k : R) * (hyperderiv (k + n) p).eval (-c) := by
    rw [hyperderiv_def, ← Polynomial.taylor_coeff]
    have hcomp_eq : ((hyperderiv n p).comp (X - C c)).taylor 0 = (hyperderiv n p).taylor (-c) := by
      simp [Polynomial.taylor_apply, sub_eq_add_neg]
    rw [hcomp_eq, Polynomial.taylor_coeff]
    have happ : (hasseDeriv k) ((hasseDeriv n) p) =
        ((k + n).choose k) • (hasseDeriv (k + n) p) :=
      LinearMap.congr_fun (Polynomial.hasseDeriv_comp (R := R) k n) p
    rw [hyperderiv_def, happ, Polynomial.eval_smul, nsmul_eq_mul, ← hyperderiv_def]
  rw [← hyperderiv_def, ← hyperderiv_def, h1, h2]
  congr 1
  rw [hyperderiv_def, hyperderiv_def, ← Polynomial.taylor_coeff, ← Polynomial.taylor_coeff]
  congr 1
  simp [Polynomial.taylor_apply, sub_eq_add_neg]

/-- Hyperderivative of a shifted monomial `(X - C c) ^ t`:
`∂^{(n)} ((X - C c)^t) = C (t.choose n) * (X - C c)^(t - n)` for `n ≤ t`, and `0` for `t < n`. -/
theorem hyperderiv_X_sub_C_pow (c : R) (t n : ℕ) :
    hyperderiv n ((X - C c) ^ t) =
      if n ≤ t then C (Nat.choose t n : R) * (X - C c) ^ (t - n) else 0 := by
  have hcomp : ((X - C c : R[X]) ^ t) = (X ^ t).comp (X - C c) := by simp
  rw [hcomp, hyperderiv_comp_X_sub_C, ← monomial_one_right_eq_X_pow]
  rw [hyperderiv_def, Polynomial.hasseDeriv_monomial, mul_one, ← C_mul_X_pow_eq_monomial,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  split_ifs with hnt
  · rfl
  · push Not at hnt
    rw [Nat.choose_eq_zero_of_lt hnt, Nat.cast_zero, map_zero, zero_mul]

/-- `∂^{(t)} ((X - C c) ^ t) = 1`. -/
@[simp]
theorem hyperderiv_self_X_sub_C_pow (c : R) (t : ℕ) :
    hyperderiv t ((X - C c) ^ t) = 1 := by
  rw [hyperderiv_X_sub_C_pow, ite_eq_left le_rfl, Nat.choose_self, Nat.cast_one, map_one,
    Nat.sub_self, pow_zero, mul_one]

/-- Divisibility by `(X - C a) ^ m` is equivalent to vanishing of the first `m` hyperderivatives
at `a`. -/
theorem dvd_X_sub_C_pow_iff_forall_hyperderiv_eval_eq_zero (f : R[X]) (a : R) (m : ℕ) :
    (X - C a) ^ m ∣ f ↔ ∀ j < m, (hyperderiv j f).eval a = 0 := by
  have hdvd : (X - C a) ^ m ∣ f ↔ (X ^ m : R[X]) ∣ f.taylor a := by
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨g.taylor a, ?_⟩
      rw [Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_apply,
        Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    · rintro ⟨g, hg⟩
      refine ⟨g.comp (X - C a), ?_⟩
      have h1 := congrArg (fun p : R[X] ↦ p.comp (X - C a)) hg
      rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.taylor_apply,
        Polynomial.comp_assoc, show (X + C a : R[X]).comp (X - C a) = X by simp,
        Polynomial.comp_X] at h1
      exact h1
  rw [hdvd, Polynomial.X_pow_dvd_iff]
  refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  rw [Polynomial.taylor_coeff, ← hyperderiv_def]

/-- **Formal Hasse–Taylor expansion**: for any polynomial `f : R[X]` and `u : R`,
`f(X) = ∑_{j = 0}^{deg f} (∂^{(j)} f)(u) (X - u)^j`. -/
theorem eq_sum_hyperderiv_mul_X_sub_C_pow (f : R[X]) (u : R) :
    ∑ j ∈ Finset.range (f.natDegree + 1),
        Polynomial.C ((hyperderiv j f).eval u) * (Polynomial.X - Polynomial.C u) ^ j = f := by
  have hsum := Polynomial.sum_taylor_eq f u
  rw [Polynomial.sum_over_range (Polynomial.taylor u f) (fun _ ↦ by simp),
    Polynomial.natDegree_taylor] at hsum
  simpa [Polynomial.taylor_coeff, hyperderiv_def] using hsum

end RingHyperderivatives

section FieldHyperderivatives

variable {F : Type*} [Field F]

/-- Over a field `F`, a nonzero polynomial `f : F[X]` has root multiplicity `m` at `a` if and only
if `(∂^{(j)} f)(a) = 0` for all `j < m` and `(∂^{(m)} f)(a) ≠ 0`. -/
theorem rootMultiplicity_eq_iff_hyperderiv {f : F[X]} (hf : f ≠ 0) (a : F) (m : ℕ) :
    f.rootMultiplicity a = m ↔
      (∀ j < m, (hyperderiv j f).eval a = 0) ∧ (hyperderiv m f).eval a ≠ 0 := by
  have hle : ∀ k : ℕ, k ≤ f.rootMultiplicity a ↔ ∀ j < k, (hyperderiv j f).eval a = 0 := by
    intro k
    rw [Polynomial.le_rootMultiplicity_iff hf,
      dvd_X_sub_C_pow_iff_forall_hyperderiv_eval_eq_zero]
  constructor
  · rintro rfl
    refine ⟨(hle _).mp le_rfl, fun hm ↦ ?_⟩
    have hsucc : f.rootMultiplicity a + 1 ≤ f.rootMultiplicity a := by
      rw [hle]
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact (hle _).mp le_rfl j hlt
      · exact hm
    omega
  · rintro ⟨h1, hm⟩
    have hge : m ≤ f.rootMultiplicity a := (hle m).mpr h1
    have hlt : ¬ m + 1 ≤ f.rootMultiplicity a := by
      rw [hle]
      intro h2
      exact hm (h2 m (Nat.lt_succ_self m))
    omega

end FieldHyperderivatives

/-! ### Hyperderivative Reed–Solomon (HRS) codes and MDS optimality -/

section HRSCode

variable {F : Type*} [Field F]

/-- The HRS evaluation linear map `Ev_{A, V} : F[X]_{< k} →ₗ[F] Matrix (Fin s) (Fin r) F`
sending `f` to `((V i j : F) * (∂^{(i)} f)(α j))_{i, j}`. -/
noncomputable def hrsEvalLinearMap {s r : ℕ} (α : Fin r → F)
    (V : Matrix (Fin s) (Fin r) Fˣ) (k : ℕ) :
    Polynomial.degreeLT F k →ₗ[F] Matrix (Fin s) (Fin r) F where
  toFun f := Matrix.of fun i j ↦ (V i j : F) * (hyperderiv i.1 f.1).eval (α j)
  map_add' f g := by
    ext i j
    simp [Matrix.of_apply, Polynomial.eval_add, mul_add]
  map_smul' c f := by
    ext i j
    simp only [Matrix.of_apply, Submodule.coe_smul_of_tower, hyperderiv_smul,
      Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply, Matrix.smul_apply]
    ring

/-- Explicit constructor equation for `hrsEvalLinearMap`. -/
theorem hrsEvalLinearMap_def {s r : ℕ} (α : Fin r → F)
    (V : Matrix (Fin s) (Fin r) Fˣ) (k : ℕ) :
    hrsEvalLinearMap α V k =
      { toFun := fun f ↦ Matrix.of fun i j ↦ (V i j : F) * (hyperderiv i.1 f.1).eval (α j)
        map_add' := fun f g ↦ by
          ext i j
          simp [Matrix.of_apply, Polynomial.eval_add, mul_add]
        map_smul' := fun c f ↦ by
          ext i j
          simp only [Matrix.of_apply, Submodule.coe_smul_of_tower, hyperderiv_smul,
            Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply, Matrix.smul_apply]
          ring } := (rfl)

/-- Entry evaluation of `hrsEvalLinearMap`. -/
@[simp, grind =]
theorem hrsEvalLinearMap_apply {s r : ℕ} (α : Fin r → F)
    (V : Matrix (Fin s) (Fin r) Fˣ) (k : ℕ) (f : Polynomial.degreeLT F k)
    (i : Fin s) (j : Fin r) :
    hrsEvalLinearMap α V k f i j = (V i j : F) * (hyperderiv i.1 f.1).eval (α j) := (rfl)

/-- The **Hyperderivative Reed–Solomon (HRS) code** `HRS_k(A, V, s, r)` as an `F`-linear
subspace of `Matrix (Fin s) (Fin r) F`. -/
noncomputable def hrsCode {s r : ℕ} (α : Fin r → F)
    (V : Matrix (Fin s) (Fin r) Fˣ) (k : ℕ) :
    Submodule F (Matrix (Fin s) (Fin r) F) :=
  LinearMap.range (hrsEvalLinearMap α V k)

/-- Defining range formula for `hrsCode`. -/
theorem hrsCode_def {s r : ℕ} (α : Fin r → F)
    (V : Matrix (Fin s) (Fin r) Fˣ) (k : ℕ) :
    hrsCode α V k = LinearMap.range (hrsEvalLinearMap α V k) := (rfl)

/-- Membership characterization for `hrsCode`. -/
@[simp, grind =]
theorem mem_hrsCode {s r : ℕ} {α : Fin r → F} {V : Matrix (Fin s) (Fin r) Fˣ} {k : ℕ}
    {M : Matrix (Fin s) (Fin r) F} :
    M ∈ hrsCode α V k ↔
      ∃ f : F[X], f ∈ Polynomial.degreeLT F k ∧
        ∀ (i : Fin s) (j : Fin r), (V i j : F) * (hyperderiv i.1 f).eval (α j) = M i j := by
  rw [hrsCode_def, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨f, hf⟩, rfl⟩
    exact ⟨f, hf, fun _ _ ↦ rfl⟩
  · rintro ⟨f, hf, hM⟩
    exact ⟨⟨f, hf⟩, Matrix.ext hM⟩

/-- At `k = 0`, `hrsCode α V 0` is the zero code `⊥`. -/
@[simp]
theorem hrsCode_zero {s r : ℕ} (α : Fin r → F) (V : Matrix (Fin s) (Fin r) Fˣ) :
    hrsCode α V 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun M hM ↦ ?_
  obtain ⟨f, hf, hM⟩ := mem_hrsCode.mp hM
  rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hf
  have hf0 : f = 0 := Polynomial.degree_eq_bot.mp (by
    cases hdeg : f.degree with
    | bot => rfl
    | coe d =>
      rw [hdeg] at hf
      exact absurd hf (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d))))
  ext i j
  simpa [hf0] using (hM i j).symm

/-- Monotonicity of `hrsCode` in the degree bound `k`. -/
@[gcongr]
theorem hrsCode_mono {s r : ℕ} (α : Fin r → F) (V : Matrix (Fin s) (Fin r) Fˣ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    hrsCode α V k₁ ≤ hrsCode α V k₂ := by
  intro M hM
  obtain ⟨f, hf, hM⟩ := mem_hrsCode.mp hM
  refine mem_hrsCode.mpr ⟨f, ?_, hM⟩
  rw [Polynomial.mem_degreeLT] at hf ⊢
  exact hf.trans_le (Nat.cast_le.mpr hk)

/-- When `s = 1`, `hrsCode α V k` corresponds via row-0 projection to the Generalized
Reed–Solomon code `TauCeti.grsCode α (fun j ↦ V 0 j) k`. -/
theorem hrsCode_one_eq_comap_grsCode {r : ℕ} (α : Fin r → F)
    (V : Matrix (Fin 1) (Fin r) Fˣ) (k : ℕ) :
    hrsCode α V k =
      (TauCeti.grsCode α (fun j ↦ V 0 j) k).comap
        ({ toFun := fun (M : Matrix (Fin 1) (Fin r) F) (j : Fin r) ↦ M 0 j
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : Matrix (Fin 1) (Fin r) F →ₗ[F] (Fin r → F)) := by
  let proj : Matrix (Fin 1) (Fin r) F →ₗ[F] (Fin r → F) :=
    { toFun := fun M j ↦ M 0 j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hproj : ∀ M : Matrix (Fin 1) (Fin r) F, proj M = fun j ↦ M 0 j := fun _ ↦ rfl
  change hrsCode α V k = (TauCeti.grsCode α (fun j ↦ V 0 j) k).comap proj
  ext M
  simp only [mem_hrsCode, Submodule.mem_comap, hproj, TauCeti.mem_grsCode]
  constructor
  · rintro ⟨f, hf, hM⟩
    refine ⟨f, hf, fun j ↦ ?_⟩
    simpa using hM 0 j
  · rintro ⟨f, hf, hM⟩
    refine ⟨f, hf, fun i j ↦ ?_⟩
    fin_cases i
    simpa using hM j

/-- When the multiplier matrix `V` is the all-ones matrix, `HRS_k(A, V, s, r)` reduces to the
classical **NRT Reed–Solomon (NRT RS) code** over `Matrix (Fin s) (Fin r) F`. -/
noncomputable def nrtRSCode {s r : ℕ} (α : Fin r → F) (k : ℕ) :
    Submodule F (Matrix (Fin s) (Fin r) F) :=
  hrsCode α (fun _ _ ↦ 1) k

/-- Defining equation for `nrtRSCode`. -/
theorem nrtRSCode_def {s r : ℕ} (α : Fin r → F) (k : ℕ) :
    (nrtRSCode α k : Submodule F (Matrix (Fin s) (Fin r) F)) = hrsCode α (fun _ _ ↦ 1) k :=
  (rfl)

/-- When `α : Fin r → F` is injective and `k ≤ r * s`, the HRS evaluation map
`hrsEvalLinearMap α V k` is injective. -/
theorem injective_hrsEvalLinearMap {s r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (V : Matrix (Fin s) (Fin r) Fˣ) {k : ℕ} (hk : k ≤ r * s) :
    Function.Injective (hrsEvalLinearMap α V k) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨f, hf⟩ h0
  ext1
  by_contra hf_ne
  have hdvd_each : ∀ j : Fin r, (X - C (α j)) ^ s ∣ f := by
    intro j
    rw [dvd_X_sub_C_pow_iff_forall_hyperderiv_eval_eq_zero]
    intro i hi
    have hij : hrsEvalLinearMap α V k ⟨f, hf⟩ ⟨i, hi⟩ j = 0 := congrFun (congrFun h0 ⟨i, hi⟩) j
    rw [hrsEvalLinearMap_apply] at hij
    exact (Units.mul_right_eq_zero (V ⟨i, hi⟩ j)).mp hij
  have hcop : Set.Pairwise ((Finset.univ : Finset (Fin r)) : Set (Fin r)) fun j₁ j₂ ↦
      IsCoprime ((X - C (α j₁)) ^ s) ((X - C (α j₂)) ^ s) := by
    intro j₁ _ j₂ _ hne
    refine IsCoprime.pow ⟨C ((α j₂ - α j₁)⁻¹), -C ((α j₂ - α j₁)⁻¹), ?_⟩
    have hsub : (X - C (α j₁) : F[X]) - (X - C (α j₂)) = C (α j₂ - α j₁) := by
      rw [map_sub]; ring
    calc
      C ((α j₂ - α j₁)⁻¹) * (X - C (α j₁)) + -C ((α j₂ - α j₁)⁻¹) * (X - C (α j₂)) =
          C ((α j₂ - α j₁)⁻¹) * ((X - C (α j₁)) - (X - C (α j₂))) := by ring
      _ = 1 := by
          rw [hsub, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (hα.ne hne.symm)), map_one]
  have hdvd_prod : (∏ j : Fin r, (X - C (α j)) ^ s) ∣ f :=
    Finset.prod_dvd_of_coprime hcop fun j _ ↦ hdvd_each j
  have hprod_ne : (∏ j : Fin r, (X - C (α j)) ^ s) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero s (Polynomial.X_sub_C_ne_zero (α j))
  have hdeg_le : (∏ j : Fin r, (X - C (α j)) ^ s).natDegree ≤ f.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd_prod hf_ne
  have hprod_deg : (∏ j : Fin r, (X - C (α j)) ^ s).natDegree = r * s := by
    rw [Polynomial.natDegree_prod _ _ fun j _ ↦ pow_ne_zero s (Polynomial.X_sub_C_ne_zero (α j))]
    simp [Polynomial.natDegree_pow]
  have hdeg_lt : f.natDegree < k :=
    (Polynomial.natDegree_lt_iff_degree_lt hf_ne).mpr (Polynomial.mem_degreeLT.mp hf)
  omega

/-- Bundled `F`-linear encoding isomorphism `Polynomial.degreeLT F k ≃ₗ[F] hrsCode α V k` when `α`
is injective and `k ≤ r * s`. -/
noncomputable def hrsEncodingEquiv {s r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (V : Matrix (Fin s) (Fin r) Fˣ) {k : ℕ} (hk : k ≤ r * s) :
    Polynomial.degreeLT F k ≃ₗ[F] hrsCode α V k :=
  LinearEquiv.ofInjective (hrsEvalLinearMap α V k) (injective_hrsEvalLinearMap hα V hk)

/-- Coercing `hrsEncodingEquiv hα V hk f` to a matrix yields `hrsEvalLinearMap α V k f`. -/
@[simp]
theorem coe_hrsEncodingEquiv_apply {s r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (V : Matrix (Fin s) (Fin r) Fˣ) {k : ℕ} (hk : k ≤ r * s)
    (f : Polynomial.degreeLT F k) :
    (hrsEncodingEquiv hα V hk f : Matrix (Fin s) (Fin r) F) = hrsEvalLinearMap α V k f := (rfl)

/-- When `α : Fin r → F` is injective and `k ≤ r * s`, `hrsCode α V k` has exact dimension `k`. -/
@[simp]
theorem finrank_hrsCode {s r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (V : Matrix (Fin s) (Fin r) Fˣ) {k : ℕ} (hk : k ≤ r * s) :
    Module.finrank F (hrsCode α V k) = k := by
  rw [← (hrsEncodingEquiv hα V hk).finrank_eq, (Polynomial.degreeLTEquiv F k).finrank_eq,
    Module.finrank_fin_fun]

/-- For every nonzero `f ∈ Polynomial.degreeLT F k` (`1 ≤ k ≤ r * s`), the NRT weight of
`hrsEvalLinearMap α V k f` is at least `r * s - k + 1`. -/
theorem nrtWeight_hrsEvalLinearMap_ge {s r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (V : Matrix (Fin s) (Fin r) Fˣ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ r * s)
    {f : Polynomial.degreeLT F k} (hf0 : f ≠ 0) :
    r * s - k + 1 ≤ nrtWeight (hrsEvalLinearMap α V k f) := by
  classical
  have hf_ne : f.1 ≠ 0 := Subtype.coe_injective.ne hf0
  have hdeg : f.1.natDegree ≤ k - 1 := by
    have hlt := (Polynomial.natDegree_lt_iff_degree_lt hf_ne).mpr (Polynomial.mem_degreeLT.mp f.2)
    omega
  have hcol : ∀ j : Fin r,
      s - min (f.1.rootMultiplicity (α j)) s ≤
        nrtColumnWeight fun i : Fin s ↦ hrsEvalLinearMap α V k f i j := by
    intro j
    set ν := f.1.rootMultiplicity (α j)
    have hmult := (rootMultiplicity_eq_iff_hyperderiv hf_ne (α j) ν).mp rfl
    by_cases hνs : ν < s
    · have hne_entry : (fun i : Fin s ↦ hrsEvalLinearMap α V k f i j) ⟨ν, hνs⟩ ≠ 0 := by
        dsimp only
        rw [hrsEvalLinearMap_apply]
        exact mul_ne_zero (V ⟨ν, hνs⟩ j).ne_zero hmult.2
      have hmin_eq : min ν s = ν := Nat.min_eq_left hνs.le
      rw [hmin_eq]
      exact sub_le_nrtColumnWeight_of_ne_zero (v := fun i : Fin s ↦ hrsEvalLinearMap α V k f i j)
        (i := ⟨ν, hνs⟩) hne_entry
    · have hmin_eq : min ν s = s := Nat.min_eq_right (not_lt.mp hνs)
      rw [hmin_eq, Nat.sub_self]
      exact Nat.zero_le _
  have hsum_min : ∑ j : Fin r, min (f.1.rootMultiplicity (α j)) s ≤ k - 1 := by
    have hcop : Set.Pairwise ((Finset.univ : Finset (Fin r)) : Set (Fin r)) fun j₁ j₂ ↦
        IsCoprime ((X - C (α j₁)) ^ f.1.rootMultiplicity (α j₁))
          ((X - C (α j₂)) ^ f.1.rootMultiplicity (α j₂)) := by
      intro j₁ _ j₂ _ hne
      refine IsCoprime.pow ⟨C ((α j₂ - α j₁)⁻¹), -C ((α j₂ - α j₁)⁻¹), ?_⟩
      have hsub : (X - C (α j₁) : F[X]) - (X - C (α j₂)) = C (α j₂ - α j₁) := by
        rw [map_sub]; ring
      calc
        C ((α j₂ - α j₁)⁻¹) * (X - C (α j₁)) + -C ((α j₂ - α j₁)⁻¹) * (X - C (α j₂)) =
            C ((α j₂ - α j₁)⁻¹) * ((X - C (α j₁)) - (X - C (α j₂))) := by ring
        _ = 1 := by
            rw [hsub, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (hα.ne hne.symm)), map_one]
    have hdvd_prod : (∏ j : Fin r, (X - C (α j)) ^ f.1.rootMultiplicity (α j)) ∣ f.1 :=
      Finset.prod_dvd_of_coprime hcop fun j _ ↦ Polynomial.pow_rootMultiplicity_dvd f.1 (α j)
    have hdeg_le : (∏ j : Fin r, (X - C (α j)) ^ f.1.rootMultiplicity (α j)).natDegree ≤
        f.1.natDegree := Polynomial.natDegree_le_of_dvd hdvd_prod hf_ne
    have hprod_deg : (∏ j : Fin r, (X - C (α j)) ^ f.1.rootMultiplicity (α j)).natDegree =
        ∑ j : Fin r, f.1.rootMultiplicity (α j) := by
      rw [Polynomial.natDegree_prod _ _ fun j _ ↦
        pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (α j))]
      simp [Polynomial.natDegree_pow]
    calc
      ∑ j : Fin r, min (f.1.rootMultiplicity (α j)) s
          ≤ ∑ j : Fin r, f.1.rootMultiplicity (α j) :=
            Finset.sum_le_sum fun j _ ↦ Nat.min_le_left _ _
      _ ≤ f.1.natDegree := hprod_deg ▸ hdeg_le
      _ ≤ k - 1 := hdeg
  have hsum_col :
      r * s - ∑ j : Fin r, min (f.1.rootMultiplicity (α j)) s ≤
        nrtWeight (hrsEvalLinearMap α V k f) := by
    rw [nrtWeight_def]
    have hsub_sum :
        (∑ j : Fin r, (s - min (f.1.rootMultiplicity (α j)) s)) =
          r * s - ∑ j : Fin r, min (f.1.rootMultiplicity (α j)) s := by
      have hle : ∀ j ∈ (Finset.univ : Finset (Fin r)),
          min (f.1.rootMultiplicity (α j)) s ≤ s := fun _ _ ↦ Nat.min_le_right _ _
      rw [Finset.sum_tsub_distrib _ hle, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    rw [← hsub_sum]
    exact Finset.sum_le_sum fun j _ ↦ hcol j
  omega

/-- **Theorem 6 (NRT minimum distance of HRS codes)**: over a finite field `F`, for `α : Fin r → F`
injective and `1 ≤ k ≤ r * s`, `d_NRT(HRS_k(A, V, s, r)) = r * s - k + 1`. -/
theorem nrtMinDist_hrsCode [Finite F] {s r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (V : Matrix (Fin s) (Fin r) Fˣ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ r * s) :
    nrtMinDist (hrsCode α V k : Set (Matrix (Fin s) (Fin r) F)) = r * s - k + 1 := by
  have hdim : Module.finrank F (hrsCode α V k) = k := finrank_hrsCode hα V hk
  have hne : hrsCode α V k ≠ ⊥ := by
    intro hbot
    rw [hbot, Module.finrank_zero_of_subsingleton] at hdim
    omega
  have hub := nrt_linear_singleton_bound (C := hrsCode α V k) (by rw [hdim]; exact hk1)
  rw [hdim] at hub
  have hlb : r * s - k + 1 ≤ nrtMinDist (hrsCode α V k : Set (Matrix (Fin s) (Fin r) F)) := by
    refine le_nrtMinDist_of_forall hne fun M hM hM0 ↦ ?_
    rw [hrsCode_def, LinearMap.mem_range] at hM
    obtain ⟨f, rfl⟩ := hM
    have hf0 : f ≠ 0 := fun h ↦ hM0 (by simp [h])
    exact nrtWeight_hrsEvalLinearMap_ge hα V hk1 hk hf0
  omega

/-- **Theorem 6 (MDS property of HRS codes)**: over a finite field `F`, for `α : Fin r → F`
injective and `1 ≤ k ≤ r * s`, `HRS_k(A, V, s, r)` is an `[r * s, k]` MDS NRT-metric code. -/
theorem isMDSNRTCode_hrsCode [Finite F] {s r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    (V : Matrix (Fin s) (Fin r) Fˣ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ r * s) :
    IsMDSNRTCode (hrsCode α V k) :=
  (isMDSNRTCode_def _).mpr
    ⟨by rw [finrank_hrsCode hα V hk]; exact hk1,
     by rw [finrank_hrsCode hα V hk]; exact nrtMinDist_hrsCode hα V hk1 hk⟩

/-- **MDS property of NRT Reed–Solomon codes**: over a finite field `F`, for `α : Fin r → F`
injective and `1 ≤ k ≤ r * s`, `nrtRSCode α k` is an `[r * s, k]` MDS NRT-metric code. -/
theorem isMDSNRTCode_nrtRSCode [Finite F] {s r : ℕ} {α : Fin r → F} (hα : Function.Injective α)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ r * s) :
    IsMDSNRTCode (nrtRSCode (s := s) α k) :=
  isMDSNRTCode_hrsCode hα (fun _ _ ↦ 1) hk1 hk

/-- Concrete non-degenerate witness for Theorem 6: over `𝔽_5`, `HRS_4({0, 1, 2}, 1, 2, 3)` is an
`[6, 4]` MDS NRT-metric code (`finrank = 4`, `nrtMinDist = 3`). -/
theorem isMDSNRTCode_hrsCode_zmod5_witness :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    IsMDSNRTCode
      (hrsCode (![0, 1, 2] : Fin 3 →
        ZMod 5) (fun (_ : Fin 2) (_ : Fin 3) ↦ (1 : (ZMod 5)ˣ)) 4) := by
  have hα : Function.Injective (![0, 1, 2] : Fin 3 → ZMod 5) := by decide
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact isMDSNRTCode_hrsCode hα (fun (_ : Fin 2) (_ : Fin 3) ↦ (1 : (ZMod 5)ˣ))
    (by decide) (by decide)

end HRSCode

end Papers.arxiv_2607_19905
