module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Li, Li Tie, Peng Wang, Zihan Liu, "An
   algebraic proof of Colombo's difference-power determinant conjecture", arXiv:2608.28274 (v1),
   https://arxiv.org/abs/2608.28274. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28274.Defs
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.Polynomial.Homogenize

/-!
# Projective Linear Factorization, GL₂(ℝ) Invariance, and Projective Rolle's Theorem

Foundational real binary-form root-counting machinery for `arXiv:2608.28274v1`:

1. Factorization characterization of `realFactorCount` (`\tau(F)`) into real linear factors and
   a homogeneous factor having no nontrivial real zero, yielding `GL₂(ℝ)` invariance
   `realFactorCount_linearSubst` via `MvPolynomial.linearSubst` and the degree bound
   `realFactorCount_le_totalDegree`.
2. Projective directional derivative `dirDerivX t` and projective Rolle's inequality
   `realFactorCount_le_dirDerivX_succ`.

## Main declarations

- `Papers.«arxiv-2608.28274».exists_factorization_realFactorCount`: real linear factorization of
  any nonzero homogeneous binary form with factor count `realFactorCount F`.
- `Papers.«arxiv-2608.28274».realFactorCount_eq_of_factorization`: uniqueness of `realFactorCount`
  from a zero-free remainder factor.
- `Papers.«arxiv-2608.28274».realFactorCount_linearSubst`: `GL₂(ℝ)` invariance of
  `realFactorCount` under `MvPolynomial.linearSubst`.
- `Papers.«arxiv-2608.28274».realFactorCount_le_totalDegree`: `\tau(F) \le d` for nonzero
  degree-`d` homogeneous forms.
- `Papers.«arxiv-2608.28274».dirDerivX`: projective directional derivative
  `-t \partial_X + \partial_Y`.
- `Papers.«arxiv-2608.28274».dehomogenizeY_pderiv_zero`: compatibility of `dehomogenizeY` with
  `\partial_X` and polynomial derivative.
- `Papers.«arxiv-2608.28274».realFactorCount_le_dirDerivX_succ`: projective Rolle's inequality
  `\tau(F) \le \tau((-t \partial_X + \partial_Y) F) + 1`.
-/

public section

namespace Papers.arxiv_2608_28274

open MvPolynomial
open scoped Matrix

/-! ### 1. Real Linear Factorization, GL₂(ℝ) Invariance, and Degree Bound -/

private lemma eval_homogenize_ne_zero_of_roots_eq_zero {q : Polynomial ℝ} (hq_ne : q ≠ 0)
    (hq_roots : q.roots = 0) {w : Fin 2 → ℝ} (hw : w ≠ 0) :
    eval w (q.homogenize q.natDegree) ≠ 0 := by
  by_cases hw1 : w 1 = 0
  · have hw0 : w 0 ≠ 0 := fun h0 ↦ hw (funext fun i ↦ by fin_cases i <;> simp [h0, hw1])
    have hev := Polynomial.aeval_homogenize_of_eq_zero q q.natDegree w hw1
    change eval w (q.homogenize q.natDegree) = q.coeff q.natDegree * w 0 ^ q.natDegree at hev
    rw [hev]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq_ne) (pow_ne_zero _ hw0)
  · rw [Polynomial.eval_homogenize le_rfl w hw1]
    have hq_eval : q.eval (w 0 / w 1) ≠ 0 :=
      (Polynomial.roots_eq_zero_iff_not_isRoot hq_ne).mp hq_roots (w 0 / w 1)
    exact mul_ne_zero hq_eval (pow_ne_zero _ hw1)

/-- Any nonzero degree-`d` homogeneous binary form `F` factors as
`F = (∏ i : Fin (realFactorCount F), linearForm (v i)) * G` where each `v i ≠ 0` and `G` is
homogeneous without nontrivial real zeros. -/
theorem exists_factorization_realFactorCount {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hne : F ≠ 0) :
    ∃ (k : ℕ) (v : Fin k → (Fin 2 → ℝ)) (G : MvPolynomial (Fin 2) ℝ) (dg : ℕ),
      k = realFactorCount F ∧ (∀ i, v i ≠ 0) ∧ G.IsHomogeneous dg ∧
      (∀ w : Fin 2 → ℝ, w ≠ 0 → eval w G ≠ 0) ∧
      F = (∏ i : Fin k, linearForm (v i)) * G := by
  let p : Polynomial ℝ := dehomogenizeY F
  have hp_ne : p ≠ 0 := dehomogenizeY_ne_zero_of_isHomogeneous hF hne
  have hp_deg : p.natDegree ≤ d := natDegree_dehomogenizeY_le hF
  obtain ⟨q, hq_mul, hq_deg, hq_roots⟩ := Polynomial.exists_prod_multiset_X_sub_C_mul p
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq_mul
    exact hp_ne hq_mul.symm
  obtain ⟨l, hl⟩ := Quotient.exists_rep p.roots
  have hl_eq : (l : Multiset ℝ) = p.roots := hl
  have hl_len : l.length = p.roots.card := by rw [← hl_eq, Multiset.coe_card]
  let m : ℕ := d - p.natDegree
  let v : Fin (m + l.length) → (Fin 2 → ℝ) :=
    Fin.addCases (fun _ ↦ ![0, 1]) (fun i ↦ ![1, -l[i.1]])
  let G : MvPolynomial (Fin 2) ℝ := q.homogenize q.natDegree
  refine ⟨m + l.length, v, G, q.natDegree, ?_, ?_, Polynomial.isHomogeneous_homogenize q,
    fun w hw ↦ eval_homogenize_ne_zero_of_roots_eq_zero hq_ne hq_roots hw, ?_⟩
  · rw [realFactorCount_eq_of_isHomogeneous hF hne, hl_len]
  · intro j
    induction j using Fin.addCases with
    | left i =>
      intro h0
      have h1 := congrFun h0 (1 : Fin 2)
      simp [v] at h1
    | right i =>
      intro h0
      have h1 := congrFun h0 (0 : Fin 2)
      simp [v] at h1
  · have hprod_eq : (∏ i : Fin (m + l.length), linearForm (v i)) =
        X (1 : Fin 2) ^ m * ∏ i : Fin l.length, linearForm ![1, -l[i.1]] := by
      rw [Fin.prod_univ_add]
      have hleft :
          (∏ i : Fin m, linearForm (v (Fin.castAdd l.length i))) =
            X (1 : Fin 2) ^ m := by
        calc
          ∏ i : Fin m, linearForm (v (Fin.castAdd l.length i)) =
              ∏ _i : Fin m, (X 1 : MvPolynomial (Fin 2) ℝ) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            simp [v, linearForm_def, Fin.sum_univ_two]
          _ = X (1 : Fin 2) ^ m := by simp
      have hright :
          (∏ i : Fin l.length, linearForm (v (Fin.natAdd m i))) =
            ∏ i : Fin l.length, linearForm ![1, -l[i.1]] := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [v]
      rw [hleft, hright]
    have hL_hom : (∏ i : Fin l.length, linearForm ![1, -l[i.1]]).IsHomogeneous l.length := by
      simpa using IsHomogeneous.prod Finset.univ
        (fun i : Fin l.length ↦ linearForm ![1, -l[i.1]]) (fun _ ↦ 1)
        fun _ _ ↦ isHomogeneous_linearForm _
    have hRHS_hom : ((∏ i : Fin (m + l.length), linearForm (v i)) * G).IsHomogeneous d := by
      have hm_hom : (X (1 : Fin 2) ^ m).IsHomogeneous m := isHomogeneous_X_pow (R := ℝ) 1 m
      have htot : m + l.length + q.natDegree = d := by omega
      rw [← htot, hprod_eq]
      exact (hm_hom.mul hL_hom).mul (Polynomial.isHomogeneous_homogenize q)
    have hRHS_deh : dehomogenizeY ((∏ i : Fin (m + l.length), linearForm (v i)) * G) =
        dehomogenizeY F := by
      have hG_deh : dehomogenizeY G = q := by
        rw [dehomogenizeY_def]
        exact Polynomial.aeval_homogenize_X_one q le_rfl
      rw [hprod_eq, dehomogenizeY_mul, dehomogenizeY_mul, dehomogenizeY_pow, dehomogenizeY_X_one,
        one_pow, one_mul, hG_deh]
      have hL_deh : dehomogenizeY (∏ i : Fin l.length, linearForm ![1, -l[i.1]]) =
          (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
        rw [dehomogenizeY_def, map_prod, ← hl_eq, Multiset.map_coe, Multiset.prod_coe,
          ← Fin.prod_univ_fun_getElem l (fun a ↦ Polynomial.X - Polynomial.C a)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [linearForm_def, Fin.sum_univ_two, sub_eq_add_neg]
      rw [hL_deh, hq_mul]
    have hF_hom' := Polynomial.homogenize_eq_of_isHomogeneous hF (dehomogenizeY_def F).symm
    have hRHS_hom' := Polynomial.homogenize_eq_of_isHomogeneous hRHS_hom (dehomogenizeY_def _).symm
    rw [← hF_hom', ← hRHS_hom', hRHS_deh]

private lemma realFactorCount_one : realFactorCount 1 = 0 := by
  have h1 : (1 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 0 := isHomogeneous_one (Fin 2) ℝ
  rw [realFactorCount_eq_of_isHomogeneous h1 one_ne_zero, dehomogenizeY_one,
    Polynomial.natDegree_one, Polynomial.roots_one]
  simp

private lemma realFactorCount_prod_linearForm {k : ℕ} (v : Fin k → (Fin 2 → ℝ))
    (hv : ∀ i, v i ≠ 0) :
    realFactorCount (∏ i : Fin k, linearForm (v i)) = k := by
  induction k with
  | zero => simp [realFactorCount_one]
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    have hprod_hom : (∏ i : Fin k, linearForm (v i.castSucc)).IsHomogeneous k := by
      simpa using IsHomogeneous.prod Finset.univ
        (fun i : Fin k ↦ linearForm (v i.castSucc)) (fun _ ↦ 1)
        fun _ _ ↦ isHomogeneous_linearForm _
    have hprod_ne : (∏ i : Fin k, linearForm (v i.castSucc)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      rw [ne_eq, linearForm_eq_zero_iff]
      exact hv i.castSucc
    have hlast_ne : linearForm (v (Fin.last k)) ≠ 0 := by
      rw [ne_eq, linearForm_eq_zero_iff]
      exact hv (Fin.last k)
    rw [realFactorCount_mul hprod_hom (isHomogeneous_linearForm _) hprod_ne hlast_ne,
      ih (fun i ↦ v i.castSucc) (fun i ↦ hv i.castSucc),
      realFactorCount_linearForm (hv (Fin.last k))]

/-- Conversely, if `F = (∏ i : Fin k, linearForm (v i)) * G` where each `v i ≠ 0` and `G` is
homogeneous with no nontrivial real zero, then `realFactorCount F = k`. -/
theorem realFactorCount_eq_of_factorization {k dg : ℕ} {v : Fin k → (Fin 2 → ℝ)}
    {G : MvPolynomial (Fin 2) ℝ} (hv : ∀ i, v i ≠ 0) (hG : G.IsHomogeneous dg)
    (hG_eval : ∀ w : Fin 2 → ℝ, w ≠ 0 → eval w G ≠ 0) :
    realFactorCount ((∏ i : Fin k, linearForm (v i)) * G) = k := by
  have h10 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hev10 : eval ![1, 0] G ≠ 0 := hG_eval ![1, 0] h10
  have hG_ne : G ≠ 0 := by
    intro h0
    apply hev10
    simp [h0]
  have hG_count : realFactorCount G = 0 := by
    rw [realFactorCount_eq_of_isHomogeneous hG hG_ne]
    have hq_ne : dehomogenizeY G ≠ 0 := dehomogenizeY_ne_zero_of_isHomogeneous hG hG_ne
    have hq_roots : (dehomogenizeY G).roots = 0 := by
      rw [Polynomial.roots_eq_zero_iff_not_isRoot hq_ne]
      intro t ht
      have ht' : (dehomogenizeY G).eval t = 0 := ht
      rw [eval_dehomogenizeY] at ht'
      have hw : (fun i : Fin 2 ↦ if i = 0 then t else 1) ≠ 0 := by
        intro h0
        exact one_ne_zero (congrFun h0 1)
      exact hG_eval _ hw ht'
    have hcoeff : (dehomogenizeY G).coeff dg ≠ 0 := by
      have hcd := coeff_dehomogenizeY_of_isHomogeneous hG (Nat.zero_le dg)
      rw [Nat.sub_zero] at hcd
      rw [hcd]
      have hG10 : eval ![1, 0] G = G.coeff (binaryMonom dg 0) := by
        conv_lhs => rw [eq_sum_binNormCoeff hG]
        simp only [eval_sum, eval_mul, eval_C, eval_pow, eval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_pow, mul_one]
        rw [Finset.sum_eq_single 0]
        · simp [binNormCoeff_def]
        · intro a _ ha0
          simp [zero_pow ha0]
        · intro h0
          exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ dg)) h0
      rwa [← hG10]
    have hdeg_ge : dg ≤ (dehomogenizeY G).natDegree := Polynomial.le_natDegree_of_ne_zero hcoeff
    have hdeg_le : (dehomogenizeY G).natDegree ≤ dg := natDegree_dehomogenizeY_le hG
    rw [hq_roots, Multiset.card_zero]
    omega
  have hprod_hom : (∏ i : Fin k, linearForm (v i)).IsHomogeneous k := by
    simpa using IsHomogeneous.prod Finset.univ (fun i : Fin k ↦ linearForm (v i)) (fun _ ↦ 1)
      fun _ _ ↦ isHomogeneous_linearForm _
  have hprod_ne : (∏ i : Fin k, linearForm (v i)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [ne_eq, linearForm_eq_zero_iff]
    exact hv i
  rw [realFactorCount_mul hprod_hom hG hprod_ne hG_ne,
    realFactorCount_prod_linearForm v hv, hG_count, add_zero]

/-- Negation preserves `realFactorCount`. -/
@[simp]
theorem realFactorCount_neg (F : MvPolynomial (Fin 2) ℝ) :
    realFactorCount (-F) = realFactorCount F := by
  by_cases h0 : F = 0
  · simp [h0]
  · have hneg0 : -F ≠ 0 := neg_ne_zero.mpr h0
    have hdeg : (-F).totalDegree = F.totalDegree := by
      simp [totalDegree, support_neg]
    rw [realFactorCount_def, ite_eq_right_iff.mpr (fun he ↦ absurd he hneg0),
      realFactorCount_def, ite_eq_right_iff.mpr (fun he ↦ absurd he h0),
      hdeg, dehomogenizeY_def, map_neg, ← dehomogenizeY_def, Polynomial.natDegree_neg,
      Polynomial.roots_neg]

private lemma linearSubst_linearForm (M : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ) :
    linearSubst M (linearForm u) = linearForm (Mᵀ *ᵥ u) := by
  simp only [linearForm_def, Fin.sum_univ_two, map_add, map_mul, algHom_C,
    MvPolynomial.algebraMap_eq, linearSubst_X, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  ring

/-- `GL₂(ℝ)` invariance of `realFactorCount` for homogeneous binary forms via
`MvPolynomial.linearSubst`. -/
theorem realFactorCount_linearSubst {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det ≠ 0) {deg : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous deg) :
    realFactorCount (linearSubst M F) = realFactorCount F := by
  by_cases hne : F = 0
  · simp [hne]
  obtain ⟨k, v, G, dg, hk, hv, hG, hG_eval, hfac⟩ :=
    exists_factorization_realFactorCount hF hne
  have hdetT : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  let v' : Fin k → (Fin 2 → ℝ) := fun i ↦ Mᵀ *ᵥ v i
  have hv' : ∀ i, v' i ≠ 0 := fun i h0 ↦
    hv i (Matrix.eq_zero_of_mulVec_eq_zero hdetT h0)
  have hG'_eval : ∀ w : Fin 2 → ℝ, w ≠ 0 → eval w (linearSubst M G) ≠ 0 := by
    intro w hw
    rw [eval_linearSubst]
    exact hG_eval (M *ᵥ w) fun h0 ↦ hw (Matrix.eq_zero_of_mulVec_eq_zero hdet h0)
  have hfac' : linearSubst M F =
      (∏ i : Fin k, linearForm (v' i)) * linearSubst M G := by
    conv_lhs => rw [hfac]
    rw [map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact linearSubst_linearForm M (v i)
  rw [hfac', ← hk]
  exact realFactorCount_eq_of_factorization hv' (hG.linearSubst M) hG'_eval

/-- For any nonzero homogeneous binary form `F` of degree `d`, `\tau(F) \le d`. -/
theorem realFactorCount_le_totalDegree {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hne : F ≠ 0) : realFactorCount F ≤ d := by
  rw [realFactorCount_eq_of_isHomogeneous hF hne]
  have hr : (dehomogenizeY F).roots.card ≤ (dehomogenizeY F).natDegree := Polynomial.card_roots' _
  have hd : (dehomogenizeY F).natDegree ≤ d := natDegree_dehomogenizeY_le hF
  omega

/-! ### 2. Projective Rolle's Inequality -/

/-- The projective directional derivative `-t \partial_X F + \partial_Y F`, which annihilates
`(X + t Y)^d`. -/
noncomputable def dirDerivX (t : ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  C (-t) * pderiv 0 F + pderiv 1 F

/-- Definitional unfolding of `dirDerivX`. -/
theorem dirDerivX_def (t : ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    dirDerivX t F = C (-t) * pderiv 0 F + pderiv 1 F := (rfl)

@[simp]
theorem dirDerivX_zero (t : ℝ) : dirDerivX t 0 = 0 := by
  simp [dirDerivX_def]

@[simp]
theorem dirDerivX_C (t r : ℝ) : dirDerivX t (C r) = 0 := by
  simp [dirDerivX_def]

@[simp]
theorem dirDerivX_add (t : ℝ) (P Q : MvPolynomial (Fin 2) ℝ) :
    dirDerivX t (P + Q) = dirDerivX t P + dirDerivX t Q := by
  simp only [dirDerivX_def, map_add, mul_add]
  ring

@[simp]
theorem dirDerivX_neg (t : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    dirDerivX t (-P) = -dirDerivX t P := by
  simp only [dirDerivX_def, map_neg, mul_neg]
  ring

@[simp]
theorem dirDerivX_sub (t : ℝ) (P Q : MvPolynomial (Fin 2) ℝ) :
    dirDerivX t (P - Q) = dirDerivX t P - dirDerivX t Q := by
  simp only [dirDerivX_def, map_sub, mul_sub]
  ring

@[simp]
theorem dirDerivX_C_mul (t r : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    dirDerivX t (C r * P) = C r * dirDerivX t P := by
  simp only [dirDerivX_def, pderiv_C_mul]
  ring

@[simp]
theorem dirDerivX_sum {ι : Type*} (s : Finset ι) (t : ℝ) (f : ι → MvPolynomial (Fin 2) ℝ) :
    dirDerivX t (∑ i ∈ s, f i) = ∑ i ∈ s, dirDerivX t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Action of `dirDerivX t` on `L_x = X + x Y` yields the constant `x - t`. -/
@[simp]
theorem dirDerivX_affineLinearForm (t x : ℝ) :
    dirDerivX t (affineLinearForm x) = C (x - t) := by
  rw [dirDerivX_def, affineLinearForm_eq, map_add, map_add, pderiv_X_self, pderiv_C_mul,
    pderiv_C_mul, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), pderiv_X_self]
  simp only [mul_zero, add_zero, zero_add, mul_one, ← map_add]
  congr 1
  ring

/-- Power rule for `dirDerivX t`. -/
theorem dirDerivX_pow (t : ℝ) (L : MvPolynomial (Fin 2) ℝ) (n : ℕ) :
    dirDerivX t (L ^ n) = C (n : ℝ) * L ^ (n - 1) * dirDerivX t L := by
  simp only [dirDerivX_def, pderiv_pow, map_natCast]
  ring

/-- Action of `dirDerivX t` on `(X + x Y)^{d + 1}`. -/
theorem dirDerivX_affineLinearForm_pow (t x : ℝ) (d : ℕ) :
    dirDerivX t (affineLinearForm x ^ (d + 1)) =
      C ((d + 1 : ℕ) : ℝ) * C (x - t) * affineLinearForm x ^ d := by
  rw [dirDerivX_pow, Nat.add_sub_cancel, dirDerivX_affineLinearForm]
  ring

/-- `dirDerivX t` lowers degree of homogeneity by `1`. -/
theorem isHomogeneous_dirDerivX {d : ℕ} {t : ℝ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous (d + 1)) : (dirDerivX t F).IsHomogeneous d :=
  (hF.pderiv.C_mul (-t)).add hF.pderiv

/-- Dehomogenization intertwines `\partial_X` on `ℝ[X, Y]` with the univariate polynomial
derivative on `ℝ[x]`. -/
theorem dehomogenizeY_pderiv_zero (G : MvPolynomial (Fin 2) ℝ) :
    dehomogenizeY (pderiv 0 G) = (dehomogenizeY G).derivative := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP =>
    fin_cases i
    · simp [hP, mul_comm]
    · simp [pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), hP]

/-- **Projective Rolle's inequality**: for homogeneous `F` of degree `d + 1` with
`dirDerivX t F ≠ 0`, `\tau(F) \le \tau((-t \partial_X + \partial_Y) F) + 1`. -/
theorem realFactorCount_le_dirDerivX_succ {d : ℕ} {t : ℝ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous (d + 1)) (hDF : dirDerivX t F ≠ 0) :
    realFactorCount F ≤ realFactorCount (dirDerivX t F) + 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then t else 1) else (if j = 0 then -1 else 0)
  let Minv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else t)
  let G : MvPolynomial (Fin 2) ℝ := linearSubst M F
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [M]
  have hG_hom : G.IsHomogeneous (d + 1) := hF.linearSubst M
  have hpderiv_eq : pderiv 0 G = -(linearSubst M (dirDerivX t F)) := by
    dsimp [G]
    rw [pderiv_linearSubst, dirDerivX_def, map_add, map_mul, algHom_C, MvPolynomial.algebraMap_eq,
      Fin.sum_univ_two]
    simp [M]
    ring
  have hpderiv_ne : pderiv 0 G ≠ 0 := by
    rw [hpderiv_eq, neg_ne_zero]
    intro h0
    have hmul : M * Minv = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
    have hinv := congrArg (linearSubst Minv) h0
    rw [← linearSubst_mul_apply, hmul, linearSubst_one, AlgHom.id_apply, map_zero] at hinv
    exact hDF hinv
  have hG_ne : G ≠ 0 := by
    intro h0
    apply hpderiv_ne
    simp [h0]
  have hpderiv_hom : (pderiv 0 G).IsHomogeneous d := hG_hom.pderiv
  have hq_ne : dehomogenizeY G ≠ 0 := dehomogenizeY_ne_zero_of_isHomogeneous hG_hom hG_ne
  have hq'_ne : (dehomogenizeY G).derivative ≠ 0 := by
    rw [← dehomogenizeY_pderiv_zero]
    exact dehomogenizeY_ne_zero_of_isHomogeneous hpderiv_hom hpderiv_ne
  have hq_pos : 1 ≤ (dehomogenizeY G).natDegree :=
    Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero (Polynomial.derivative_ne_zero.mp hq'_ne))
  have hq_le : (dehomogenizeY G).natDegree ≤ d + 1 := natDegree_dehomogenizeY_le hG_hom
  have hcount_G : realFactorCount G ≤ realFactorCount (pderiv 0 G) + 1 := by
    rw [realFactorCount_eq_of_isHomogeneous hG_hom hG_ne,
      realFactorCount_eq_of_isHomogeneous hpderiv_hom hpderiv_ne,
      dehomogenizeY_pderiv_zero, Polynomial.natDegree_derivative]
    have hrolle := Polynomial.card_roots_le_derivative (dehomogenizeY G)
    omega
  have hGF : realFactorCount G = realFactorCount F := realFactorCount_linearSubst hdet hF
  have hpGDF : realFactorCount (pderiv 0 G) = realFactorCount (dirDerivX t F) := by
    rw [hpderiv_eq, realFactorCount_neg]
    exact realFactorCount_linearSubst hdet (isHomogeneous_dirDerivX hF)
  omega

end Papers.arxiv_2608_28274
