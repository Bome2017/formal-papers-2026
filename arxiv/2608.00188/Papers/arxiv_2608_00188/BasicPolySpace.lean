module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ben Taher, K. Schmüdgen, E. H.
   Zerouali, "The Quaternionic Moment Problem", arXiv:2608.00188,
   https://arxiv.org/abs/2608.00188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00188.QuatPrelims
public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Order.Interval.Set.Infinite

/-!
# The Basic Quaternionic Polynomial Space `\mathbb{H}^0[q^*, q]`

Formalizes Section 4.1 (part 1) of *The Quaternionic Moment Problem* (`arXiv:2608.00188`,
lines 635–870): `\mathbb{H}^0[q^*, q]`, generator commutation
(`\ref{qmqngenerators}`), the repaired unit-sphere vanishing lemma, and
the canonical left `ℍ`-module basis `\mathcal{B}` indexed by `\mathcal{N}`. Formalized under
standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2608_00188.basicMonomial`, `basicPolySpace`: basic monomials and space
  `\mathbb{H}^0[q^*, q]` (`\label{defih0}`, `\ref{qmqngenerators}`).
- `Papers.arxiv_2608_00188.unitSphere_trig_poly_eq_zero`: repaired vanishing lemma on `𝕊`
  (`\label{fqzerolemma}`; for `p = 0` only `b₀ := ∑_σ a_{0σ} σ = 0` is determined, e.g.
  `1·1 + i·i = 0`, which suffices for `\label{propcanonicalrep}`).
- `Papers.arxiv_2608_00188.CanonicalIdx`, `canonicalBasisFun`, `canonicalEval`,
  `existsUnique_canonicalRep`, `canonicalBasis`: canonical index set `\mathcal{N}` and left
  `ℍ`-module basis `\mathcal{B}`.
-/

public noncomputable section

open scoped Quaternion

namespace Papers.arxiv_2608_00188

/-! ### Basic monomials and the space `\mathbb{H}^0[q^*, q]` -/

section BasicPolySpace

/-- The basic quaternionic monomial `q ↦ (star q)^k * q^l` in `C(ℍ, ℍ)`. -/
def basicMonomial (k l : ℕ) : C(ℍ, ℍ) where
  toFun q := (star q) ^ k * q ^ l
  continuous_toFun := (continuous_star.pow k).mul (continuous_id.pow l)

lemma basicMonomial_def (k l : ℕ) : basicMonomial k l =
    ⟨fun q ↦ (star q) ^ k * q ^ l, (continuous_star.pow k).mul (continuous_id.pow l)⟩ := by rfl

@[simp, grind =] theorem basicMonomial_apply (k l : ℕ) (q : ℍ) :
    basicMonomial k l q = (star q) ^ k * q ^ l := by rfl

@[simp] theorem basicMonomial_zero_zero : basicMonomial 0 0 = 1 :=
  ContinuousMap.ext fun q ↦ by simp

@[simp] theorem star_basicMonomial (k l : ℕ) : star (basicMonomial k l) = basicMonomial l k :=
  ContinuousMap.ext fun q ↦ by simp [star_mul, star_pow]

/-- Monomial generator multiplication identity (`\ref{qmqngenerators}`):
`((q^*)^k q^l) ((q^*)^m q^n) = (q^*)^{k+m} q^{l+n}`. -/
theorem basicMonomial_mul_eq (k l m n : ℕ) :
    basicMonomial k l * basicMonomial m n = basicMonomial (k + m) (l + n) := by
  refine ContinuousMap.ext fun q ↦ ?_
  have hcomm : q ^ l * (star q) ^ m = (star q) ^ m * q ^ l :=
    (show Commute q (star q) from (star_mul_self_eq_self_mul_star q).1.symm).pow_pow l m
  simp only [ContinuousMap.mul_apply, basicMonomial_apply, pow_add]
  rw [mul_assoc, ← mul_assoc (q ^ l), hcomm, mul_assoc ((star q) ^ m), ← mul_assoc]

/-- Commutativity of basic monomial generators (`\ref{qmqngenerators}`). -/
theorem basicMonomial_mul_comm (k l m n : ℕ) :
    basicMonomial k l * basicMonomial m n = basicMonomial m n * basicMonomial k l := by
  rw [basicMonomial_mul_eq, basicMonomial_mul_eq, add_comm k m, add_comm l n]

private lemma smul_eq_const_mul (a : ℍ) (f : C(ℍ, ℍ)) : a • f = ContinuousMap.const ℍ a * f :=
  ContinuousMap.ext fun _ ↦ rfl

/-- The basic quaternionic polynomial space `\mathbb{H}^0[q^*, q]`,
defined as the two-sided `ℍ`-linear span of `{(q^*)^k q^l : k, l ∈ ℕ₀}`. -/
def basicPolySpace : Submodule ℝ C(ℍ, ℍ) :=
  twoSidedHSpan (Set.range (fun p : ℕ × ℕ ↦ basicMonomial p.1 p.2))

lemma basicPolySpace_def : basicPolySpace =
    twoSidedHSpan (Set.range (fun p : ℕ × ℕ ↦ basicMonomial p.1 p.2)) := by rfl

theorem basicMonomial_mem_basicPolySpace (k l : ℕ) : basicMonomial k l ∈ basicPolySpace :=
  subset_twoSidedHSpan _ ⟨(k, l), rfl⟩

theorem one_mem_basicPolySpace : (1 : C(ℍ, ℍ)) ∈ basicPolySpace := by
  rw [← basicMonomial_zero_zero]; exact basicMonomial_mem_basicPolySpace 0 0

theorem isTwoSidedHSubspace_basicPolySpace : IsTwoSidedHSubspace basicPolySpace :=
  isTwoSidedHSubspace_twoSidedHSpan _

theorem isStarInvariant_basicPolySpace : IsStarInvariant basicPolySpace := by
  rw [isStarInvariant_iff]; intro f hf; rw [basicPolySpace_def, twoSidedHSpan_def] at hf
  induction hf using Submodule.span_induction with
  | mem _ hy =>
    rcases hy with ⟨a, b, _, ⟨⟨k, l⟩, rfl⟩, rfl⟩
    rw [show star (ContinuousMap.const ℍ a * basicMonomial k l * ContinuousMap.const ℍ b) =
        ContinuousMap.const ℍ (star b) * basicMonomial l k * ContinuousMap.const ℍ (star a) from
      ContinuousMap.ext fun q ↦ by simp [star_mul, mul_assoc]]
    exact isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem (star b) (star a)
      (basicMonomial_mem_basicPolySpace l k)
  | zero => simp
  | add _ _ _ _ ihx ihy => rw [star_add]; exact basicPolySpace.add_mem ihx ihy
  | smul r x _ ihx =>
    rw [show star (r • x) = r • star x from ContinuousMap.ext fun q ↦ by simp]
    exact basicPolySpace.smul_mem r ihx

theorem mem_basicPolySpace_iff {f : C(ℍ, ℍ)} :
    f ∈ basicPolySpace ↔ ∃ (m : ℕ) (a b : Fin m → ℍ) (k l : Fin m → ℕ),
      f = ∑ i, ContinuousMap.const ℍ (a i) * basicMonomial (k i) (l i) *
        ContinuousMap.const ℍ (b i) := by
  rw [basicPolySpace_def, mem_twoSidedHSpan_iff]
  refine ⟨?_, fun ⟨m, a, b, k, l, h⟩ ↦
    ⟨m, a, b, fun i ↦ basicMonomial (k i) (l i), fun i ↦ ⟨(k i, l i), rfl⟩, h⟩⟩
  rintro ⟨m, a, b, g, hg, rfl⟩; choose p hp using fun i ↦ hg i
  exact ⟨m, a, b, fun i ↦ (p i).1, fun i ↦ (p i).2,
    Finset.sum_congr rfl fun i _ ↦ by rw [← hp i]⟩

end BasicPolySpace

/-! ### Vanishing of trigonometric polynomials on the unit sphere -/

section UnitSphereTrigPoly

private lemma poly_basis_coeffs_eq_zero {p : ℕ → Polynomial ℝ}
    (hdeg : ∀ k, (p k).natDegree = k) (hne : ∀ k, p k ≠ 0) (m : ℕ) (c : ℕ → ℝ)
    (hsum : ∑ k ∈ Finset.range m, c k • p k = 0) : ∀ k < m, c k = 0 := by
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    rw [Finset.sum_range_succ] at hsum
    have hcoeff := congrArg (fun f : Polynomial ℝ ↦ f.coeff m) hsum
    have hlt : (∑ k ∈ Finset.range m, c k • p k).coeff m = 0 := by
      change Polynomial.lcoeff ℝ m (∑ k ∈ Finset.range m, c k • p k) = 0; rw [map_sum]
      exact Finset.sum_eq_zero fun k hk ↦ by
        simp only [Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg k).symm ▸ Finset.mem_range.mp hk),
          mul_zero]
    have hlead : (p m).coeff m = (p m).leadingCoeff :=
      (congrArg (p m).coeff (hdeg m).symm).trans Polynomial.coeff_natDegree
    rw [Polynomial.coeff_add, hlt, zero_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hlead,
      Polynomial.coeff_zero, mul_eq_zero] at hcoeff
    have hcm : c m = 0 := hcoeff.resolve_right (Polynomial.leadingCoeff_ne_zero.mpr (hne m))
    rw [hcm, zero_smul, add_zero] at hsum
    intro k hk; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hltm | rfl
    · exact ih hsum k hltm
    · exact hcm

private lemma poly_eq_zero_of_eq_zero_on_Ioo (P : Polynomial ℝ)
    (h : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, P.eval x = 0) : P = 0 :=
  Polynomial.eq_zero_of_infinite_isRoot P
    ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun x hx ↦ h x hx)

private lemma cos_sum_eq_zero_imp {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ)
    (hc : ∀ θ : ℝ, c₀ + ∑ k : Fin n, c k * Real.cos (((k.1 + 1 : ℕ) : ℝ) * θ) = 0) :
    c₀ = 0 ∧ ∀ k : Fin n, c k = 0 := by
  let coeff : ℕ → ℝ | 0 => c₀ | k + 1 => if h : k < n then c ⟨k, h⟩ else 0
  let P : Polynomial ℝ :=
    ∑ m ∈ Finset.range (n + 1), coeff m • Polynomial.Chebyshev.T ℝ (m : ℤ)
  have hP : P = 0 := poly_eq_zero_of_eq_zero_on_Ioo P fun x hx ↦ by
    have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1.le hx.2.le
    have hT (m : ℕ) : (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x =
        Real.cos ((m : ℝ) * Real.arccos x) := by
      nth_rw 1 [← hcos]; rw [Polynomial.Chebyshev.T_real_cos]; norm_cast
    have hev : P.eval x = ∑ m ∈ Finset.range (n + 1),
        (coeff m • Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x := by
      change Polynomial.evalRingHom x P = _; dsimp only [P]; rw [map_sum]; rfl
    rw [hev, Finset.sum_range_succ', add_comm]
    simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, hT,
      Nat.cast_zero, coeff]
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      (if h : k < n then c ⟨k, h⟩ else 0) * Real.cos (((k + 1 : ℕ) : ℝ) * Real.arccos x))]
    simpa [Fin.isLt] using hc (Real.arccos x)
  have h0 := poly_basis_coeffs_eq_zero (p := fun m ↦ Polynomial.Chebyshev.T ℝ (m : ℤ))
    (fun k ↦ by simp [Polynomial.Chebyshev.natDegree_T])
    (fun k ↦ Polynomial.Chebyshev.T_ne_zero (R := ℝ) (k : ℤ)) (n + 1) coeff hP
  exact ⟨h0 0 (Nat.zero_lt_succ n), fun k ↦ by simpa [coeff] using h0 (k.1 + 1) (by omega)⟩

private lemma sin_sum_eq_zero_imp {n : ℕ} (d : Fin n → ℝ)
    (hd : ∀ θ : ℝ, ∑ k : Fin n, d k * Real.sin (((k.1 + 1 : ℕ) : ℝ) * θ) = 0) :
    ∀ k : Fin n, d k = 0 := by
  let coeff : ℕ → ℝ := fun k ↦ if h : k < n then d ⟨k, h⟩ else 0
  let P : Polynomial ℝ := ∑ m ∈ Finset.range n, coeff m • Polynomial.Chebyshev.U ℝ (m : ℤ)
  have hP : P = 0 := poly_eq_zero_of_eq_zero_on_Ioo P fun x hx ↦ by
    have hsin : Real.sin (Real.arccos x) ≠ 0 := by
      rw [Real.sin_arccos]; exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2]))
    refine mul_right_cancel₀ hsin ?_
    have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1.le hx.2.le
    have hU (m : ℕ) : (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x * Real.sin (Real.arccos x) =
        Real.sin (((m + 1 : ℕ) : ℝ) * Real.arccos x) := by
      nth_rw 1 [← hcos]; rw [Polynomial.Chebyshev.U_real_cos]; push_cast; rfl
    have hev : P.eval x =
        ∑ m ∈ Finset.range n, (coeff m • Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x := by
      change Polynomial.evalRingHom x P = _; dsimp only [P]; rw [map_sum]; rfl
    rw [zero_mul, hev, Finset.sum_mul]
    simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc, hU]
    rw [← Fin.sum_univ_eq_sum_range]; simpa [coeff] using hd (Real.arccos x)
  have h0 := poly_basis_coeffs_eq_zero (p := fun m ↦ Polynomial.Chebyshev.U ℝ (m : ℤ))
    (fun k ↦ Polynomial.Chebyshev.natDegree_U_natCast ℝ k)
    (fun k ↦ Polynomial.Chebyshev.U_ne_zero (R := ℝ) (k : ℤ) (by omega)) n coeff hP
  exact fun k ↦ by simpa [coeff] using h0 k.1 k.2

private def sphereCurve (t : Fin 3) (θ : ℝ) : ℍ := (Real.cos θ : ℍ) + Real.sin θ • imagUnit t

private lemma norm_sphereCurve (t : Fin 3) (θ : ℝ) : ‖sphereCurve t θ‖ = 1 := by
  have hsq : Quaternion.normSq (sphereCurve t θ) = 1 := by
    fin_cases t <;> simp [sphereCurve, Quaternion.normSq_def']
  nlinarith [norm_nonneg (sphereCurve t θ),
    show ‖sphereCurve t θ‖ ^ 2 = 1 by rw [sq, ← Quaternion.normSq_eq_norm_mul_self, hsq]]

private lemma star_sphereCurve (t : Fin 3) (θ : ℝ) :
    star (sphereCurve t θ) = sphereCurve t (-θ) := by
  have hstar : star (imagUnit t) = -imagUnit t := by fin_cases t <;> simp
  simp [sphereCurve, hstar, Real.cos_neg, Real.sin_neg]

private lemma sphereCurve_mul (t : Fin 3) (θ φ : ℝ) :
    sphereCurve t θ * sphereCurve t φ = sphereCurve t (θ + φ) := by
  (fin_cases t <;> ext <;> simp [sphereCurve, Real.cos_add, Real.sin_add]); all_goals ring

private lemma sphereCurve_pow (t : Fin 3) (θ : ℝ) (m : ℕ) :
    sphereCurve t θ ^ m = sphereCurve t ((m : ℝ) * θ) := by
  induction m with
  | zero => simp [sphereCurve]
  | succ m ihm => rw [pow_succ, ihm, sphereCurve_mul]; push_cast; ring_nf

private lemma sphereCurve_pow_add_star (t : Fin 3) (θ : ℝ) (m : ℕ) :
    sphereCurve t θ ^ m + star (sphereCurve t θ) ^ m =
      (2 * Real.cos ((m : ℝ) * θ)) • (1 : ℍ) := by
  rw [star_sphereCurve, sphereCurve_pow, sphereCurve_pow]
  (fin_cases t <;> ext <;> simp [sphereCurve, Real.cos_neg, Real.sin_neg]); all_goals ring

private lemma sphereCurve_pow_sub_star (t : Fin 3) (θ : ℝ) (m : ℕ) :
    sphereCurve t θ ^ m - star (sphereCurve t θ) ^ m =
      (2 * Real.sin ((m : ℝ) * θ)) • imagUnit t := by
  rw [star_sphereCurve, sphereCurve_pow, sphereCurve_pow]
  (fin_cases t <;> ext <;> simp [sphereCurve, Real.cos_neg, Real.sin_neg]); all_goals ring

private lemma quat_linear_units_eq_zero (A : Fin 4 → ℍ)
    (hL : ∑ s : Fin 4, A s * sigUnit s = 0)
    (hτ : ∀ t : Fin 3, ∑ s : Fin 4, A s * imagUnit t * sigUnit s = 0) :
    ∀ s : Fin 4, A s = 0 := by
  have hpair (t : Fin 3) : A 0 + A ⟨t.1 + 1, by omega⟩ * imagUnit t = 0 := by
    have hdiff : ∑ s : Fin 4, A s * (sigUnit s - imagUnit t * sigUnit s * imagUnit t) = 0 := by
      calc ∑ s : Fin 4, A s * (sigUnit s - imagUnit t * sigUnit s * imagUnit t)
          = ∑ s : Fin 4, A s * sigUnit s -
              (∑ s : Fin 4, A s * imagUnit t * sigUnit s) * imagUnit t := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun s _ ↦ by simp only [mul_sub, mul_assoc]
        _ = 0 := by rw [hL, hτ t, zero_mul, sub_zero]
    have h2 : (2 : ℝ) • (A 0 + A ⟨t.1 + 1, by omega⟩ * imagUnit t) = 0 := by
      rw [← hdiff]; fin_cases t <;> simp [Fin.sum_univ_four, two_smul, mul_assoc, mul_add]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hA0 : A 0 = 0 := by
    have hI := eq_neg_of_add_eq_zero_right (hpair 0); rw [imagUnit_zero] at hI
    have hJ := eq_neg_of_add_eq_zero_right (hpair 1); rw [imagUnit_one] at hJ
    have hK := eq_neg_of_add_eq_zero_right (hpair 2); rw [imagUnit_two] at hK
    simp only [Fin.sum_univ_four, sigUnit_zero, sigUnit_one, sigUnit_two, sigUnit_three,
      mul_one] at hL
    rw [show (⟨(0 : Fin 3).1 + 1, by omega⟩ : Fin 4) = 1 from rfl] at hI
    rw [show (⟨(1 : Fin 3).1 + 1, by omega⟩ : Fin 4) = 2 from rfl] at hJ
    rw [show (⟨(2 : Fin 3).1 + 1, by omega⟩ : Fin 4) = 3 from rfl] at hK
    rw [hI, hJ, hK] at hL
    exact (smul_eq_zero.mp (show (-2 : ℝ) • A 0 = 0 by
      rw [← hL, neg_smul, two_smul]; abel)).resolve_left (by norm_num)
  have hAt (t : Fin 3) : A ⟨t.1 + 1, by omega⟩ = 0 := by
    have ht := hpair t; rw [hA0, zero_add] at ht
    have hm := congrArg (· * imagUnit t) ht
    rwa [mul_assoc, imagUnit_sq, mul_neg, mul_one, zero_mul, neg_eq_zero] at hm
  intro s; rcases s with ⟨_ | k, hk⟩
  · exact hA0
  · exact hAt ⟨k, by omega⟩

private lemma quat_eq_zero_of_coords_map {q : ℍ} (h : ∀ f : ℍ →ₗ[ℝ] ℝ, f q = 0) : q = 0 := by
  ext <;> first | exact h (QuaternionAlgebra.reₗ _ _ _) | exact h (QuaternionAlgebra.imIₗ _ _ _) |
    exact h (QuaternionAlgebra.imJₗ _ _ _) | exact h (QuaternionAlgebra.imKₗ _ _ _)

/-- Repaired Lemma `\label{fqzerolemma}`: if a quaternionic trigonometric polynomial
`b₀ + ∑_{p=1}^n ∑_{σ ∈ Σ} a_{pσ} q^p σ` vanishes on the unit sphere `𝕊 = {q ∈ ℍ : ‖q‖ = 1}`,
then `b₀ = 0` and `a_{pσ} = 0` for all `p ≥ 1` and `σ ∈ Σ`. -/
theorem unitSphere_trig_poly_eq_zero {n : ℕ} (b₀ : ℍ) (a : Fin n → Fin 4 → ℍ)
    (hf : ∀ q : ℍ, ‖q‖ = 1 →
      b₀ + ∑ p : Fin n, ∑ s : Fin 4, a p s * q ^ (p.1 + 1) * sigUnit s = 0) :
    b₀ = 0 ∧ ∀ (p : Fin n) (s : Fin 4), a p s = 0 := by
  let L (p : Fin n) : ℍ := ∑ s : Fin 4, a p s * sigUnit s
  have hcos_sum (θ : ℝ) : b₀ + ∑ p : Fin n, Real.cos (((p.1 + 1 : ℕ) : ℝ) * θ) • L p = 0 := by
    have havg := congrArg ((1 / 2 : ℝ) • ·) (congrArg₂ (· + ·)
      (hf (sphereCurve 0 θ) (norm_sphereCurve 0 θ))
      (hf (star (sphereCurve 0 θ)) (by rw [Quaternion.norm_star]; exact norm_sphereCurve 0 θ)))
    have hterm (p : Fin n) : ∑ s : Fin 4, a p s * sphereCurve 0 θ ^ (p.1 + 1) * sigUnit s +
          ∑ s : Fin 4, a p s * star (sphereCurve 0 θ) ^ (p.1 + 1) * sigUnit s =
        (2 * Real.cos (((p.1 + 1 : ℕ) : ℝ) * θ)) • L p := by
      rw [← Finset.sum_add_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [← add_mul, ← mul_add, sphereCurve_pow_add_star, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, mul_one]
    rw [add_add_add_comm, ← two_smul ℝ b₀, ← Finset.sum_add_distrib] at havg
    simp_rw [hterm, add_zero, smul_add, smul_smul, Finset.smul_sum, smul_zero] at havg
    norm_num at havg; simpa [smul_smul, mul_assoc] using havg
  have hcos_comp (f : ℍ →ₗ[ℝ] ℝ) : f b₀ = 0 ∧ ∀ p : Fin n, f (L p) = 0 :=
    cos_sum_eq_zero_imp (f b₀) (fun p ↦ f (L p)) fun θ ↦ by
      simpa [map_add, map_sum, map_smul, map_zero, smul_eq_mul, mul_comm] using
        congrArg f (hcos_sum θ)
  have hsin_sum (t : Fin 3) (θ : ℝ) : ∑ p : Fin n,
      Real.sin (((p.1 + 1 : ℕ) : ℝ) * θ) •
        (∑ s : Fin 4, a p s * imagUnit t * sigUnit s) = 0 := by
    have hdiff := congrArg ((1 / 2 : ℝ) • ·) (congrArg₂ (· - ·)
      (hf (sphereCurve t θ) (norm_sphereCurve t θ))
      (hf (star (sphereCurve t θ)) (by rw [Quaternion.norm_star]; exact norm_sphereCurve t θ)))
    have hterm (p : Fin n) : ∑ s : Fin 4, a p s * sphereCurve t θ ^ (p.1 + 1) * sigUnit s -
          ∑ s : Fin 4, a p s * star (sphereCurve t θ) ^ (p.1 + 1) * sigUnit s =
        (2 * Real.sin (((p.1 + 1 : ℕ) : ℝ) * θ)) •
          (∑ s : Fin 4, a p s * imagUnit t * sigUnit s) := by
      rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [← sub_mul, ← mul_sub, sphereCurve_pow_sub_star, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc]
    rw [add_sub_add_comm, sub_self, zero_add, ← Finset.sum_sub_distrib] at hdiff
    simp_rw [hterm, sub_zero, Finset.smul_sum, smul_zero] at hdiff
    simpa [smul_smul, mul_assoc, ← Finset.smul_sum, ← mul_assoc] using hdiff
  have hsin_comp (t : Fin 3) (f : ℍ →ₗ[ℝ] ℝ) (p : Fin n) :
      f (∑ s : Fin 4, a p s * imagUnit t * sigUnit s) = 0 :=
    sin_sum_eq_zero_imp (fun k ↦ f (∑ s : Fin 4, a k s * imagUnit t * sigUnit s)) (fun θ ↦ by
      simpa [map_sum, map_smul, map_zero, smul_eq_mul, mul_comm] using
        congrArg f (hsin_sum t θ)) p
  refine ⟨quat_eq_zero_of_coords_map (fun f ↦ (hcos_comp f).1), fun p ↦
    quat_linear_units_eq_zero (a p) (quat_eq_zero_of_coords_map fun f ↦ (hcos_comp f).2 p)
      (fun t ↦ quat_eq_zero_of_coords_map fun f ↦ hsin_comp t f p)⟩

/-- Explicit degree-`0` variant of `unitSphere_trig_poly_eq_zero`. -/
theorem unitSphere_trig_poly_eq_zero_of_degZero {n : ℕ} (a₀ : Fin 4 → ℍ)
    (a : Fin n → Fin 4 → ℍ)
    (hf : ∀ q : ℍ, ‖q‖ = 1 →
      ∑ s : Fin 4, a₀ s * q ^ 0 * sigUnit s +
        ∑ p : Fin n, ∑ s : Fin 4, a p s * q ^ (p.1 + 1) * sigUnit s = 0) :
    (∑ s : Fin 4, a₀ s * sigUnit s = 0) ∧ ∀ (p : Fin n) (s : Fin 4), a p s = 0 :=
  unitSphere_trig_poly_eq_zero (∑ s : Fin 4, a₀ s * sigUnit s) a fun q hq ↦ by
    simpa [pow_zero, mul_one] using hf q hq

/-- Repaired `\label{fqzerolemma}` for sums indexed by `p ∈ Finset.range (n + 1)`. -/
theorem unitSphere_trig_poly_sum_eq_zero (n : ℕ) (a : ℕ → Fin 4 → ℍ)
    (hf : ∀ q : ℍ, ‖q‖ = 1 →
      ∑ p ∈ Finset.range (n + 1), ∑ s : Fin 4, a p s * q ^ p * sigUnit s = 0) :
    (∑ s : Fin 4, a 0 s * sigUnit s = 0) ∧
      ∀ p : ℕ, 1 ≤ p → p ≤ n → ∀ s : Fin 4, a p s = 0 := by
  have hres := unitSphere_trig_poly_eq_zero_of_degZero (a 0) (fun p : Fin n ↦ a (p.1 + 1))
    fun q hq ↦ by
      have h := hf q hq
      rw [Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦ ∑ s : Fin 4, a (k + 1) s * q ^ (k + 1) * sigUnit s)] at h
      simpa [add_comm] using h
  refine ⟨hres.1, fun p hp1 hpn s ↦ ?_⟩
  have hlt : p - 1 < n := by omega
  simpa [show (⟨p - 1, hlt⟩ : Fin n).1 + 1 = p by dsimp only; omega] using hres.2 ⟨p - 1, hlt⟩ s

end UnitSphereTrigPoly

/-! ### Canonical index set `\mathcal{N}` and basis theorem -/

section CanonicalRepresentation

/-- Predicate characterizing triples `(k, n, s) ∈ \mathcal{N}` (`L692–694`):
either `k < n`, or `k = n` and `s = 0` (`sigUnit 0 = 1`). -/
def IsCanonicalTriple (k n : ℕ) (s : Fin 4) : Prop := k < n ∨ (k = n ∧ s = 0)

lemma isCanonicalTriple_def (k n : ℕ) (s : Fin 4) :
    IsCanonicalTriple k n s = (k < n ∨ (k = n ∧ s = 0)) := by rfl

@[simp, grind =] theorem isCanonicalTriple_iff {k n : ℕ} {s : Fin 4} :
    IsCanonicalTriple k n s ↔ k < n ∨ (k = n ∧ s = 0) := by exact Iff.rfl

/-- Canonical index set `\mathcal{N}` (`L692–694`) for the left `ℍ`-module basis `\mathcal{B}`
of `\mathbb{H}^0[q^*, q]`. -/
@[ext]
structure CanonicalIdx where
  /-- Power of `q^*`. -/
  k : ℕ
  /-- Power of `q`. -/
  n : ℕ
  /-- Unit index in `Σ = {1, i, j, k}`. -/
  s : Fin 4
  /-- Canonical constraint `k < n ∨ (k = n ∧ s = 0)`. -/
  cond : k < n ∨ (k = n ∧ s = 0)

instance instDecidableEqCanonicalIdx : DecidableEq CanonicalIdx := fun a b ↦
  decidable_of_iff (a.k = b.k ∧ a.n = b.n ∧ a.s = b.s)
    ⟨fun ⟨hk, hn, hs⟩ ↦ CanonicalIdx.ext hk hn hs, fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩

/-- Diagonal canonical index `(n, n, 0)` corresponding to `(q^*)^n q^n`. -/
def CanonicalIdx.mkDiag (n : ℕ) : CanonicalIdx := ⟨n, n, 0, Or.inr ⟨rfl, rfl⟩⟩

/-- Off-diagonal canonical index `(k, n, s)` with `k < n`. -/
def CanonicalIdx.mkStrict {k n : ℕ} (h : k < n) (s : Fin 4) : CanonicalIdx := ⟨k, n, s, Or.inl h⟩

@[simp] theorem CanonicalIdx.mkDiag_k (n : ℕ) : (CanonicalIdx.mkDiag n).k = n := by rfl
@[simp] theorem CanonicalIdx.mkDiag_n (n : ℕ) : (CanonicalIdx.mkDiag n).n = n := by rfl
@[simp] theorem CanonicalIdx.mkDiag_s (n : ℕ) : (CanonicalIdx.mkDiag n).s = 0 := by rfl
@[simp] theorem CanonicalIdx.mkStrict_k {k n : ℕ} (h : k < n) (s : Fin 4) :
    (CanonicalIdx.mkStrict h s).k = k := by rfl
@[simp] theorem CanonicalIdx.mkStrict_n {k n : ℕ} (h : k < n) (s : Fin 4) :
    (CanonicalIdx.mkStrict h s).n = n := by rfl
@[simp] theorem CanonicalIdx.mkStrict_s {k n : ℕ} (h : k < n) (s : Fin 4) :
    (CanonicalIdx.mkStrict h s).s = s := by rfl

theorem CanonicalIdx.k_le_n (idx : CanonicalIdx) : idx.k ≤ idx.n := by
  rcases idx.cond with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- Basis function `q ↦ (q^*)^k q^n σ` in `\mathcal{B}` for `idx = (k, n, σ) ∈ \mathcal{N}`. -/
def canonicalBasisFun (idx : CanonicalIdx) : C(ℍ, ℍ) where
  toFun q := (star q) ^ idx.k * q ^ idx.n * sigUnit idx.s
  continuous_toFun :=
    ((continuous_star.pow idx.k).mul (continuous_id.pow idx.n)).mul continuous_const

lemma canonicalBasisFun_def (idx : CanonicalIdx) : canonicalBasisFun idx =
    ⟨fun q ↦ (star q) ^ idx.k * q ^ idx.n * sigUnit idx.s,
      ((continuous_star.pow idx.k).mul (continuous_id.pow idx.n)).mul continuous_const⟩ := by rfl

@[simp, grind =] theorem canonicalBasisFun_apply (idx : CanonicalIdx) (q : ℍ) :
    canonicalBasisFun idx q = (star q) ^ idx.k * q ^ idx.n * sigUnit idx.s := by rfl

theorem canonicalBasisFun_eq_basicMonomial_mul_const (idx : CanonicalIdx) :
    canonicalBasisFun idx = basicMonomial idx.k idx.n * ContinuousMap.const ℍ (sigUnit idx.s) :=
  ContinuousMap.ext fun _ ↦ rfl

theorem canonicalBasisFun_mem_basicPolySpace (idx : CanonicalIdx) :
    canonicalBasisFun idx ∈ basicPolySpace := by
  rw [canonicalBasisFun_eq_basicMonomial_mul_const]
  exact isTwoSidedHSubspace_basicPolySpace.mul_const_mem
    (basicMonomial_mem_basicPolySpace idx.k idx.n) (sigUnit idx.s)

/-- Left `ℍ`-submodule structure on `\mathbb{H}^0[q^*, q]`. -/
def basicPolySpaceHSubmodule : Submodule ℍ C(ℍ, ℍ) where
  carrier := (basicPolySpace : Set C(ℍ, ℍ))
  add_mem' ha hb := basicPolySpace.add_mem ha hb
  zero_mem' := basicPolySpace.zero_mem
  smul_mem' a f hf := by
    change a • f ∈ basicPolySpace; rw [smul_eq_const_mul]
    exact isTwoSidedHSubspace_basicPolySpace.const_mul_mem a hf

lemma basicPolySpaceHSubmodule_def :
    (basicPolySpaceHSubmodule : Set C(ℍ, ℍ)) = (basicPolySpace : Set C(ℍ, ℍ)) := by rfl

@[simp, grind =] theorem mem_basicPolySpaceHSubmodule_iff {f : C(ℍ, ℍ)} :
    f ∈ basicPolySpaceHSubmodule ↔ f ∈ basicPolySpace := by exact Iff.rfl

theorem basicPolySpaceHSubmodule_restrictScalars :
    basicPolySpaceHSubmodule.restrictScalars ℝ = basicPolySpace := by ext f; rfl

/-- Left `ℍ`-linear evaluation map `(CanonicalIdx →₀ ℍ) →ₗ[ℍ] C(ℍ, ℍ)` sending finitely
supported coefficients `c` to `∑ idx, c idx • canonicalBasisFun idx`. -/
def canonicalEval : (CanonicalIdx →₀ ℍ) →ₗ[ℍ] C(ℍ, ℍ) :=
  Finsupp.linearCombination ℍ canonicalBasisFun

lemma canonicalEval_def : canonicalEval = Finsupp.linearCombination ℍ canonicalBasisFun := by rfl

@[simp, grind =] theorem canonicalEval_apply (c : CanonicalIdx →₀ ℍ) (q : ℍ) :
    canonicalEval c q = ∑ idx ∈ c.support, c idx * canonicalBasisFun idx q := by
  change (Finsupp.linearCombination ℍ canonicalBasisFun c) q = _
  rw [Finsupp.linearCombination_apply]
  simp [Finsupp.sum, ContinuousMap.coe_sum, smul_eq_mul]

theorem canonicalEval_eq_sum (c : CanonicalIdx →₀ ℍ) : canonicalEval c =
    ∑ idx ∈ c.support, ContinuousMap.const ℍ (c idx) * canonicalBasisFun idx :=
  ContinuousMap.ext fun q ↦ by simp

theorem canonicalEval_single (idx : CanonicalIdx) (a : ℍ) :
    canonicalEval (Finsupp.single idx a) = ContinuousMap.const ℍ a * canonicalBasisFun idx := by
  rw [canonicalEval_def, Finsupp.linearCombination_single, smul_eq_const_mul]

theorem canonicalEval_mem_basicPolySpace (c : CanonicalIdx →₀ ℍ) :
    canonicalEval c ∈ basicPolySpace := by
  rw [canonicalEval_eq_sum]
  exact basicPolySpace.sum_mem fun idx _ ↦ isTwoSidedHSubspace_basicPolySpace.const_mul_mem
    (c idx) (canonicalBasisFun_mem_basicPolySpace idx)

private lemma const_mul_basicMonomial_mul_sigUnit_mem_span (a : ℍ) (k l : ℕ) (s : Fin 4) :
    ContinuousMap.const ℍ a * basicMonomial k l * ContinuousMap.const ℍ (sigUnit s) ∈
      Submodule.span ℍ (Set.range canonicalBasisFun) := by
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · rw [show ContinuousMap.const ℍ a * basicMonomial k l * ContinuousMap.const ℍ (sigUnit s) =
        a • canonicalBasisFun (CanonicalIdx.mkStrict hkl s) from
      ContinuousMap.ext fun q ↦ by simp [mul_assoc]]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨CanonicalIdx.mkStrict hkl s, rfl⟩)
  · have heq : ContinuousMap.const ℍ a * basicMonomial k k * ContinuousMap.const ℍ (sigUnit s) =
        (a * sigUnit s) • canonicalBasisFun (CanonicalIdx.mkDiag k) := by
      refine ContinuousMap.ext fun q ↦ ?_
      have hdiag : (star q) ^ k * q ^ k = algebraMap ℝ ℍ ((‖q‖ ^ 2) ^ k) := by
        rw [← (show Commute (star q) q from (star_mul_self_eq_self_mul_star q).1).mul_pow,
          (star_mul_self_eq_self_mul_star q).2, map_pow]; rfl
      simp only [ContinuousMap.mul_apply, ContinuousMap.const_apply, basicMonomial_apply,
        ContinuousMap.smul_apply, smul_eq_mul, canonicalBasisFun_apply, CanonicalIdx.mkDiag_k,
        CanonicalIdx.mkDiag_n, CanonicalIdx.mkDiag_s, sigUnit_zero, mul_one, hdiag]
      rw [mul_assoc, Algebra.commutes ((‖q‖ ^ 2) ^ k) (sigUnit s), ← mul_assoc]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨CanonicalIdx.mkDiag k, rfl⟩)
  · have heq : ContinuousMap.const ℍ a * basicMonomial k l * ContinuousMap.const ℍ (sigUnit s) =
        ∑ t : Fin 4, ((-(1 / 2 : ℝ)) • (a * (sigUnit t * star (sigUnit s)))) •
          canonicalBasisFun (CanonicalIdx.mkStrict hlk t) := by
      refine ContinuousMap.ext fun q ↦ ?_
      have hconj := conjugation_formula (star (sigUnit s) * (star q) ^ l * q ^ k)
      have hstar : star (star (sigUnit s) * (star q) ^ l * q ^ k) =
          (star q) ^ k * q ^ l * sigUnit s := by
        simp only [star_mul, star_pow, star_star, mul_assoc]
      have hsum4 : (star (sigUnit s) * (star q) ^ l * q ^ k +
            qI * (star (sigUnit s) * (star q) ^ l * q ^ k) * qI +
            qJ * (star (sigUnit s) * (star q) ^ l * q ^ k) * qJ +
            qK * (star (sigUnit s) * (star q) ^ l * q ^ k) * qK) =
          ∑ t : Fin 4, (sigUnit t * star (sigUnit s)) * ((star q) ^ l * q ^ k * sigUnit t) := by
        rw [Fin.sum_univ_four]; simp only [sigUnit_zero, sigUnit_one, sigUnit_two, sigUnit_three,
          one_mul, mul_one, mul_assoc]
      simp only [ContinuousMap.mul_apply, ContinuousMap.const_apply, basicMonomial_apply,
        ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
        canonicalBasisFun_apply, CanonicalIdx.mkStrict_k, CanonicalIdx.mkStrict_n,
        CanonicalIdx.mkStrict_s]
      rw [mul_assoc, ← hstar, hconj, Algebra.mul_smul_comm, hsum4, Finset.mul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [Algebra.smul_mul_assoc, ← mul_assoc a]
    rw [heq]
    exact Submodule.sum_mem _ fun t _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨CanonicalIdx.mkStrict hlk t, rfl⟩)

private lemma const_mul_basicMonomial_mul_const_mem_span (a b : ℍ) (k l : ℕ) :
    ContinuousMap.const ℍ a * basicMonomial k l * ContinuousMap.const ℍ b ∈
      Submodule.span ℍ (Set.range canonicalBasisFun) := by
  let coeff : Fin 4 → ℝ := ![b.re, b.imI, b.imJ, b.imK]
  have hb : b = ∑ s : Fin 4, coeff s • sigUnit s := by
    rw [Fin.sum_univ_four]
    simpa [coeff, sigUnit_zero, sigUnit_one, sigUnit_two, sigUnit_three, Algebra.smul_def] using
      quaternion_eq_sum_units b
  have hexp : ContinuousMap.const ℍ a * basicMonomial k l * ContinuousMap.const ℍ b =
      ∑ s : Fin 4, ContinuousMap.const ℍ (coeff s • a) * basicMonomial k l *
        ContinuousMap.const ℍ (sigUnit s) := by
    refine ContinuousMap.ext fun q ↦ ?_
    simp only [ContinuousMap.mul_apply, ContinuousMap.const_apply, ContinuousMap.coe_sum,
      Finset.sum_apply]
    conv_lhs => rw [hb]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
  rw [hexp]
  exact Submodule.sum_mem _ fun s _ ↦
    const_mul_basicMonomial_mul_sigUnit_mem_span (coeff s • a) k l s

theorem span_canonicalBasisFun_eq :
    Submodule.span ℍ (Set.range canonicalBasisFun) = basicPolySpaceHSubmodule := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨idx, rfl⟩
    exact mem_basicPolySpaceHSubmodule_iff.mpr (canonicalBasisFun_mem_basicPolySpace idx)
  · intro f hf; rw [mem_basicPolySpaceHSubmodule_iff, mem_basicPolySpace_iff] at hf
    rcases hf with ⟨m, a, b, k, l, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦
      const_mul_basicMonomial_mul_const_mem_span (a i) (b i) (k i) (l i)

/-- Spanning half of Theorem `\label{propcanonicalrep}`: every `f ∈ \mathbb{H}^0[q^*, q]` admits
a canonical representation `canonicalEval c = f`. -/
theorem exists_canonicalRep {f : C(ℍ, ℍ)} (hf : f ∈ basicPolySpace) :
    ∃ c : CanonicalIdx →₀ ℍ, canonicalEval c = f :=
  Finsupp.mem_span_range_iff_exists_finsupp.mp
    (by rw [span_canonicalBasisFun_eq, mem_basicPolySpaceHSubmodule_iff]; exact hf)

private lemma poly_sum_eq_zero_imp (N : ℕ) (v : ℕ → ℍ)
    (hv : ∀ r : ℝ, ∑ m ∈ Finset.range (N + 1), r ^ m • v m = 0) : ∀ m ≤ N, v m = 0 := by
  intro m hm; refine quat_eq_zero_of_coords_map fun f ↦ ?_
  let P : Polynomial ℝ := ∑ k ∈ Finset.range (N + 1), f (v k) • Polynomial.X ^ k
  have hP : P = 0 := poly_eq_zero_of_eq_zero_on_Ioo P fun r _ ↦ by
    have hfr : ∑ k ∈ Finset.range (N + 1), f (v k) * r ^ k = 0 := by
      simpa [map_sum, map_smul, smul_eq_mul, mul_comm] using congrArg f (hv r)
    change Polynomial.evalRingHom r P = 0; dsimp only [P]; rw [map_sum]
    simpa [Polynomial.smul_eq_C_mul] using hfr
  exact poly_basis_coeffs_eq_zero (fun k ↦ Polynomial.natDegree_X_pow k)
    (fun k ↦ pow_ne_zero k Polynomial.X_ne_zero) (N + 1) (fun k ↦ f (v k)) hP m
    (Nat.lt_succ_of_le hm)

private lemma star_pow_mul_pow_unitSphere {k n : ℕ} (hkn : k ≤ n) {ω : ℍ} (hω : ‖ω‖ = 1) :
    (star ω) ^ k * ω ^ n = ω ^ (n - k) := by
  have hunit : star ω * ω = 1 := by
    rw [(star_mul_self_eq_self_mul_star ω).2, hω, one_pow, Quaternion.coe_one]
  calc (star ω) ^ k * ω ^ n = (star ω) ^ k * ω ^ (k + (n - k)) := by rw [Nat.add_sub_cancel' hkn]
    _ = (star ω * ω) ^ k * ω ^ (n - k) := by
      rw [pow_add, ← mul_assoc,
        (show Commute (star ω) ω from (star_mul_self_eq_self_mul_star ω).1).mul_pow]
    _ = ω ^ (n - k) := by rw [hunit, one_pow, one_mul]

private lemma canonical_cond_of_deg {m p : ℕ} {s : Fin 4}
    (hpm : p ≤ m) (hs : p = 0 → s = 0) :
    (m - p) / 2 < (m + p) / 2 ∨ ((m - p) / 2 = (m + p) / 2 ∧ s = 0) := by
  rcases Nat.eq_zero_or_pos p with rfl | hpos
  · rw [tsub_zero, add_zero]; exact Or.inr ⟨rfl, hs rfl⟩
  · exact Or.inl (by omega)

private lemma degCoeff_eq_zero_imp (c : CanonicalIdx →₀ ℍ) (m : ℕ)
    (hdeg : ∀ ω : ℍ, ‖ω‖ = 1 →
      ∑ i ∈ c.support with i.k + i.n = m, c i * ω ^ (i.n - i.k) * sigUnit i.s = 0) :
    ∀ idx : CanonicalIdx, idx.k + idx.n = m → c idx = 0 := by
  let a (p : ℕ) (s : Fin 4) : ℍ :=
    if h : p ≤ m ∧ Even (m - p) ∧ (p = 0 → s = 0) then
      c ⟨(m - p) / 2, (m + p) / 2, s, canonical_cond_of_deg h.1 h.2.2⟩
    else 0
  have ha_eq (idx : CanonicalIdx) (him : idx.k + idx.n = m) : a (idx.n - idx.k) idx.s = c idx := by
    have hk := idx.k_le_n
    have hcond : idx.n - idx.k ≤ m ∧ Even (m - (idx.n - idx.k)) ∧
        (idx.n - idx.k = 0 → idx.s = 0) :=
      ⟨by omega, ⟨idx.k, by omega⟩, fun _ ↦ by
        rcases idx.cond with hlt | ⟨_, hs⟩ <;> [omega; exact hs]⟩
    dsimp only [a]; split_ifs
    exact congrArg c (CanonicalIdx.ext (by dsimp only; omega) (by dsimp only; omega) rfl)
  have htrig : ∀ ω : ℍ, ‖ω‖ = 1 →
      ∑ p ∈ Finset.range (m + 1), ∑ s : Fin 4, a p s * ω ^ p * sigUnit s = 0 := fun ω hω ↦ by
    let S := c.support.filter fun i ↦ i.k + i.n = m
    let φ : CanonicalIdx → ℕ × Fin 4 := fun i ↦ (i.n - i.k, i.s)
    have hφ_inj : Set.InjOn φ S := fun i₁ hi₁ i₂ hi₂ heq ↦ by
      have h1m := (Finset.mem_filter.mp hi₁).2; have h2m := (Finset.mem_filter.mp hi₂).2
      have hk1 := i₁.k_le_n; have hk2 := i₂.k_le_n
      have hp := congrArg Prod.fst heq; have hs := congrArg Prod.snd heq
      exact CanonicalIdx.ext (by dsimp [φ] at hp; omega) (by dsimp [φ] at hp; omega) hs
    have hsub : S.image φ ⊆ Finset.range (m + 1) ×ˢ Finset.univ := by
      rw [Finset.image_subset_iff]; intro i hi; have him := (Finset.mem_filter.mp hi).2
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp [φ]; omega), Finset.mem_univ _⟩
    rw [← Finset.sum_product', ← Finset.sum_subset hsub (fun ps _ hnot ↦ ?_)]
    · rw [Finset.sum_image hφ_inj]
      calc ∑ i ∈ S, a (φ i).1 (φ i).2 * ω ^ (φ i).1 * sigUnit (φ i).2
          = ∑ i ∈ S, c i * ω ^ (i.n - i.k) * sigUnit i.s :=
            Finset.sum_congr rfl fun i hi ↦ by rw [ha_eq i (Finset.mem_filter.mp hi).2]
        _ = 0 := hdeg ω hω
    · by_cases h : ps.1 ≤ m ∧ Even (m - ps.1) ∧ (ps.1 = 0 → ps.2 = 0)
      · let idx : CanonicalIdx :=
          ⟨(m - ps.1) / 2, (m + ps.1) / 2, ps.2, canonical_cond_of_deg h.1 h.2.2⟩
        have hi_not : idx ∉ c.support := fun hsupp ↦ hnot <| by
          obtain ⟨t, ht⟩ := h.2.1
          exact Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨hsupp, by dsimp [idx]; omega⟩,
            Prod.ext (by dsimp [φ, idx]; omega) rfl⟩
        have ha0 : a ps.1 ps.2 = 0 := by
          dsimp only [a]; split_ifs; exact Finsupp.notMem_support_iff.mp hi_not
        rw [ha0, zero_mul, zero_mul]
      · simp [a, h]
  have hres := unitSphere_trig_poly_sum_eq_zero m a htrig
  intro idx him; rw [← ha_eq idx him]
  rcases Nat.eq_zero_or_pos (idx.n - idx.k) with hp0 | hpos
  · have his : idx.s = 0 := by rcases idx.cond with hlt | ⟨_, hs⟩ <;> [omega; exact hs]
    have hsum0 := hres.1
    rw [Fin.sum_univ_four, sigUnit_zero, mul_one] at hsum0
    have hz : ∀ s : Fin 4, s ≠ 0 → a 0 s = 0 := fun s hs ↦ by simp [a, hs]
    rw [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), zero_mul, zero_mul, zero_mul,
      add_zero, add_zero, add_zero] at hsum0
    simpa [hp0, his] using hsum0
  · exact hres.2 (idx.n - idx.k) hpos (by omega) idx.s

/-- Uniqueness half of Theorem `\label{propcanonicalrep}`: `canonicalEval` is injective. -/
theorem canonicalEval_injective : Function.Injective canonicalEval := by
  rw [injective_iff_map_eq_zero]; intro c hc
  let M : ℕ := c.support.sup fun idx ↦ idx.k + idx.n
  let degCoeff (m : ℕ) (ω : ℍ) : ℍ :=
    ∑ idx ∈ c.support with idx.k + idx.n = m, c idx * ω ^ (idx.n - idx.k) * sigUnit idx.s
  have hpoly (ω : ℍ) (hω : ‖ω‖ = 1) (r : ℝ) :
      ∑ m ∈ Finset.range (M + 1), r ^ m • degCoeff m ω = 0 := by
    have hcr := DFunLike.congr_fun hc (r • ω)
    rw [ContinuousMap.zero_apply, canonicalEval_apply] at hcr
    have hpow (x : ℍ) (j : ℕ) : (r • x) ^ j = r ^ j • x ^ j := by
      rw [Algebra.smul_def,
        (show Commute (algebraMap ℝ ℍ r) x from Algebra.commutes r x).mul_pow,
        ← map_pow, ← Algebra.smul_def]
    have hterm (idx : CanonicalIdx) (_ : idx ∈ c.support) :
        c idx * canonicalBasisFun idx (r • ω) =
          r ^ (idx.k + idx.n) • (c idx * ω ^ (idx.n - idx.k) * sigUnit idx.s) := by
      rw [canonicalBasisFun_apply, Quaternion.star_smul, hpow (star ω), hpow ω]
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← pow_add,
        add_comm idx.n idx.k, star_pow_mul_pow_unitSphere idx.k_le_n hω, mul_assoc]
    have hsupp : ∀ idx ∈ c.support, idx.k + idx.n ∈ Finset.range (M + 1) := fun idx hidx ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun i ↦ i.k + i.n) hidx))
    rw [← hcr, Finset.sum_congr rfl hterm, ← Finset.sum_fiberwise_of_maps_to hsupp
      (fun idx ↦ r ^ (idx.k + idx.n) • (c idx * ω ^ (idx.n - idx.k) * sigUnit idx.s))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun idx hidx ↦ by rw [(Finset.mem_filter.mp hidx).2]
  exact Finsupp.ext fun idx ↦ by
    by_cases hidx : idx ∈ c.support
    · exact degCoeff_eq_zero_imp c (idx.k + idx.n) (fun ω hω ↦
        poly_sum_eq_zero_imp M (fun k ↦ degCoeff k ω) (hpoly ω hω) (idx.k + idx.n)
          (Finset.le_sup (f := fun i ↦ i.k + i.n) hidx)) idx rfl
    · exact Finsupp.notMem_support_iff.mp hidx

theorem canonicalEval_eq_zero_iff {c : CanonicalIdx →₀ ℍ} : canonicalEval c = 0 ↔ c = 0 :=
  ⟨fun h ↦ canonicalEval_injective (h.trans (map_zero canonicalEval).symm),
   fun h ↦ by rw [h, map_zero]⟩

theorem linearIndependent_canonicalBasisFun : LinearIndependent ℍ canonicalBasisFun :=
  linearIndependent_iff_injective_finsuppLinearCombination.mpr canonicalEval_injective

/-- Theorem `\label{propcanonicalrep}` & Definition `\label{defn4.4}`: every element
`f ∈ \mathbb{H}^0[q^*, q]` has a unique canonical representation
`f = ∑_{(k, n, σ) ∈ \mathcal{N}} a_{knσ} (q^*)^k q^n σ`. -/
theorem existsUnique_canonicalRep {f : C(ℍ, ℍ)} (hf : f ∈ basicPolySpace) :
    ∃! c : CanonicalIdx →₀ ℍ, canonicalEval c = f := by
  rcases exists_canonicalRep hf with ⟨c, rfl⟩
  exact ⟨c, rfl, fun _ hc' ↦ canonicalEval_injective hc'⟩

/-- Left `ℍ`-module basis `\mathcal{B}` of `\mathbb{H}^0[q^*, q]` indexed by `\mathcal{N}`. -/
def canonicalBasis : Module.Basis CanonicalIdx ℍ basicPolySpaceHSubmodule :=
  let v : CanonicalIdx → basicPolySpaceHSubmodule := fun idx ↦
    ⟨canonicalBasisFun idx,
      mem_basicPolySpaceHSubmodule_iff.mpr (canonicalBasisFun_mem_basicPolySpace idx)⟩
  Module.Basis.mk
    (v := v)
    (LinearIndependent.of_comp basicPolySpaceHSubmodule.subtype linearIndependent_canonicalBasisFun)
    (by
      rw [top_le_iff, eq_top_iff]; intro f _
      rcases exists_canonicalRep (mem_basicPolySpaceHSubmodule_iff.mp f.2) with ⟨c, hc⟩
      have heq : f = Finsupp.linearCombination ℍ v c := by
        apply Subtype.ext
        rw [← basicPolySpaceHSubmodule.coe_subtype,
          Finsupp.apply_linearCombination, Function.comp_def]
        exact hc.symm
      exact heq ▸ Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, rfl⟩)

@[simp] theorem canonicalBasis_apply (idx : CanonicalIdx) :
    (canonicalBasis idx : C(ℍ, ℍ)) = canonicalBasisFun idx := by
  simp [canonicalBasis, Module.Basis.mk_apply]

theorem canonicalEval_canonicalBasis_repr (f : basicPolySpaceHSubmodule) :
    canonicalEval (canonicalBasis.repr f) = f.1 := by
  have h := congrArg Subtype.val (canonicalBasis.linearCombination_repr f)
  have hcoe : (fun idx : CanonicalIdx ↦ (canonicalBasis idx : C(ℍ, ℍ))) = canonicalBasisFun :=
    funext fun idx ↦ canonicalBasis_apply idx
  rw [← basicPolySpaceHSubmodule.coe_subtype, Finsupp.apply_linearCombination] at h
  change Finsupp.linearCombination ℍ (fun idx ↦ (canonicalBasis idx : C(ℍ, ℍ)))
      (canonicalBasis.repr f) = f.1 at h
  rwa [hcoe, ← canonicalEval_def] at h

end CanonicalRepresentation

end Papers.arxiv_2608_00188
