module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Krishan, Sundar Vishwanathan,
   "Lower Bounds and Separations for Torus Polynomials", lipics-itcs-2026-88, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2026.88. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.lipics_itcs_2026_88.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Programming Duality, Normalization, and Parity Criteria

Instantiations of the canonical torus-polynomial duality and ACC⁰ upper-bound infrastructure from
`PaperLib.Computability.Circuit.{TorusPolynomial, ACC0TorusDegree}` for Theorems 3, 8, and 19 and
Lemmas 9, 14, and 20 of Krishan–Vishwanathan (ITCS 2026), together with the univariate polynomial
characterization of symmetric multivariate polynomials on the Boolean cube and row-span invariance
of `IsGood`.

## Main results

- `theorem_3`: **Theorem 3** ([4, Corollary 20]), recalling that every `ACC⁰` language has
  polylogarithmic torus approximation degree at inverse-polynomial error.
- `theorem_8`: **Theorem 8**, LP duality characterization of asymmetric torus polynomial degree.
- `theorem_19`: **Theorem 19**, LP duality characterization of symmetric torus polynomial degree.
- `isGood_of_sub_mem_rowSpan`: row-span invariance of `IsGood` (§3).
- `lemma_9`: **Lemma 9**, degree-preserving normalization setting $Z'(a) = 0$ for $|a| \le d$.
- `lemma_14`, `isGood_of_lemma_14`: **Lemma 14**, odd integer inner product parity criterion.
- `lemma_20`, `isGoodSym_of_lemma_20`: **Lemma 20**, symmetric integer parity criterion.
- `exists_univarPoly_of_symMvPoly`: univariate representation of symmetric polynomials on the
  Boolean cube (via `exists_binomial_eval_of_isSymmetric` and descending Pochhammer polynomials).
-/

public section

namespace Papers.lipics_itcs_2026_88

open PaperLib PaperLib.TorusPolynomial Cslib Cslib.BitString
open scoped BigOperators Matrix

/-! ### Section 1: Theorem 3 ([4, Corollary 20]) -/

/-- **Theorem 3** ([4, Corollary 20]): every language in `ACC⁰` has polylogarithmic torus
approximation degree for any inverse-polynomial error $\varepsilon \ge n^{-k}$. -/
theorem theorem_3 {L : Language Bool} (hL : L ∈ Cslib.Circuits.Boolean.ACC0) (k : ℕ) :
    ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, ((n : ℝ) ^ k)⁻¹ ≤ ε →
      torusDegree ε (L.slice n) ≤ (c * (Nat.log 2 n + 1)) ^ c :=
  exists_polylog_torusDegree_of_mem_ACC0 hL k

/-! ### Section 2: Univariate Representation of Symmetric Polynomials -/

private lemma descPochhammer_eval_natCast_div_factorial (i j : ℕ) :
    (descPochhammer ℝ j).eval (i : ℝ) / (j.factorial : ℝ) = (i.choose j : ℝ) := by
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [div_eq_iff hfac]
  have h1 : (descPochhammer ℝ j).eval (i : ℝ) = ((Nat.descFactorial i j : ℕ) : ℝ) := by
    simpa using descPochhammer_eval_eq_descFactorial (R := ℝ) i j
  rw [h1, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]

/-- Every symmetric multivariate polynomial of total degree $\le d$ agrees on the Boolean cube
$\{0, 1\}^n$ with a univariate polynomial of degree $\le d$ evaluated at the Hamming weight. -/
theorem exists_univarPoly_of_symMvPoly {n d : ℕ}
    (P : MvPolynomial (Fin n) ℝ) (hPsym : P.IsSymmetric) (hPdeg : P.totalDegree ≤ d) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧
      ∀ a : BitString n, evalBool P a = p.eval (weight a : ℝ) := by
  obtain ⟨α, hα⟩ := exists_binomial_eval_of_isSymmetric hPsym hPdeg
  let p : Polynomial ℝ :=
    ∑ j : Fin (d + 1), Polynomial.C (α j / ((j.val).factorial : ℝ)) * descPochhammer ℝ j.val
  refine ⟨p, ?_, fun a ↦ ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun j _ ↦ ?_
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add, descPochhammer_natDegree]
    exact Nat.lt_succ_iff.mp j.isLt
  · rw [hα a]
    change ∑ j : Fin (d + 1), α j * ((weight a).choose j.val : ℝ) =
      Polynomial.evalRingHom (weight a : ℝ) p
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change α j * ((weight a).choose j.val : ℝ) =
      (Polynomial.C (α j / ((j.val).factorial : ℝ)) * descPochhammer ℝ j.val).eval (weight a : ℝ)
    rw [Polynomial.eval_mul, Polynomial.eval_C, div_mul_eq_mul_div, mul_div_assoc,
      descPochhammer_eval_natCast_div_factorial]

/-! ### Section 3: Theorem 8 & Theorem 19 (LP Duality) -/

private lemma targetVec_eq {n : ℕ} (f : BooleanFunction n) (Z : BitString n → ℤ)
    (T : Finset (Fin n)) :
    targetVec f Z T = (Z (setToBitString T) : ℝ) + bitVal ℝ (f (setToBitString T)) / 2 :=
  rfl

/-- **Theorem 8**: for any $n, d \in \mathbb{N}$, $\varepsilon \ge 0$, and $f : \{0, 1\}^n \to
\{0, 1\}$, every torus polynomial $\varepsilon$-approximating $f$ has total degree $> d$ iff
every $Z : \{0, 1\}^n \to \mathbb{Z}$ is good. -/
theorem theorem_8 {n d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) :
    (∀ P : MvPolynomial (Fin n) ℝ, IsTorusApprox P ε f → d < P.totalDegree) ↔
      ∀ Z : BitString n → ℤ, IsGood d f ε Z := by
  rw [not_exists_isTorusApprox_iff n d hε f]
  constructor
  · intro h Z
    exact h (fun T ↦ Z (setToBitString T))
  · intro h Z
    have hfun : targetVec f (fun a ↦ Z (bitStringToSet a)) =
        fun T ↦ (Z T : ℝ) + bitVal ℝ (f (setToBitString T)) / 2 := by
      funext T
      rw [targetVec_eq, bitStringToSet_setToBitString]
    rcases h (fun a ↦ Z (bitStringToSet a)) with ⟨γ, hnull, hlt⟩
    rw [hfun] at hlt
    exact ⟨γ, hnull, hlt⟩

/-- **Theorem 19**: for any $n, d \in \mathbb{N}$, $\varepsilon \ge 0$, and weight-indexed
symmetric Boolean function $f : \{0, \dots, n\} \to \{0, 1\}$, every symmetric torus polynomial
$\varepsilon$-approximating `ofWeightProfile f` has total degree $> d$ iff every
$Z : \{0, \dots, n\} \to \mathbb{Z}$ satisfies `IsGoodSym d f ε Z`. -/
theorem theorem_19 {n d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (f : Fin (n + 1) → Bool) :
    (∀ P : MvPolynomial (Fin n) ℝ,
        IsSymTorusApprox P ε (ofWeightProfile f) → d < P.totalDegree) ↔
      ∀ Z : Fin (n + 1) → ℤ, IsGoodSym d f ε Z :=
  not_exists_isSymTorusApprox_iff n d hε f

/-! ### Section 4: Row-Span Equivalence and Lemma 9 -/

/-- **Row-span equivalence (§3)**: if $Z - Z' \in \mathrm{row\text{-}span}(M(n, d))$, then
`IsGood d f ε Z` implies `IsGood d f ε Z'`. -/
theorem isGood_of_sub_mem_rowSpan {n d : ℕ} {f : BooleanFunction n} {ε : ℝ}
    {Z Z' : BitString n → ℤ}
    (hspan : ∃ c : {S : Finset (Fin n) // S.card ≤ d} → ℝ,
      ∀ T : Finset (Fin n),
        (Z (setToBitString T) : ℝ) - (Z' (setToBitString T) : ℝ) =
          (c ᵥ* inclusionMatrix n d) T)
    (hgood : IsGood d f ε Z) :
    IsGood d f ε Z' := by
  rcases hspan with ⟨c, hc⟩
  rcases hgood with ⟨γ, hγ_null, hγ_ineq⟩
  refine ⟨γ, hγ_null, ?_⟩
  have hdiff : targetVec f Z ⬝ᵥ γ - targetVec f Z' ⬝ᵥ γ = 0 := by
    have hsub : targetVec f Z - targetVec f Z' = c ᵥ* inclusionMatrix n d := by
      funext T
      rw [Pi.sub_apply, targetVec_eq, targetVec_eq]
      linarith [hc T]
    calc targetVec f Z ⬝ᵥ γ - targetVec f Z' ⬝ᵥ γ
        = (targetVec f Z - targetVec f Z') ⬝ᵥ γ := (sub_dotProduct _ _ _).symm
      _ = (c ᵥ* inclusionMatrix n d) ⬝ᵥ γ := by rw [hsub]
      _ = c ⬝ᵥ (inclusionMatrix n d *ᵥ γ) := by rw [Matrix.dotProduct_mulVec]
      _ = 0 := by rw [hγ_null, dotProduct_zero]
  have heq : targetVec f Z' ⬝ᵥ γ = targetVec f Z ⬝ᵥ γ := by linarith
  rwa [heq]

/-- **Lemma 9**: for any polynomial $P \in \mathbb{R}[X_1, \dots, X_n]$ of total degree $\le d$,
there exists a polynomial $P'$ of total degree $\le d$ such that for every $\varepsilon < 1/4$
(indeed $\varepsilon < 1/2$), if $P$ $\varepsilon$-approximates $f$, then $P'$ also
$\varepsilon$-approximates $f$ with integer part $Z'$ vanishing on all $a$ with $|a| \le d$. -/
theorem lemma_9 {n d : ℕ} {f : BooleanFunction n}
    (P : MvPolynomial (Fin n) ℝ) (hPdeg : P.totalDegree ≤ d) :
    ∃ P' : MvPolynomial (Fin n) ℝ,
      P'.totalDegree ≤ d ∧
      (∀ ε : ℝ, IsTorusApprox P ε f → IsTorusApprox P' ε f) ∧
      (∀ ε : ℝ, ε < 1 / 4 → IsTorusApprox P ε f →
        ∃ Z' : BitString n → ℤ,
          IsTorusApproxWith P' ε f Z' ∧
          ∀ a : BitString n, weight a ≤ d → Z' a = 0) := by
  obtain ⟨P', hP'deg, _, hP'approx, hP'zero⟩ := exists_isTorusApprox_zero_lowWeight P hPdeg f
  exact ⟨P', hP'deg, hP'approx, fun ε hε hP ↦ hP'zero ε (by linarith) hP⟩

/-! ### Section 5: Lemma 14 & Lemma 20 (Integer Parity Criteria) -/

/-- **Lemma 14**: if $\gamma \in \mathbb{Z}^{2^n}$ has odd integer inner product with $f$, then
for any $Z : \{0, 1\}^n \to \mathbb{Z}$ and $\varepsilon < 1 / (2 \|\gamma\|_1)$,
$|\langle Z + f/2, \gamma \rangle| > \varepsilon \|\gamma\|_1$. -/
theorem lemma_14 {n : ℕ} {f : BooleanFunction n} {γ : Finset (Fin n) → ℤ}
    (hodd : Odd (∑ T : Finset (Fin n), ((f (setToBitString T)).toNat : ℤ) * γ T))
    (Z : BitString n → ℤ) {ε : ℝ}
    (hε : ε < 1 / (2 * l1Norm (fun T ↦ (γ T : ℝ)))) :
    ε * l1Norm (fun T ↦ (γ T : ℝ)) < |targetVec f Z ⬝ᵥ (fun T ↦ (γ T : ℝ))| :=
  dual_witness_of_odd_int (fun T ↦ f (setToBitString T)) γ hodd
    (fun T ↦ Z (setToBitString T)) hε

/-- **Lemma 14 (`IsGood` form)**: an integer nullspace vector $\gamma$ with odd inner product
with $f$ certifies `IsGood d f ε Z` for all $Z$ whenever $\varepsilon < 1 / (2 \|\gamma\|_1)$. -/
theorem isGood_of_lemma_14 {n d : ℕ} {f : BooleanFunction n} {γ : Finset (Fin n) → ℤ}
    (hnull : inclusionMatrix n d *ᵥ (fun T ↦ (γ T : ℝ)) = 0)
    (hodd : Odd (∑ T : Finset (Fin n), ((f (setToBitString T)).toNat : ℤ) * γ T))
    (Z : BitString n → ℤ) {ε : ℝ}
    (hε : ε < 1 / (2 * l1Norm (fun T ↦ (γ T : ℝ)))) :
    IsGood d f ε Z :=
  ⟨fun T ↦ (γ T : ℝ), hnull, lemma_14 hodd Z hε⟩

/-- **Lemma 20**: if $\psi \in \mathbb{Z}^{n+1}$ has odd integer inner product with $f$, then
for any $Z : \{0, \dots, n\} \to \mathbb{Z}$ and $\varepsilon < 1 / (2 \|\psi\|_1)$,
$|\langle Z + f/2, \psi \rangle| > \varepsilon \|\psi\|_1$. -/
theorem lemma_20 {n : ℕ} {f : Fin (n + 1) → Bool} {ψ : Fin (n + 1) → ℤ}
    (hodd : Odd (∑ i : Fin (n + 1), ((f i).toNat : ℤ) * ψ i))
    (Z : Fin (n + 1) → ℤ) {ε : ℝ}
    (hε : ε < 1 / (2 * l1Norm (fun i ↦ (ψ i : ℝ)))) :
    ε * l1Norm (fun i ↦ (ψ i : ℝ)) < |symTargetVec f Z ⬝ᵥ (fun i ↦ (ψ i : ℝ))| :=
  dual_witness_of_odd_int f ψ hodd Z hε

/-- **Lemma 20 (`IsGoodSym` form)**: an integer nullspace vector $\psi$ of $\widehat{M}(n, d)$
with odd inner product with $f$ certifies `IsGoodSym d f ε Z` for all $Z$ whenever
$\varepsilon < 1 / (2 \|\psi\|_1)$. -/
theorem isGoodSym_of_lemma_20 {n d : ℕ} {f : Fin (n + 1) → Bool} {ψ : Fin (n + 1) → ℤ}
    (hnull : binomialMatrix n d *ᵥ (fun i ↦ (ψ i : ℝ)) = 0)
    (hodd : Odd (∑ i : Fin (n + 1), ((f i).toNat : ℤ) * ψ i))
    (Z : Fin (n + 1) → ℤ) {ε : ℝ}
    (hε : ε < 1 / (2 * l1Norm (fun i ↦ (ψ i : ℝ)))) :
    IsGoodSym d f ε Z :=
  ⟨fun i ↦ (ψ i : ℝ), hnull, lemma_20 hodd Z hε⟩

end Papers.lipics_itcs_2026_88

end
