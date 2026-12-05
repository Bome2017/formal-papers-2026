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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import PaperLib.Computability.Circuit.ACC0TorusDegree
public import PaperLib.Computability.Circuit.TorusPolynomial
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds and Separations for Torus Polynomials — Core Definitions

Paper-specific definitions, dual-witness constructions, weight profiles, and open conjectures for
the formalization of Vaibhav Krishan and Sundar Vishwanathan, *Lower Bounds and Separations for
Torus Polynomials* (ITCS 2026, LIPIcs, doi:10.4230/LIPIcs.ITCS.2026.88), built directly on the
canonical torus-polynomial carriers in `PaperLib.Computability.Circuit.TorusPolynomial` and
`PaperLib.Computability.Circuit.ACC0TorusDegree`.

## Main definitions

- `IsTorusApproxWith`: torus polynomial $\varepsilon$-approximation with explicit integer part $Z$
  (Definition 2).
- `deltaFunc`, `andSym`, `majSym`, `deltaSym`: exact-weight indicator $\Delta_w$ and symmetric
  weight profiles for $\mathrm{AND}_n$, $\mathrm{MAJORITY}_n$, and $\Delta_w$.
- `supNorm`: $\ell^\infty$-norm on finite index types (§2.2).
- `targetVec`, `IsGood`, `symTargetVec`, `IsGoodSym`: target vectors $Z + f/2$ and dual
  feasibility predicates (§3, §5).
- `constr2Poly`, `constr2Vec`: dual witness construction on subcubes (Construction 2).
- `constr3Vec`: balanced Hamming-layer dual witness (Construction 3).
- `tailAfter`, `constr4Matrix`: integral nullspace basis matrix $B(n, d)$ (Construction 4).
- `symBasisMatrix`, `symBasisMatrixInt`: integral nullspace basis matrix $\widehat{B}(n, d)$
  (Lemma 25).
- `Conjecture1`, `Conjecture5`, `Conjecture32`: open conjectures stated in the paper.
-/

public section

namespace Papers.lipics_itcs_2026_88

open PaperLib PaperLib.TorusPolynomial Cslib Cslib.BitString
open scoped BigOperators Matrix

/-! ### Weight Profiles and Standard Boolean Functions -/

/-- The exact Hamming weight indicator $\Delta_w : \{0, 1\}^n \to \{0, 1\}$. -/
@[expose]
def deltaFunc (n w : ℕ) : BooleanFunction n :=
  fun a ↦ decide (weight a = w)

/-- Symmetric weight-indexed version of $\mathrm{AND}_n$ on $\{0, \dots, n\}$. -/
@[expose]
def andSym (n : ℕ) (i : Fin (n + 1)) : Bool :=
  decide (i.val = n)

/-- Symmetric weight-indexed version of $\mathrm{MAJORITY}_n$ on $\{0, \dots, n\}$. -/
@[expose]
def majSym (n : ℕ) (i : Fin (n + 1)) : Bool :=
  decide (n ≤ 2 * i.val)

/-- Symmetric weight-indexed version of $\Delta_w$ on $\{0, \dots, n\}$. -/
@[expose]
def deltaSym (n : ℕ) (w : Fin (n + 1)) (i : Fin (n + 1)) : Bool :=
  decide (i = w)

lemma weight_le_card {n : ℕ} (a : BitString n) : weight a ≤ n := by
  simpa [weight] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i : Fin n ↦ a i = true)

private lemma weight_lt_succ {n : ℕ} (a : BitString n) : weight a < n + 1 :=
  Nat.lt_succ_of_le (weight_le_card a)

lemma ofWeightProfile_andSym (n : ℕ) (a : BitString n) :
    ofWeightProfile (andSym n) a = andBool n a := by
  rw [ofWeightProfile_of_weight_eq (andSym n) ⟨weight a, weight_lt_succ a⟩ rfl]
  apply Bool.eq_iff_iff.mpr
  rw [andBool_eq_true_iff]
  simp only [andSym, decide_eq_true_eq]
  constructor
  · intro h i
    have huniv : bitStringToSet a = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [card_bitStringToSet] using h)
    have hi : i ∈ bitStringToSet a := by rw [huniv]; exact Finset.mem_univ i
    have hset := (setToBitString_eq_true_iff (bitStringToSet a) i).mpr hi
    rwa [setToBitString_bitStringToSet] at hset
  · intro hall
    have huniv : bitStringToSet a = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      rw [← setToBitString_eq_true_iff, setToBitString_bitStringToSet]
      exact hall i
    rw [← card_bitStringToSet, huniv, Finset.card_univ, Fintype.card_fin]

lemma ofWeightProfile_majSym (n : ℕ) (a : BitString n) :
    ofWeightProfile (majSym n) a = Cslib.majority n a := by
  rw [ofWeightProfile_of_weight_eq (majSym n) ⟨weight a, weight_lt_succ a⟩ rfl]
  simp only [majSym, Cslib.majority, Cslib.threshold, decide_eq_decide]
  omega

lemma ofWeightProfile_deltaSym (n : ℕ) (w : Fin (n + 1)) (a : BitString n) :
    ofWeightProfile (deltaSym n w) a = deltaFunc n w.val a := by
  rw [ofWeightProfile_of_weight_eq (deltaSym n w) ⟨weight a, weight_lt_succ a⟩ rfl]
  simp [deltaSym, deltaFunc, Fin.ext_iff]

lemma andBool_setToBitString {n : ℕ} (S : Finset (Fin n)) :
    andBool n (setToBitString S) = decide (S = Finset.univ) := by
  rw [← ofWeightProfile_andSym,
    ofWeightProfile_of_weight_eq (andSym n)
      ⟨weight (setToBitString S), weight_lt_succ _⟩ rfl]
  simp only [andSym, weight_setToBitString, decide_eq_decide]
  constructor
  · intro h
    exact Finset.eq_univ_of_card S (by simpa using h)
  · intro h
    subst h
    simp

lemma majority_eq_false_of_lt {n : ℕ} {a : BitString n} (h : 2 * weight a < n) :
    Cslib.majority n a = false := by
  simp only [Cslib.majority, Cslib.threshold, decide_eq_false_iff_not]
  omega

lemma deltaFunc_top_eq_andBool (n : ℕ) : deltaFunc n n = andBool n := by
  funext a
  rw [← ofWeightProfile_andSym,
    ofWeightProfile_of_weight_eq (andSym n) ⟨weight a, weight_lt_succ a⟩ rfl]
  simp [deltaFunc, andSym]

/-! ### $\ell^\infty$-Norm (§2.2) -/

/-- Totalized $\ell^\infty$-norm $\sup_i |\gamma_i|$ on a finite index type (`0` when empty). -/
noncomputable def supNorm {ι : Type*} [Fintype ι] (γ : ι → ℝ) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then Finset.univ.sup' h (fun i ↦ |γ i|) else 0

lemma supNorm_nonneg {ι : Type*} [Fintype ι] (γ : ι → ℝ) : 0 ≤ supNorm γ := by
  unfold supNorm
  split_ifs with h
  · rcases h with ⟨i, hi⟩
    exact le_trans (abs_nonneg (γ i)) (Finset.le_sup' (f := fun j ↦ |γ j|) hi)
  · exact le_rfl

lemma abs_le_supNorm {ι : Type*} [Fintype ι] (γ : ι → ℝ) (i : ι) :
    |γ i| ≤ supNorm γ := by
  unfold supNorm
  rw [dite_eq_left ⟨i, Finset.mem_univ i⟩]
  exact Finset.le_sup' (f := fun j ↦ |γ j|) (Finset.mem_univ i)

lemma supNorm_le_iff {ι : Type*} [Fintype ι] {γ : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    supNorm γ ≤ c ↔ ∀ i : ι, |γ i| ≤ c := by
  unfold supNorm
  split_ifs with h
  · simp [Finset.sup'_le_iff]
  · constructor
    · intro _ i
      exact absurd ⟨i, Finset.mem_univ i⟩ h
    · intro _; exact hc

lemma l1Norm_le_card_mul_supNorm {ι : Type*} [Fintype ι] (γ : ι → ℝ) :
    l1Norm γ ≤ (Fintype.card ι : ℝ) * supNorm γ := by
  calc l1Norm γ = ∑ i : ι, |γ i| := rfl
    _ ≤ ∑ _i : ι, supNorm γ := Finset.sum_le_sum fun i _ ↦ abs_le_supNorm γ i
    _ = (Fintype.card ι : ℝ) * supNorm γ := by simp

/-! ### Definition 2: Explicit Integer-Part Witness -/

/-- `P` is a torus polynomial that `ε`-approximates `f` with explicit integer part `Z`
(Definition 2). -/
@[expose]
def IsTorusApproxWith {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (ε : ℝ) (f : BooleanFunction n) (Z : BitString n → ℤ) : Prop :=
  ∀ a : BitString n, |evalBool P a - bitVal ℝ (f a) / 2 - (Z a : ℝ)| ≤ ε

lemma isTorusApproxWith_mono {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    {ε₁ ε₂ : ℝ} {f : BooleanFunction n} {Z : BitString n → ℤ}
    (h : IsTorusApproxWith P ε₁ f Z) (hε : ε₁ ≤ ε₂) : IsTorusApproxWith P ε₂ f Z :=
  fun a ↦ le_trans (h a) hε

lemma isTorusApproxWith_unique_Z {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    {ε : ℝ} (hε : ε < 1 / 4) {f : BooleanFunction n}
    {Z₁ Z₂ : BitString n → ℤ}
    (h₁ : IsTorusApproxWith P ε f Z₁) (h₂ : IsTorusApproxWith P ε f Z₂) :
    Z₁ = Z₂ :=
  int_part_unique (by linarith) h₁ h₂

/-! ### Dual Feasibility Predicates (§3, §5) -/

/-- Target vector $Z + f/2$ indexed by subsets $T \subseteq [n]$. -/
@[expose]
noncomputable def targetVec {n : ℕ} (f : BooleanFunction n) (Z : BitString n → ℤ) :
    Finset (Fin n) → ℝ :=
  fun T ↦ (Z (setToBitString T) : ℝ) + bitVal ℝ (f (setToBitString T)) / 2

/-- A function $Z : \{0, 1\}^n \to \mathbb{Z}$ is *good* (with respect to $d, f, \varepsilon$) if
there is a witness $\gamma \in \mathrm{nullspace}(M(n, d))$ such that
$|\langle Z + f/2, \gamma \rangle| > \varepsilon \|\gamma\|_1$ (§3). -/
@[expose]
def IsGood {n : ℕ} (d : ℕ) (f : BooleanFunction n) (ε : ℝ) (Z : BitString n → ℤ) : Prop :=
  ∃ γ : Finset (Fin n) → ℝ,
    inclusionMatrix n d *ᵥ γ = 0 ∧
    ε * l1Norm γ < |targetVec f Z ⬝ᵥ γ|

/-- Symmetric target vector $Z + f/2$ on $\{0, \dots, n\}$. -/
@[expose]
noncomputable def symTargetVec {n : ℕ} (f : Fin (n + 1) → Bool) (Z : Fin (n + 1) → ℤ) :
    Fin (n + 1) → ℝ :=
  fun i ↦ (Z i : ℝ) + bitVal ℝ (f i) / 2

/-- Symmetric version of goodness: $Z : \{0, \dots, n\} \to \mathbb{Z}$ admits a dual witness
$\psi \in \mathrm{nullspace}(\widehat{M}(n, d))$ with $|\langle Z + f/2, \psi \rangle| >
\varepsilon \|\psi\|_1$ (Theorem 19). -/
@[expose]
def IsGoodSym {n : ℕ} (d : ℕ) (f : Fin (n + 1) → Bool) (ε : ℝ)
    (Z : Fin (n + 1) → ℤ) : Prop :=
  ∃ ψ : Fin (n + 1) → ℝ,
    binomialMatrix n d *ᵥ ψ = 0 ∧
    ε * l1Norm ψ < |symTargetVec f Z ⬝ᵥ ψ|

/-! ### Construction 2 (§3): Dual Witnesses on Subcubes -/

/-- Univariate polynomial $q_I(t) = \prod_{i \in \{0, \dots, k\} \setminus I} (t - i)$
used in Construction 2. -/
@[expose]
noncomputable def constr2Poly (k : ℕ) (I : Finset ℕ) : Polynomial ℝ :=
  ∏ i ∈ (Finset.range (k + 1) \ I), (Polynomial.X - Polynomial.C (i : ℝ))

/-- Vector $\gamma \in \mathbb{R}^{2^n}$ produced by Construction 2 on inputs $n, S_1, S_2, I$. -/
@[expose]
noncomputable def constr2Vec (n : ℕ) (S₁ S₂ : Finset (Fin n)) (I : Finset ℕ) :
    Finset (Fin n) → ℝ :=
  fun T ↦
    if S₁ ⊆ T ∧ T ⊆ S₂ then
      (-1 : ℝ) ^ T.card * (constr2Poly (S₂ \ S₁).card I).eval (((T \ S₁).card : ℕ) : ℝ)
    else 0

/-! ### Construction 3 (§3.1): Balanced Layer Nullspace Vector -/

/-- Vector $\gamma \in \mathbb{R}^{2^n}$ produced by Construction 3 on inputs $n, d, k$
(using 0-indexed disjoint pairs $\{i, d + 1 + i\}$ for $0 \le i \le d$). -/
@[expose]
def constr3Vec (n d k : ℕ) : Finset (Fin n) → ℝ :=
  fun T ↦
    if T.card = k ∧
        ∀ i ∈ Finset.range (d + 1),
          (T.filter fun x : Fin n ↦ x.val = i ∨ x.val = d + 1 + i).card = 1 then
      (-1 : ℝ) ^ (T.filter fun x : Fin n ↦ x.val < d + 1).card
    else 0

/-! ### Construction 4 (§4): Integral Basis $B(n, d)$ of $\mathrm{nullspace}(M(n, d))$ -/

/-- The subset $S[>d] = \{s_{d+1}, \dots, s_{|S|-1}\}$ obtained by dropping the smallest $d + 1$
elements of $S$ in increasing order (Construction 4). -/
@[expose]
def tailAfter {n : ℕ} (d : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  ((S.sort (· ≤ ·)).drop (d + 1)).toFinset

/-- Matrix $B(n, d)$ of size $2^n \times \binom{n}{> d}$ (Construction 4). -/
@[expose]
def constr4Matrix (n d : ℕ) :
    Matrix (Finset (Fin n)) {S : Finset (Fin n) // d < S.card} ℝ :=
  Matrix.of fun S T ↦
    if S ⊆ T.1 ∧ tailAfter d T.1 ⊆ S then (-1 : ℝ) ^ (S.card + T.1.card) else 0

/-! ### Lemma 25 (§5): Integral Basis Matrix $\widehat{B}(n, d)$ -/

/-- Integral basis matrix $\widehat{B}(n, d)$ of size $(n+1) \times (n-d)$ with
$\widehat{B}_{i, k} = (-1)^{i-k} \binom{d+1}{i-k}$ for $k \le i$ and $0$ for $i < k$
(Lemma 25). -/
@[expose]
def symBasisMatrix (n d : ℕ) : Matrix (Fin (n + 1)) (Fin (n - d)) ℝ :=
  Matrix.of fun i k ↦
    if k.val ≤ i.val then
      (-1 : ℝ) ^ (i.val - k.val) * ((d + 1).choose (i.val - k.val) : ℝ)
    else 0

/-- Integer-valued version of $\widehat{B}(n, d)$ for lattice constructions. -/
@[expose]
def symBasisMatrixInt (n d : ℕ) : Matrix (Fin (n + 1)) (Fin (n - d)) ℤ :=
  Matrix.of fun i k ↦
    if k.val ≤ i.val then
      (-1 : ℤ) ^ (i.val - k.val) * ((d + 1).choose (i.val - k.val) : ℤ)
    else 0

lemma symBasisMatrix_eq_map_int (n d : ℕ) :
    symBasisMatrix n d = (symBasisMatrixInt n d).map (Int.cast : ℤ → ℝ) := by
  ext i k
  simp only [symBasisMatrix, symBasisMatrixInt, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

/-! ### Open Conjectures Stated in the Paper -/

/-- **Conjecture 1** (Barrington's conjecture [2]): $\mathrm{MAJORITY} \notin \mathrm{ACC}^0$. -/
abbrev Conjecture1 : Prop :=
  PaperLib.TorusPolynomial.BarringtonConjecture

/-- **Conjecture 5** ([4, Conjecture 5]): Any torus polynomial that $\frac{1}{20n}$-approximates
$\mathrm{MAJORITY}_n$ must have degree $\Omega(\sqrt{n / \log n})$. -/
@[expose]
def Conjecture5 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ P : MvPolynomial (Fin n) ℝ,
      IsTorusApprox P (1 / (20 * (n : ℝ))) (Cslib.majority n) →
      c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ (P.totalDegree : ℝ)

/-- **Conjecture 32** (§5.1): For any $n \ge 1$ and $0 \le d < n$, there is a nonzero integer vector
$\bar{\psi} \in \mathrm{nullspace}(\widehat{M}(n, d)) \cap \mathbb{Z}^{n+1}$ of minimum
$\ell^1$-norm with $\bar{\psi}_n = 1$. -/
@[expose]
def Conjecture32 : Prop :=
  ∀ n d : ℕ, 1 ≤ n → d < n →
    ∃ ψ : Fin (n + 1) → ℤ,
      ψ ≠ 0 ∧
      binomialMatrix n d *ᵥ (fun i ↦ (ψ i : ℝ)) = 0 ∧
      ψ ⟨n, Nat.lt_succ_self n⟩ = 1 ∧
      ∀ φ : Fin (n + 1) → ℤ,
        φ ≠ 0 →
        binomialMatrix n d *ᵥ (fun i ↦ (φ i : ℝ)) = 0 →
        l1Norm (fun i ↦ (ψ i : ℝ)) ≤ l1Norm (fun i ↦ (φ i : ℝ))

end Papers.lipics_itcs_2026_88

end
