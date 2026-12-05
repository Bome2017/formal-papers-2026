module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keevash, "On Kahn's flow conjecture",
   arXiv:2609.23595, https://arxiv.org/abs/2609.23595. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23595.Fourier
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Weighted Correlation Inequality on the Hypercube

Proof of the weighted correlation inequality for monotone Boolean functions and monotone antipodal
functions on the discrete hypercube $\Omega = 2^{[n]}$ (`Finset (Fin n)`), using the even–odd
Fourier kernel factorization, the weighted deficit identity, the common monomial flag, and
Courant–Fischer singular value bounds. All proofs use only standard Lean axioms.

## Main definitions
- `evenFamily`, `oddFamily`: the families $\mathcal{E}$ and $\mathcal{O}$ of even- and odd-sized
  subsets of $[n]$.
- `weightedKernel`: the matrix $K_{S, T} = 2\widehat{h_+}(S \triangle T)$ for
  $S \in \mathcal{E}$, $T \in \mathcal{O}$.
- `evenOrthoMatrix`, `oddOrthoMatrix`, `posDiagMatrix`: the matrices $V_{\mathcal{E}}$,
  $V_{\mathcal{O}}$, and $D = \mathrm{diag}(h_+(x) : x \in \mathcal{A})$.
- `weightedSubspaceE`, `weightedSubspaceO`, `restrictedMonomial`, `commonFlagSubspace`: the
  subspaces $U, V, W_t \subseteq \mathbb{R}^{\mathcal{A}}$ and restricted monomials $m_x$.

## Main results
- `evenOrthoMatrix_transpose_mul`, `evenOrthoMatrix_mul_transpose`,
  `oddOrthoMatrix_transpose_mul`, `oddOrthoMatrix_mul_transpose`,
  `weightedKernel_eq_mul_diag_mul`, `weightedKernel_block_frobenius_diff`: orthogonality,
  factorization $K = V_{\mathcal{E}}^{\mathsf{T}} D V_{\mathcal{O}}$, and block Frobenius norm
  difference.
- `weighted_deficit_eq`: exact identity for
  $2^n(\mathrm{Cov}(f, h_+^2) - \frac{1}{4}\mathcal{E}_h(f))$.
- `restrictedMonomial_mem_inter`, `linearIndependent_restrictedMonomial`,
  `posPart_ge_of_restrictedMonomial_ne_zero`, `commonFlagSubspace_le_inter`,
  `finrank_commonFlagSubspace`, `mem_commonFlagSubspace_support`: common monomial flag properties.
- `common_flag_bound`: singular-value lower bound on the off-support block Frobenius norm of $K$.
- `weighted_corr_boolean`: the weighted correlation inequality
  $\frac{1}{4}\mathcal{E}_h(f) \le \mathrm{Cov}(f, h_+^2)$.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_23595

open scoped BigOperators Matrix InnerProductSpace

variable {n : ℕ}

/-! ### Core Definitions -/

/-- The family $\mathcal{E} = \{S \subseteq [n] : |S| \text{ even}\}$. -/
def evenFamily (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S => Even S.card

lemma evenFamily_def (n : ℕ) :
    evenFamily n = Finset.univ.filter fun S => Even S.card := by rfl

@[simp]
lemma mem_evenFamily {S : Finset (Fin n)} : S ∈ evenFamily n ↔ Even S.card := by
  simp [evenFamily_def]

/-- The family $\mathcal{O} = \{S \subseteq [n] : |S| \text{ odd}\}$. -/
def oddFamily (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S => Odd S.card

lemma oddFamily_def (n : ℕ) :
    oddFamily n = Finset.univ.filter fun S => Odd S.card := by rfl

@[simp]
lemma mem_oddFamily {S : Finset (Fin n)} : S ∈ oddFamily n ↔ Odd S.card := by
  simp [oddFamily_def]

/-- The $\mathcal{E} \times \mathcal{O}$ Fourier kernel matrix
$K_{S, T} = 2\widehat{h_+}(S \triangle T)$. -/
def weightedKernel {n : ℕ} (h : Finset (Fin n) → ℝ) :
    Matrix {S // S ∈ evenFamily n} {T // T ∈ oddFamily n} ℝ :=
  Matrix.of fun S T => 2 * fourierCoeff (posPart h) (symmDiff S.1 T.1)

lemma weightedKernel_def (h : Finset (Fin n) → ℝ) :
    weightedKernel h =
      Matrix.of fun S T => 2 * fourierCoeff (posPart h) (symmDiff S.1 T.1) := by rfl

@[simp]
lemma weightedKernel_apply (h : Finset (Fin n) → ℝ)
    (S : {S // S ∈ evenFamily n}) (T : {T // T ∈ oddFamily n}) :
    weightedKernel h S T = 2 * fourierCoeff (posPart h) (symmDiff S.1 T.1) := by rfl

/-- The rescaled even Walsh–Hadamard block
$V_{\mathcal{E}} = \sqrt{2}\, H_{\mathcal{A}, \mathcal{E}}$. -/
def evenOrthoMatrix {n : ℕ} (A : Finset (Finset (Fin n))) :
    Matrix {x // x ∈ A} {S // S ∈ evenFamily n} ℝ :=
  Matrix.of fun x S => Real.sqrt 2 * hadamardMatrix n x.1 S.1

lemma evenOrthoMatrix_def (A : Finset (Finset (Fin n))) :
    evenOrthoMatrix A =
      Matrix.of fun x S => Real.sqrt 2 * hadamardMatrix n x.1 S.1 := by rfl

@[simp]
lemma evenOrthoMatrix_apply (A : Finset (Finset (Fin n)))
    (x : {x // x ∈ A}) (S : {S // S ∈ evenFamily n}) :
    evenOrthoMatrix A x S = Real.sqrt 2 * hadamardMatrix n x.1 S.1 := by rfl

/-- The rescaled odd Walsh–Hadamard block
$V_{\mathcal{O}} = \sqrt{2}\, H_{\mathcal{A}, \mathcal{O}}$. -/
def oddOrthoMatrix {n : ℕ} (A : Finset (Finset (Fin n))) :
    Matrix {x // x ∈ A} {T // T ∈ oddFamily n} ℝ :=
  Matrix.of fun x T => Real.sqrt 2 * hadamardMatrix n x.1 T.1

lemma oddOrthoMatrix_def (A : Finset (Finset (Fin n))) :
    oddOrthoMatrix A =
      Matrix.of fun x T => Real.sqrt 2 * hadamardMatrix n x.1 T.1 := by rfl

@[simp]
lemma oddOrthoMatrix_apply (A : Finset (Finset (Fin n)))
    (x : {x // x ∈ A}) (T : {T // T ∈ oddFamily n}) :
    oddOrthoMatrix A x T = Real.sqrt 2 * hadamardMatrix n x.1 T.1 := by rfl

/-- The diagonal matrix $D = \mathrm{diag}(h_+(x) : x \in \mathcal{A})$. -/
def posDiagMatrix {n : ℕ} (A : Finset (Finset (Fin n))) (h : Finset (Fin n) → ℝ) :
    Matrix {x // x ∈ A} {x // x ∈ A} ℝ :=
  Matrix.diagonal fun x => posPart h x.1

lemma posDiagMatrix_def (A : Finset (Finset (Fin n))) (h : Finset (Fin n) → ℝ) :
    posDiagMatrix A h = Matrix.diagonal fun x => posPart h x.1 := by rfl

@[simp]
lemma posDiagMatrix_apply (A : Finset (Finset (Fin n))) (h : Finset (Fin n) → ℝ)
    (x y : {x // x ∈ A}) :
    posDiagMatrix A h x y = if x = y then posPart h x.1 else 0 := by
  simp [posDiagMatrix_def, Matrix.diagonal_apply]

/-- The subspace
$U = \mathrm{span}\{V_{\mathcal{E}} e_S : S \in \mathcal{E} \setminus \mathcal{F}\}$
in $\mathbb{R}^{\mathcal{A}}$. -/
def weightedSubspaceE {n : ℕ} (A F : Finset (Finset (Fin n))) :
    Submodule ℝ (EuclideanSpace ℝ {x // x ∈ A}) :=
  Submodule.span ℝ
    (Set.range fun S : {S // S ∈ evenFamily n \ F} =>
      WithLp.toLp 2 fun x : {x // x ∈ A} =>
        evenOrthoMatrix A x ⟨S.1, (Finset.mem_sdiff.mp S.2).1⟩)

lemma weightedSubspaceE_def (A F : Finset (Finset (Fin n))) :
    weightedSubspaceE A F =
      Submodule.span ℝ
        (Set.range fun S : {S // S ∈ evenFamily n \ F} =>
          WithLp.toLp 2 fun x : {x // x ∈ A} =>
            evenOrthoMatrix A x ⟨S.1, (Finset.mem_sdiff.mp S.2).1⟩) := by rfl

/-- The subspace
$V = \mathrm{span}\{V_{\mathcal{O}} e_T : T \in \mathcal{O} \setminus \mathcal{F}\}$
in $\mathbb{R}^{\mathcal{A}}$. -/
def weightedSubspaceO {n : ℕ} (A F : Finset (Finset (Fin n))) :
    Submodule ℝ (EuclideanSpace ℝ {x // x ∈ A}) :=
  Submodule.span ℝ
    (Set.range fun T : {T // T ∈ oddFamily n \ F} =>
      WithLp.toLp 2 fun x : {x // x ∈ A} =>
        oddOrthoMatrix A x ⟨T.1, (Finset.mem_sdiff.mp T.2).1⟩)

lemma weightedSubspaceO_def (A F : Finset (Finset (Fin n))) :
    weightedSubspaceO A F =
      Submodule.span ℝ
        (Set.range fun T : {T // T ∈ oddFamily n \ F} =>
          WithLp.toLp 2 fun x : {x // x ∈ A} =>
            oddOrthoMatrix A x ⟨T.1, (Finset.mem_sdiff.mp T.2).1⟩) := by rfl

/-- The restricted monomial vector $m_x = M_x|_{\mathcal{A}} \in \mathbb{R}^{\mathcal{A}}$. -/
def restrictedMonomial {n : ℕ} (A : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    EuclideanSpace ℝ {z // z ∈ A} :=
  WithLp.toLp 2 fun z => monomial x z.1

lemma restrictedMonomial_def (A : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    restrictedMonomial A x = WithLp.toLp 2 fun z => monomial x z.1 := by rfl

@[simp]
lemma restrictedMonomial_apply (A : Finset (Finset (Fin n))) (x : Finset (Fin n))
    (z : {z // z ∈ A}) :
    (restrictedMonomial A x).ofLp z = monomial x z.1 := by rfl

/-- The flag subspace
$W_t = \mathrm{span}\{m_x : x \in \mathcal{A} \setminus \mathcal{F},\, h_+(x) \ge t\}$
in $\mathbb{R}^{\mathcal{A}}$. -/
def commonFlagSubspace {n : ℕ} (A F : Finset (Finset (Fin n)))
    (h : Finset (Fin n) → ℝ) (t : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ {z // z ∈ A}) :=
  Submodule.span ℝ
    (Set.range fun x : {x // x ∈ (A \ F).filter fun y => t ≤ posPart h y} =>
      restrictedMonomial A x.1)

lemma commonFlagSubspace_def (A F : Finset (Finset (Fin n)))
    (h : Finset (Fin n) → ℝ) (t : ℝ) :
    commonFlagSubspace A F h t =
      Submodule.span ℝ
        (Set.range fun x : {x // x ∈ (A \ F).filter fun y => t ≤ posPart h y} =>
          restrictedMonomial A x.1) := by rfl

/-! ### Private Parity and Antipodality Helpers -/

private lemma two_pow_pos' (m : ℕ) : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
private lemma two_pow_ne_zero' (m : ℕ) : (2 : ℝ) ^ m ≠ 0 := ne_of_gt (two_pow_pos' m)

private lemma card_symmDiff_add_two_mul_inter' (S T : Finset (Fin n)) :
    (symmDiff S T).card + 2 * (S ∩ T).card = S.card + T.card := by
  have hS := Finset.card_sdiff_add_card_inter S T
  have hT : (T \ S).card + (S ∩ T).card = T.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter T S
  have hU : (symmDiff S T).card = (S \ T).card + (T \ S).card :=
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  omega

private lemma even_card_symmDiff_iff (S T : Finset (Fin n)) :
    Even (symmDiff S T).card ↔ (Even S.card ↔ Even T.card) := by
  have h := card_symmDiff_add_two_mul_inter' S T
  simp only [Nat.even_iff] at *
  omega

private lemma odd_card_symmDiff_iff (S T : Finset (Fin n)) :
    Odd (symmDiff S T).card ↔ (Even S.card ∧ Odd T.card ∨ Odd S.card ∧ Even T.card) := by
  have h := card_symmDiff_add_two_mul_inter' S T
  simp only [Nat.odd_iff, Nat.even_iff] at *
  omega

private lemma symmDiff_singleton_card_parity (S : Finset (Fin n)) (i : Fin n) :
    Even (symmDiff S {i}).card ↔ Odd S.card := by
  rw [even_card_symmDiff_iff, Finset.card_singleton]
  simp only [Nat.even_iff, Nat.odd_iff]
  omega

private lemma posPart_eq_zero_of_notMem {A : Finset (Finset (Fin n))} {h : Finset (Fin n) → ℝ}
    (hPA : ∀ x, 0 < h x → x ∈ A) {x : Finset (Fin n)} (hx : x ∉ A) :
    posPart h x = 0 := by
  rw [posPart_apply, max_eq_right]
  by_contra hpos
  exact hx (hPA x (lt_of_not_ge hpos))

private lemma disjoint_evenFamily_oddFamily : Disjoint (evenFamily n) (oddFamily n) := by
  rw [Finset.disjoint_left]
  intro S hE hO
  rw [mem_evenFamily] at hE
  rw [mem_oddFamily] at hO
  exact (Nat.not_odd_iff_even.mpr hE) hO

private lemma evenFamily_union_oddFamily : evenFamily n ∪ oddFamily n = Finset.univ := by
  ext S
  simp only [Finset.mem_union, mem_evenFamily, mem_oddFamily, Finset.mem_univ, iff_true]
  exact Nat.even_or_odd S.card

private lemma sum_over_antipodal_of_even {A : Finset (Finset (Fin n))}
    (hA_ant : ∀ x : Finset (Fin n), x ∈ A ↔ xᶜ ∉ A)
    {U : Finset (Fin n)} (hU : Even U.card) :
    2 * ∑ x ∈ A, chi U x = ∑ x : Finset (Fin n), chi U x := by
  have hcompl : ∑ x ∈ Aᶜ, chi U x = ∑ x ∈ A, chi U x := by
    refine Finset.sum_bij (fun x _ => xᶜ)
      (fun x hx => by
        rw [Finset.mem_compl] at hx
        exact (hA_ant xᶜ).mpr (by simpa using hx))
      (fun _ _ _ _ h => compl_injective h)
      (fun x hx => ⟨xᶜ, Finset.mem_compl.mpr ((hA_ant x).mp hx), compl_compl x⟩)
      (fun x _ => by rw [chi_compl_right, Even.neg_one_pow hU, one_mul])
  have hpart := Finset.sum_add_sum_compl A (fun x => chi U x)
  linarith

private lemma ortho_scale_sq (m : ℕ) :
    (Real.sqrt 2 * (Real.sqrt ((2 : ℝ) ^ m))⁻¹) *
      (Real.sqrt 2 * (Real.sqrt ((2 : ℝ) ^ m))⁻¹) = 2 / (2 : ℝ) ^ m := by
  have h1 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : (Real.sqrt ((2 : ℝ) ^ m))⁻¹ * (Real.sqrt ((2 : ℝ) ^ m))⁻¹ = ((2 : ℝ) ^ m)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (le_of_lt (two_pow_pos' m))]
  calc
    (Real.sqrt 2 * (Real.sqrt ((2 : ℝ) ^ m))⁻¹) *
        (Real.sqrt 2 * (Real.sqrt ((2 : ℝ) ^ m))⁻¹)
        = (Real.sqrt 2 * Real.sqrt 2) *
          ((Real.sqrt ((2 : ℝ) ^ m))⁻¹ * (Real.sqrt ((2 : ℝ) ^ m))⁻¹) := by ring
    _ = 2 * ((2 : ℝ) ^ m)⁻¹ := by rw [h1, h2]
    _ = 2 / (2 : ℝ) ^ m := by rw [div_eq_mul_inv]

/-! ### Cardinalities and Matrix Factorization -/

/-- For $n > 0$, $|\mathcal{E}| = 2^{n-1}$. -/
lemma card_evenFamily (hn : 0 < n) : (evenFamily n).card = 2 ^ (n - 1) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hbij : (evenFamily n).card = (oddFamily n).card := by
    refine Finset.card_bij (fun S _ => symmDiff S {i₀})
      (fun S hS => by
        rw [mem_oddFamily, ← Nat.not_even_iff_odd, symmDiff_singleton_card_parity,
          Nat.not_odd_iff_even]
        exact mem_evenFamily.mp hS)
      (fun _ _ _ _ h => by simpa using congrArg (fun T => symmDiff T {i₀}) h)
      (fun T hT => ⟨symmDiff T {i₀},
        mem_evenFamily.mpr ((symmDiff_singleton_card_parity T i₀).mpr (mem_oddFamily.mp hT)),
        symmDiff_symmDiff_cancel_right {i₀} T⟩)
  have hsum : (evenFamily n).card + (oddFamily n).card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint disjoint_evenFamily_oddFamily,
      evenFamily_union_oddFamily, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  omega

/-- For $n > 0$, $|\mathcal{O}| = 2^{n-1}$. -/
lemma card_oddFamily (hn : 0 < n) : (oddFamily n).card = 2 ^ (n - 1) := by
  have hsum : (evenFamily n).card + (oddFamily n).card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint disjoint_evenFamily_oddFamily,
      evenFamily_union_oddFamily, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  have hE := card_evenFamily hn
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  omega

/-- Every antipodal family $\mathcal{A} \subseteq 2^{[n]}$ for $n > 0$ has cardinality $2^{n-1}$. -/
lemma card_antipodal {A : Finset (Finset (Fin n))} (hn : 0 < n)
    (hA_ant : ∀ x : Finset (Fin n), x ∈ A ↔ xᶜ ∉ A) :
    A.card = 2 ^ (n - 1) := by
  have hcompl : A.card = Aᶜ.card := by
    refine Finset.card_bij (fun x _ => xᶜ)
      (fun x hx => Finset.mem_compl.mpr ((hA_ant x).mp hx))
      (fun _ _ _ _ h => compl_injective h)
      (fun x hx => ⟨xᶜ, (hA_ant xᶜ).mpr (by simpa using Finset.mem_compl.mp hx), compl_compl x⟩)
  have hsum : A.card + Aᶜ.card = 2 ^ n := by
    rw [Finset.card_add_card_compl, Fintype.card_finset, Fintype.card_fin]
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  omega

private lemma hadamard_block_transpose_mul {A B : Finset (Finset (Fin n))}
    (hA_ant : ∀ x : Finset (Fin n), x ∈ A ↔ xᶜ ∉ A)
    (hB_par : ∀ S T, S ∈ B → T ∈ B → Even (symmDiff S T).card) :
    (Matrix.of fun (x : {x // x ∈ A}) (S : {S // S ∈ B}) =>
      Real.sqrt 2 * hadamardMatrix n x.1 S.1)ᵀ *
    (Matrix.of fun (x : {x // x ∈ A}) (S : {S // S ∈ B}) =>
      Real.sqrt 2 * hadamardMatrix n x.1 S.1) = 1 := by
  ext S₁ S₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hadamardMatrix_apply,
    Matrix.one_apply]
  have hterm : ∀ x : {x // x ∈ A},
      Real.sqrt 2 * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * chi S₁.1 x.1) *
        (Real.sqrt 2 * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * chi S₂.1 x.1)) =
      (2 / (2 : ℝ) ^ n) * chi (symmDiff S₁.1 S₂.1) x.1 := fun x => by
    rw [chi_symmDiff_left, ← ortho_scale_sq n]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort A (fun x => chi (symmDiff S₁.1 S₂.1) x)]
  have heven := hB_par S₁.1 S₂.1 S₁.2 S₂.2
  have hsum := sum_over_antipodal_of_even hA_ant heven
  have hexp : (2 / (2 : ℝ) ^ n) * ∑ x ∈ A, chi (symmDiff S₁.1 S₂.1) x =
      expect (chi (symmDiff S₁.1 S₂.1)) := by
    rw [expect_def, ← hsum]; ring
  rw [hexp, expect_chi]
  have hiff : symmDiff S₁.1 S₂.1 = ∅ ↔ S₁ = S₂ := by
    rw [← Finset.bot_eq_empty, symmDiff_eq_bot, Subtype.ext_iff]
  simp [hiff]

private lemma mul_transpose_of_transpose_mul {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β ℝ)
    (hcard : Fintype.card α = Fintype.card β) (hM : Mᵀ * M = 1) :
    M * Mᵀ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).mpr hM

/-- The columns of $V_{\mathcal{E}}$ are orthonormal:
$V_{\mathcal{E}}^{\mathsf{T}} V_{\mathcal{E}} = I$. -/
theorem evenOrthoMatrix_transpose_mul {A : Finset (Finset (Fin n))}
    (hA_ant : ∀ x : Finset (Fin n), x ∈ A ↔ xᶜ ∉ A) :
    (evenOrthoMatrix A)ᵀ * evenOrthoMatrix A = 1 := by
  rw [evenOrthoMatrix_def]
  exact hadamard_block_transpose_mul hA_ant fun S T hS hT =>
    (even_card_symmDiff_iff S T).mpr ⟨fun _ => mem_evenFamily.mp hT, fun _ => mem_evenFamily.mp hS⟩

/-- The rows of $V_{\mathcal{E}}$ are orthonormal:
$V_{\mathcal{E}} V_{\mathcal{E}}^{\mathsf{T}} = I$. -/
theorem evenOrthoMatrix_mul_transpose {A : Finset (Finset (Fin n))} (hn : 0 < n)
    (hA_ant : ∀ x : Finset (Fin n), x ∈ A ↔ xᶜ ∉ A) :
    evenOrthoMatrix A * (evenOrthoMatrix A)ᵀ = 1 := by
  refine mul_transpose_of_transpose_mul (evenOrthoMatrix A) ?_
    (evenOrthoMatrix_transpose_mul hA_ant)
  rw [Fintype.card_coe, Fintype.card_coe, card_antipodal hn hA_ant, card_evenFamily hn]

/-- The columns of $V_{\mathcal{O}}$ are orthonormal:
$V_{\mathcal{O}}^{\mathsf{T}} V_{\mathcal{O}} = I$. -/
theorem oddOrthoMatrix_transpose_mul {A : Finset (Finset (Fin n))}
    (hA_ant : ∀ x : Finset (Fin n), x ∈ A ↔ xᶜ ∉ A) :
    (oddOrthoMatrix A)ᵀ * oddOrthoMatrix A = 1 := by
  rw [oddOrthoMatrix_def]
  exact hadamard_block_transpose_mul hA_ant fun S T hS hT =>
    (even_card_symmDiff_iff S T).mpr
      ⟨fun h => (Nat.not_odd_iff_even.mpr h (mem_oddFamily.mp hS)).elim,
        fun h => (Nat.not_odd_iff_even.mpr h (mem_oddFamily.mp hT)).elim⟩

/-- The rows of $V_{\mathcal{O}}$ are orthonormal:
$V_{\mathcal{O}} V_{\mathcal{O}}^{\mathsf{T}} = I$. -/
theorem oddOrthoMatrix_mul_transpose {A : Finset (Finset (Fin n))} (hn : 0 < n)
    (hA_ant : ∀ x : Finset (Fin n), x ∈ A ↔ xᶜ ∉ A) :
    oddOrthoMatrix A * (oddOrthoMatrix A)ᵀ = 1 := by
  refine mul_transpose_of_transpose_mul (oddOrthoMatrix A) ?_
    (oddOrthoMatrix_transpose_mul hA_ant)
  rw [Fintype.card_coe, Fintype.card_coe, card_antipodal hn hA_ant, card_oddFamily hn]

/-- The kernel matrix factors as $K = V_{\mathcal{E}}^{\mathsf{T}} D V_{\mathcal{O}}$. -/
theorem weightedKernel_eq_mul_diag_mul {A : Finset (Finset (Fin n))}
    {h : Finset (Fin n) → ℝ} (hPA : ∀ x, 0 < h x → x ∈ A) :
    weightedKernel h = (evenOrthoMatrix A)ᵀ * posDiagMatrix A h * oddOrthoMatrix A := by
  ext S T
  simp only [weightedKernel_apply, Matrix.mul_apply, Matrix.transpose_apply, evenOrthoMatrix_apply,
    oddOrthoMatrix_apply, posDiagMatrix_apply, hadamardMatrix_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hterm : ∀ x : {x // x ∈ A},
      Real.sqrt 2 * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * chi S.1 x.1) * posPart h x.1 *
        (Real.sqrt 2 * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * chi T.1 x.1)) =
      (2 / (2 : ℝ) ^ n) * (posPart h x.1 * chi (symmDiff S.1 T.1) x.1) := fun x => by
    rw [chi_symmDiff_left, ← ortho_scale_sq n]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort A (fun x => posPart h x * chi (symmDiff S.1 T.1) x)]
  have hsum : ∑ x ∈ A, posPart h x * chi (symmDiff S.1 T.1) x =
      ∑ x : Finset (Fin n), posPart h x * chi (symmDiff S.1 T.1) x := by
    refine Finset.sum_subset (Finset.subset_univ A) fun x _ hx => ?_
    rw [posPart_eq_zero_of_notMem hPA hx, zero_mul]
  rw [hsum, fourierCoeff_def, expect_def]; ring

private lemma sum_posPart_sq_on_antipodal {A : Finset (Finset (Fin n))} {h : Finset (Fin n) → ℝ}
    (hh_ant : IsAntipodal h) (hPA : ∀ x, 0 < h x → x ∈ A) :
    (2 / (2 : ℝ) ^ n) * ∑ x ∈ A, posPart h x ^ 2 = expect (fun x => h x ^ 2) := by
  have hsum : ∑ x ∈ A, posPart h x ^ 2 = ∑ x : Finset (Fin n), posPart h x ^ 2 := by
    refine Finset.sum_subset (Finset.subset_univ A) fun x _ hx => ?_
    rw [posPart_eq_zero_of_notMem hPA hx, zero_pow two_ne_zero]
  rw [hh_ant.expect_sq_eq_two_mul_expect_posPart_sq, expect_def, hsum]; ring

private lemma weightedKernel_row_sq_sum {A : Finset (Finset (Fin n))} {h : Finset (Fin n) → ℝ}
    (hn : 0 < n) (hA_ant : ∀ x : Finset (Fin n), x ∈ A ↔ xᶜ ∉ A)
    (hh_ant : IsAntipodal h) (hPA : ∀ x, 0 < h x → x ∈ A)
    (S : Finset (Fin n)) (hS : S ∈ evenFamily n) :
    ∑ T ∈ oddFamily n, (2 * fourierCoeff (posPart h) (symmDiff S T)) ^ 2 =
      expect (fun x => h x ^ 2) := by
  have hK := weightedKernel_eq_mul_diag_mul hPA
  have hKK : weightedKernel h * (weightedKernel h)ᵀ =
      (evenOrthoMatrix A)ᵀ * (posDiagMatrix A h * posDiagMatrix A h) * evenOrthoMatrix A := by
    rw [hK, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      posDiagMatrix_def, Matrix.diagonal_transpose]
    have hO := oddOrthoMatrix_mul_transpose hn hA_ant
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (oddOrthoMatrix A) (oddOrthoMatrix A)ᵀ, hO, Matrix.one_mul]
  have hentry := congrFun (congrFun hKK ⟨S, hS⟩) ⟨S, hS⟩
  have hlhs : (weightedKernel h * (weightedKernel h)ᵀ) ⟨S, hS⟩ ⟨S, hS⟩ =
      ∑ T ∈ oddFamily n, (2 * fourierCoeff (posPart h) (symmDiff S T)) ^ 2 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, weightedKernel_apply, ← sq]
    exact Finset.sum_coe_sort (oddFamily n)
      (fun T => (2 * fourierCoeff (posPart h) (symmDiff S T)) ^ 2)
  rw [hlhs] at hentry
  rw [hentry, posDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, evenOrthoMatrix_apply, hadamardMatrix_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hterm : ∀ x : {x // x ∈ A},
      Real.sqrt 2 * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * chi S x.1) * (posPart h x.1 * posPart h x.1) *
        (Real.sqrt 2 * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * chi S x.1)) =
      (2 / (2 : ℝ) ^ n) * posPart h x.1 ^ 2 := fun x => by
    have hchi := chi_sq S x.1
    have hsc := ortho_scale_sq n
    calc
      Real.sqrt 2 * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * chi S x.1) * (posPart h x.1 * posPart h x.1) *
          (Real.sqrt 2 * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * chi S x.1))
          = ((Real.sqrt 2 * (Real.sqrt ((2 : ℝ) ^ n))⁻¹) *
            (Real.sqrt 2 * (Real.sqrt ((2 : ℝ) ^ n))⁻¹)) *
            (chi S x.1 ^ 2) * posPart h x.1 ^ 2 := by ring
      _ = (2 / (2 : ℝ) ^ n) * posPart h x.1 ^ 2 := by rw [hsc, hchi, mul_one]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort A (fun x => posPart h x ^ 2)]
  exact sum_posPart_sq_on_antipodal hh_ant hPA

private lemma weightedKernel_col_sq_sum {A : Finset (Finset (Fin n))} {h : Finset (Fin n) → ℝ}
    (hn : 0 < n) (hA_ant : ∀ x : Finset (Fin n), x ∈ A ↔ xᶜ ∉ A)
    (hh_ant : IsAntipodal h) (hPA : ∀ x, 0 < h x → x ∈ A)
    (T : Finset (Fin n)) (hT : T ∈ oddFamily n) :
    ∑ S ∈ evenFamily n, (2 * fourierCoeff (posPart h) (symmDiff S T)) ^ 2 =
      expect (fun x => h x ^ 2) := by
  have hK := weightedKernel_eq_mul_diag_mul hPA
  have hKK : (weightedKernel h)ᵀ * weightedKernel h =
      (oddOrthoMatrix A)ᵀ * (posDiagMatrix A h * posDiagMatrix A h) * oddOrthoMatrix A := by
    rw [hK, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      posDiagMatrix_def, Matrix.diagonal_transpose]
    have hE := evenOrthoMatrix_mul_transpose hn hA_ant
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (evenOrthoMatrix A) (evenOrthoMatrix A)ᵀ, hE, Matrix.one_mul]
  have hentry := congrFun (congrFun hKK ⟨T, hT⟩) ⟨T, hT⟩
  have hlhs : ((weightedKernel h)ᵀ * weightedKernel h) ⟨T, hT⟩ ⟨T, hT⟩ =
      ∑ S ∈ evenFamily n, (2 * fourierCoeff (posPart h) (symmDiff S T)) ^ 2 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, weightedKernel_apply, ← sq]
    exact Finset.sum_coe_sort (evenFamily n)
      (fun S => (2 * fourierCoeff (posPart h) (symmDiff S T)) ^ 2)
  rw [hlhs] at hentry
  rw [hentry, posDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, oddOrthoMatrix_apply, hadamardMatrix_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hterm : ∀ x : {x // x ∈ A},
      Real.sqrt 2 * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * chi T x.1) * (posPart h x.1 * posPart h x.1) *
        (Real.sqrt 2 * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * chi T x.1)) =
      (2 / (2 : ℝ) ^ n) * posPart h x.1 ^ 2 := fun x => by
    have hchi := chi_sq T x.1
    have hsc := ortho_scale_sq n
    calc
      Real.sqrt 2 * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * chi T x.1) * (posPart h x.1 * posPart h x.1) *
          (Real.sqrt 2 * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * chi T x.1))
          = ((Real.sqrt 2 * (Real.sqrt ((2 : ℝ) ^ n))⁻¹) *
            (Real.sqrt 2 * (Real.sqrt ((2 : ℝ) ^ n))⁻¹)) *
            (chi T x.1 ^ 2) * posPart h x.1 ^ 2 := by ring
      _ = (2 / (2 : ℝ) ^ n) * posPart h x.1 ^ 2 := by rw [hsc, hchi, mul_one]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort A (fun x => posPart h x ^ 2)]
  exact sum_posPart_sq_on_antipodal hh_ant hPA

/-- Block Frobenius norm difference identity for the weighted Fourier kernel $K$. -/
theorem weightedKernel_block_frobenius_diff {A : Finset (Finset (Fin n))}
    {h : Finset (Fin n) → ℝ} (hn : 0 < n)
    (hA_ant : ∀ x : Finset (Fin n), x ∈ A ↔ xᶜ ∉ A)
    (hh_ant : IsAntipodal h) (hPA : ∀ x, 0 < h x → x ∈ A)
    (F : Finset (Finset (Fin n))) :
    (∑ S ∈ evenFamily n \ F, ∑ T ∈ oddFamily n \ F,
        (2 * fourierCoeff (posPart h) (symmDiff S T)) ^ 2) -
      (∑ S ∈ F ∩ evenFamily n, ∑ T ∈ F ∩ oddFamily n,
        (2 * fourierCoeff (posPart h) (symmDiff S T)) ^ 2) =
      (((2 : ℝ) ^ n - 2 * (F.card : ℝ)) / 2) * expect (fun x => h x ^ 2) := by
  let g : Finset (Fin n) → Finset (Fin n) → ℝ :=
    fun S T => (2 * fourierCoeff (posPart h) (symmDiff S T)) ^ 2
  set E₁ := evenFamily n \ F
  set E₂ := F ∩ evenFamily n
  set O₁ := oddFamily n \ F
  set O₂ := F ∩ oddFamily n
  set ρ := expect (fun x => h x ^ 2)
  have hE_union : E₁ ∪ E₂ = evenFamily n := by
    ext S; simp only [E₁, E₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hE_disj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]; intro S h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hO_union : O₁ ∪ O₂ = oddFamily n := by
    ext T; simp only [O₁, O₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hO_disj : Disjoint O₁ O₂ := by
    rw [Finset.disjoint_left]; intro T h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hrow : ∀ E' : Finset (Finset (Fin n)), E' ⊆ evenFamily n →
      (∑ S ∈ E', ∑ T ∈ O₁, g S T) + (∑ S ∈ E', ∑ T ∈ O₂, g S T) = (E'.card : ℝ) * ρ := by
    intro E' hE'
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ S ∈ E', (∑ T ∈ O₁, g S T) + (∑ T ∈ O₂, g S T) = ρ := fun S hS => by
      rw [← Finset.sum_union hO_disj, hO_union]
      exact weightedKernel_row_sq_sum hn hA_ant hh_ant hPA S (hE' hS)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hcol : ∀ O' : Finset (Finset (Fin n)), O' ⊆ oddFamily n →
      (∑ S ∈ E₁, ∑ T ∈ O', g S T) + (∑ S ∈ E₂, ∑ T ∈ O', g S T) = (O'.card : ℝ) * ρ := by
    intro O' hO'
    rw [Finset.sum_comm (s := E₁), Finset.sum_comm (s := E₂), ← Finset.sum_add_distrib]
    have hinner : ∀ T ∈ O', (∑ S ∈ E₁, g S T) + (∑ S ∈ E₂, g S T) = ρ := fun T hT => by
      rw [← Finset.sum_union hE_disj, hE_union]
      exact weightedKernel_col_sq_sum hn hA_ant hh_ant hPA T (hO' hT)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have h1 := hrow E₁ Finset.sdiff_subset
  have h2 := hrow E₂ Finset.inter_subset_right
  have h3 := hcol O₁ Finset.sdiff_subset
  have h4 := hcol O₂ Finset.inter_subset_right
  have hcard2 : E₂.card + O₂.card = F.card := by
    rw [← Finset.card_union_of_disjoint
      (disjoint_evenFamily_oddFamily.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, evenFamily_union_oddFamily, Finset.inter_univ]
  have hcard1 : E₁.card + O₁.card + F.card = 2 ^ n := by
    have hEcard : E₁.card + E₂.card = (evenFamily n).card := by
      rw [← Finset.card_union_of_disjoint hE_disj, hE_union]
    have hOcard : O₁.card + O₂.card = (oddFamily n).card := by
      rw [← Finset.card_union_of_disjoint hO_disj, hO_union]
    have hEO : (evenFamily n).card + (oddFamily n).card = 2 ^ n := by
      rw [← Finset.card_union_of_disjoint disjoint_evenFamily_oddFamily,
        evenFamily_union_oddFamily, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    omega
  have hcard_real : (E₁.card : ℝ) + (O₁.card : ℝ) - (E₂.card : ℝ) - (O₂.card : ℝ) =
      (2 : ℝ) ^ n - 2 * (F.card : ℝ) := by
    have hc1 : (E₁.card : ℝ) + (O₁.card : ℝ) + (F.card : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast hcard1
    have hc2 : (E₂.card : ℝ) + (O₂.card : ℝ) = (F.card : ℝ) := by exact_mod_cast hcard2
    linarith
  change (∑ S ∈ E₁, ∑ T ∈ O₁, g S T) - (∑ S ∈ E₂, ∑ T ∈ O₂, g S T) =
    (((2 : ℝ) ^ n - 2 * (F.card : ℝ)) / 2) * ρ
  rw [← hcard_real]
  linarith

/-! ### Weighted Deficit Identity -/

private lemma fourierCoeff_antipodal_sq (h : Finset (Fin n) → ℝ) (hh_ant : IsAntipodal h)
    (T : Finset (Fin n)) :
    fourierCoeff h T ^ 2 =
      if Odd T.card then (2 * fourierCoeff (posPart h) T) ^ 2 else 0 := by
  rw [hh_ant.fourierCoeff_eq T]
  split_ifs with hodd
  · rw [Odd.neg_one_pow hodd]; ring
  · rw [Nat.not_odd_iff_even] at hodd; rw [Even.neg_one_pow hodd]; ring

private lemma sum_odd_fourierCoeff_posPart_sq (h : Finset (Fin n) → ℝ) (hh_ant : IsAntipodal h) :
    ∑ T ∈ oddFamily n, (2 * fourierCoeff (posPart h) T) ^ 2 = expect (fun x => h x ^ 2) := by
  rw [parseval, oddFamily_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun T _ => (fourierCoeff_antipodal_sq h hh_ant T).symm

private lemma sum_odd_pair_count (F : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ) :
    2 * ∑ T ∈ oddFamily n, c T * ((F.filter fun x => symmDiff x T ∈ F).card : ℝ) =
      4 * ∑ R ∈ F ∩ evenFamily n, ∑ S ∈ F ∩ oddFamily n, c (symmDiff R S) := by
  have h1 : ∑ T ∈ oddFamily n, c T * ((F.filter fun x => symmDiff x T ∈ F).card : ℝ) =
      ∑ x ∈ F, ∑ y ∈ F, if Odd (symmDiff x y).card then c (symmDiff x y) else 0 := by
    have hinner : ∀ T : Finset (Fin n),
        c T * ((F.filter fun x => symmDiff x T ∈ F).card : ℝ) =
          ∑ x ∈ F, if symmDiff x T ∈ F then c T else 0 := fun T => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [oddFamily_def, Finset.sum_filter]
    let e : Finset (Fin n) ≃ Finset (Fin n) :=
      Equiv.ofBijective (fun T => symmDiff x T)
        ⟨fun T₁ T₂ h => by
          have := congrArg (symmDiff x) h
          simpa [symmDiff_symmDiff_cancel_left] using this,
         fun y => ⟨symmDiff x y, symmDiff_symmDiff_cancel_left x y⟩⟩
    have hbij : ∑ T : Finset (Fin n),
          (if Odd T.card then if symmDiff x T ∈ F then c T else 0 else 0) =
        ∑ y : Finset (Fin n),
          (if y ∈ F then if Odd (symmDiff x y).card then c (symmDiff x y) else 0 else 0) := by
      refine Fintype.sum_equiv e _ _ fun T => ?_
      change (if Odd T.card then if symmDiff x T ∈ F then c T else 0 else 0) =
        if symmDiff x T ∈ F then if Odd (symmDiff x (symmDiff x T)).card then
          c (symmDiff x (symmDiff x T)) else 0 else 0
      rw [symmDiff_symmDiff_cancel_left]
      by_cases h1 : Odd T.card <;> by_cases h2 : symmDiff x T ∈ F <;> simp [h1, h2]
    rw [hbij, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y; simp
  rw [h1]
  have hF_union : (F ∩ evenFamily n) ∪ (F ∩ oddFamily n) = F := by
    rw [← Finset.inter_union_distrib_left, evenFamily_union_oddFamily, Finset.inter_univ]
  have hF_disj : Disjoint (F ∩ evenFamily n) (F ∩ oddFamily n) :=
    disjoint_evenFamily_oddFamily.mono Finset.inter_subset_right Finset.inter_subset_right
  have hsplit : ∀ f : Finset (Fin n) → ℝ,
      ∑ x ∈ F, f x = (∑ x ∈ F ∩ evenFamily n, f x) + ∑ x ∈ F ∩ oddFamily n, f x := fun f => by
    rw [← Finset.sum_union hF_disj, hF_union]
  have hEE : ∑ x ∈ F ∩ evenFamily n, ∑ y ∈ F ∩ evenFamily n,
      (if Odd (symmDiff x y).card then c (symmDiff x y) else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    have hev : Even (symmDiff x y).card :=
      (even_card_symmDiff_iff x y).mpr
        ⟨fun _ => mem_evenFamily.mp (Finset.mem_inter.mp hy).2,
          fun _ => mem_evenFamily.mp (Finset.mem_inter.mp hx).2⟩
    simp [Nat.not_odd_iff_even.mpr hev]
  have hOO : ∑ x ∈ F ∩ oddFamily n, ∑ y ∈ F ∩ oddFamily n,
      (if Odd (symmDiff x y).card then c (symmDiff x y) else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    have hev : Even (symmDiff x y).card :=
      (even_card_symmDiff_iff x y).mpr
        ⟨fun h => (Nat.not_odd_iff_even.mpr h (mem_oddFamily.mp (Finset.mem_inter.mp hx).2)).elim,
          fun h => (Nat.not_odd_iff_even.mpr h (mem_oddFamily.mp (Finset.mem_inter.mp hy).2)).elim⟩
    simp [Nat.not_odd_iff_even.mpr hev]
  have hEO : ∑ x ∈ F ∩ evenFamily n, ∑ y ∈ F ∩ oddFamily n,
      (if Odd (symmDiff x y).card then c (symmDiff x y) else 0) =
      ∑ x ∈ F ∩ evenFamily n, ∑ y ∈ F ∩ oddFamily n, c (symmDiff x y) := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    have hodd : Odd (symmDiff x y).card :=
      (odd_card_symmDiff_iff x y).mpr
        (Or.inl ⟨mem_evenFamily.mp (Finset.mem_inter.mp hx).2,
          mem_oddFamily.mp (Finset.mem_inter.mp hy).2⟩)
    simp [hodd]
  have hOE : ∑ x ∈ F ∩ oddFamily n, ∑ y ∈ F ∩ evenFamily n,
      (if Odd (symmDiff x y).card then c (symmDiff x y) else 0) =
      ∑ x ∈ F ∩ evenFamily n, ∑ y ∈ F ∩ oddFamily n, c (symmDiff x y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    rw [symmDiff_comm]
    have hodd : Odd (symmDiff x y).card :=
      (odd_card_symmDiff_iff x y).mpr
        (Or.inl ⟨mem_evenFamily.mp (Finset.mem_inter.mp hx).2,
          mem_oddFamily.mp (Finset.mem_inter.mp hy).2⟩)
    simp [hodd]
  rw [hsplit]
  simp_rw [hsplit (fun y => if Odd (symmDiff _ y).card then c (symmDiff _ y) else 0),
    Finset.sum_add_distrib, hEE, hOO, hEO, hOE]
  ring

/-- Exact weighted deficit identity expressing
$2^n(\mathrm{Cov}(f, h_+^2) - \frac{1}{4}\mathcal{E}_h(f))$ as the difference between the
off-support block Frobenius norm squared of $K$ and
$\sum_{x \in \mathcal{A} \setminus \mathcal{F}} h_+(x)^2$. -/
theorem weighted_deficit_eq {A : Finset (Finset (Fin n))}
    {f h : Finset (Fin n) → ℝ} (hn : 0 < n) (hf_bool : IsBoolValued f)
    (hh_ant : IsAntipodal h) (hA_ant : ∀ x : Finset (Fin n), x ∈ A ↔ xᶜ ∉ A)
    (hPA : ∀ x, 0 < h x → x ∈ A) :
    (2 : ℝ) ^ n * (cov f (fun x => posPart h x ^ 2) - (1 / 4 : ℝ) * energy h f) =
      (∑ S ∈ evenFamily n \ supportFamily f, ∑ T ∈ oddFamily n \ supportFamily f,
        (2 * fourierCoeff (posPart h) (symmDiff S T)) ^ 2) -
      ∑ x ∈ A \ supportFamily f, posPart h x ^ 2 := by
  set F := supportFamily f
  set ρ := expect (fun x => h x ^ 2)
  have hE : (2 : ℝ) ^ n * ((1 / 4 : ℝ) * energy h f) =
      ((F.card : ℝ) / 2) * ρ -
        ∑ R ∈ F ∩ evenFamily n, ∑ S ∈ F ∩ oddFamily n,
          (2 * fourierCoeff (posPart h) (symmDiff R S)) ^ 2 := by
    have hen : energy h f =
        ∑ T ∈ oddFamily n, (2 * fourierCoeff (posPart h) T) ^ 2 * flipEnergy 2 T f := by
      rw [energy_def, Finset.sum_filter, oddFamily_def, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [fourierCoeff_antipodal_sq h hh_ant T]
      by_cases hodd : Odd T.card
      · have hne : T ≠ ∅ := by
          rintro rfl
          exact (Nat.not_odd_iff_even.mpr Even.zero) hodd
        simp [hodd, hne]
      · simp [hodd]
    rw [hen, ← mul_assoc, Finset.mul_sum]
    have hterm : ∀ T ∈ oddFamily n,
        (2 : ℝ) ^ n * (1 / 4 : ℝ) *
            ((2 * fourierCoeff (posPart h) T) ^ 2 * flipEnergy 2 T f) =
          ((F.card : ℝ) / 2) * (2 * fourierCoeff (posPart h) T) ^ 2 -
            2 * (fourierCoeff (posPart h) T ^ 2 *
              ((F.filter fun x => symmDiff x T ∈ F).card : ℝ)) := by
      intro T _
      rw [flipEnergy_two_bool f hf_bool T]
      have hcard :
          ((Finset.univ.filter fun x => x ∈ F ∧ symmDiff x T ∉ F).card : ℝ) =
            (F.card : ℝ) - ((F.filter fun x => symmDiff x T ∈ F).card : ℝ) := by
        have h1 : Finset.univ.filter (fun x => x ∈ F ∧ symmDiff x T ∉ F) =
            F.filter (fun x => symmDiff x T ∉ F) := by
          ext x; simp [Finset.mem_filter]
        rw [h1]
        have hadd := Finset.card_filter_add_card_filter_not (s := F)
          (p := fun x => symmDiff x T ∈ F)
        have hadd' : ((F.filter fun x => symmDiff x T ∈ F).card : ℝ) +
            ((F.filter fun x => symmDiff x T ∉ F).card : ℝ) = (F.card : ℝ) := by
          exact_mod_cast hadd
        linarith
      change (2 : ℝ) ^ n * (1 / 4 : ℝ) *
          ((2 * fourierCoeff (posPart h) T) ^ 2 *
            (2 * ((Finset.univ.filter fun x => x ∈ F ∧ symmDiff x T ∉ F).card : ℝ) /
              (2 : ℝ) ^ n)) = _
      rw [hcard]
      have h2 := two_pow_ne_zero' n
      field_simp [h2]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_odd_fourierCoeff_posPart_sq h hh_ant,
      sum_odd_pair_count F (fun T => fourierCoeff (posPart h) T ^ 2)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  have hCov : (2 : ℝ) ^ n * cov f (fun x => posPart h x ^ 2) =
      (∑ x ∈ A ∩ F, posPart h x ^ 2) - ((F.card : ℝ) / 2) * ρ := by
    rw [cov_def, mul_sub]
    have h1 : (2 : ℝ) ^ n * expect (fun x => f x * posPart h x ^ 2) =
        ∑ x ∈ A ∩ F, posPart h x ^ 2 := by
      rw [expect_def, mul_div_cancel₀ _ (two_pow_ne_zero' n), hf_bool.eq_indicator_supportFamily]
      symm
      calc
        ∑ x ∈ A ∩ F, posPart h x ^ 2
            = ∑ x ∈ A ∩ F, indicator F x * posPart h x ^ 2 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [indicator_apply, (Finset.mem_inter.mp hx).2]
        _ = ∑ x : Finset (Fin n), indicator F x * posPart h x ^ 2 := by
          refine Finset.sum_subset (Finset.subset_univ (A ∩ F)) fun x _ hx => ?_
          rw [Finset.mem_inter] at hx
          by_cases hxF : x ∈ F
          · have hxA : x ∉ A := fun hA => hx ⟨hA, hxF⟩
            rw [posPart_eq_zero_of_notMem hPA hxA, zero_pow two_ne_zero, mul_zero]
          · simp [indicator_apply, hxF]
    have h2 : (2 : ℝ) ^ n * (expect f * expect (fun x => posPart h x ^ 2)) =
        ((F.card : ℝ) / 2) * ρ := by
      rw [hf_bool.eq_indicator_supportFamily, expect_indicator]
      have hρ : ρ = 2 * expect (fun x => posPart h x ^ 2) :=
        hh_ant.expect_sq_eq_two_mul_expect_posPart_sq
      have h2n := two_pow_ne_zero' n
      have hcancel : (2 : ℝ) ^ n * ((F.card : ℝ) / (2 : ℝ) ^ n *
          expect (fun x => posPart h x ^ 2)) =
          (F.card : ℝ) * expect (fun x => posPart h x ^ 2) := by
        rw [← mul_assoc, mul_div_cancel₀ _ h2n]
      change (2 : ℝ) ^ n * ((F.card : ℝ) / (2 : ℝ) ^ n *
        expect (fun x => posPart h x ^ 2)) = ((F.card : ℝ) / 2) * ρ
      rw [hcancel, hρ]
      ring
    rw [h1, h2]
  have hA_split : (∑ x ∈ A ∩ F, posPart h x ^ 2) + ∑ x ∈ A \ F, posPart h x ^ 2 =
      ((2 : ℝ) ^ n / 2) * ρ := by
    have hdisj : Disjoint (A ∩ F) (A \ F) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hunion : (A ∩ F) ∪ (A \ F) = A := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [← Finset.sum_union hdisj, hunion]
    have hsum := sum_posPart_sq_on_antipodal hh_ant hPA
    have h2n := two_pow_ne_zero' n
    field_simp [h2n] at hsum ⊢
    linarith
  have hblock := weightedKernel_block_frobenius_diff hn hA_ant hh_ant hPA F
  rw [mul_sub, hCov, hE]
  linarith

/-! ### Common Monomial Flag -/

private lemma chi_on_A_mem_weightedSubspaceE {A F : Finset (Finset (Fin n))}
    {S : Finset (Fin n)} (hS : S ∈ evenFamily n \ F) :
    (WithLp.toLp 2 fun z : {z // z ∈ A} => chi S z.1) ∈ weightedSubspaceE A F := by
  let c : ℝ := Real.sqrt 2 * (Real.sqrt ((2 : ℝ) ^ n))⁻¹
  have hc : c ≠ 0 := mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (two_pow_pos' n))))
  have hgen : (WithLp.toLp 2 fun x : {x // x ∈ A} =>
      evenOrthoMatrix A x ⟨S, (Finset.mem_sdiff.mp hS).1⟩) ∈ weightedSubspaceE A F := by
    rw [weightedSubspaceE_def]
    exact Submodule.subset_span ⟨⟨S, hS⟩, rfl⟩
  have heq : (WithLp.toLp 2 fun z : {z // z ∈ A} => chi S z.1) =
      c⁻¹ • (WithLp.toLp 2 fun x : {x // x ∈ A} =>
        evenOrthoMatrix A x ⟨S, (Finset.mem_sdiff.mp hS).1⟩) := by
    ext z
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, evenOrthoMatrix_apply,
      hadamardMatrix_apply]
    rw [← mul_assoc (Real.sqrt 2), ← mul_assoc c⁻¹]
    change chi S z.1 = c⁻¹ * c * chi S z.1
    rw [inv_mul_cancel₀ hc, one_mul]
  rw [heq]
  exact Submodule.smul_mem _ _ hgen

private lemma chi_on_A_mem_weightedSubspaceO {A F : Finset (Finset (Fin n))}
    {T : Finset (Fin n)} (hT : T ∈ oddFamily n \ F) :
    (WithLp.toLp 2 fun z : {z // z ∈ A} => chi T z.1) ∈ weightedSubspaceO A F := by
  let c : ℝ := Real.sqrt 2 * (Real.sqrt ((2 : ℝ) ^ n))⁻¹
  have hc : c ≠ 0 := mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (two_pow_pos' n))))
  have hgen : (WithLp.toLp 2 fun x : {x // x ∈ A} =>
      oddOrthoMatrix A x ⟨T, (Finset.mem_sdiff.mp hT).1⟩) ∈ weightedSubspaceO A F := by
    rw [weightedSubspaceO_def]
    exact Submodule.subset_span ⟨⟨T, hT⟩, rfl⟩
  have heq : (WithLp.toLp 2 fun z : {z // z ∈ A} => chi T z.1) =
      c⁻¹ • (WithLp.toLp 2 fun x : {x // x ∈ A} =>
        oddOrthoMatrix A x ⟨T, (Finset.mem_sdiff.mp hT).1⟩) := by
    ext z
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, oddOrthoMatrix_apply,
      hadamardMatrix_apply]
    rw [← mul_assoc (Real.sqrt 2), ← mul_assoc c⁻¹]
    change chi T z.1 = c⁻¹ * c * chi T z.1
    rw [inv_mul_cancel₀ hc, one_mul]
  rw [heq]
  exact Submodule.smul_mem _ _ hgen

/-- Every restricted monomial $m_x$ for $x \in \mathcal{A} \setminus \mathcal{F}$ lies in
$U \cap V$. -/
theorem restrictedMonomial_mem_inter {A F : Finset (Finset (Fin n))}
    (hF_up : IsUpperSet (F : Set (Finset (Fin n))))
    (hA_int : (A : Set (Finset (Fin n))).Intersecting)
    {x : Finset (Fin n)} (hx : x ∈ A \ F) :
    restrictedMonomial A x ∈ weightedSubspaceE A F ⊓ weightedSubspaceO A F := by
  obtain ⟨hxA, hxF⟩ := Finset.mem_sdiff.mp hx
  have hfc_zero : ∀ S : Finset (Fin n), S ∈ F → fourierCoeff (monomial x) S = 0 := fun S hSF => by
    rw [fourierCoeff_monomial]
    have hnot : ¬ S ⊆ x := fun hSx =>
      hxF (Finset.mem_coe.mp (hF_up hSx (Finset.mem_coe.mpr hSF)))
    simp [hnot]
  let mE : EuclideanSpace ℝ {z // z ∈ A} :=
    ∑ S ∈ evenFamily n \ F,
      fourierCoeff (monomial x) S • (WithLp.toLp 2 fun z : {z // z ∈ A} => chi S z.1)
  let mO : EuclideanSpace ℝ {z // z ∈ A} :=
    ∑ T ∈ oddFamily n \ F,
      fourierCoeff (monomial x) T • (WithLp.toLp 2 fun z : {z // z ∈ A} => chi T z.1)
  have hmE_mem : mE ∈ weightedSubspaceE A F :=
    Submodule.sum_mem _ fun S hS => Submodule.smul_mem _ _ (chi_on_A_mem_weightedSubspaceE hS)
  have hmO_mem : mO ∈ weightedSubspaceO A F :=
    Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ _ (chi_on_A_mem_weightedSubspaceO hT)
  have hcoord : ∀ z : {z // z ∈ A},
      mE.ofLp z + mO.ofLp z = monomial x z.1 ∧ mE.ofLp z - mO.ofLp z = 0 := by
    intro z
    have hsumE : mE.ofLp z = ∑ S ∈ evenFamily n, fourierCoeff (monomial x) S * chi S z.1 := by
      simp only [mE, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_subset Finset.sdiff_subset fun S _ hS => ?_
      have hSF : S ∈ F := by
        by_contra h
        exact hS (Finset.mem_sdiff.mpr ⟨‹_›, h⟩)
      rw [hfc_zero S hSF, zero_mul]
    have hsumO : mO.ofLp z = ∑ T ∈ oddFamily n, fourierCoeff (monomial x) T * chi T z.1 := by
      simp only [mO, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_subset Finset.sdiff_subset fun T _ hT => ?_
      have hTF : T ∈ F := by
        by_contra h
        exact hT (Finset.mem_sdiff.mpr ⟨‹_›, h⟩)
      rw [hfc_zero T hTF, zero_mul]
    have hadd : mE.ofLp z + mO.ofLp z = monomial x z.1 := by
      rw [hsumE, hsumO, ← Finset.sum_union disjoint_evenFamily_oddFamily,
        evenFamily_union_oddFamily, ← fourier_inversion (monomial x) z.1]
    have hsub : mE.ofLp z - mO.ofLp z = monomial x z.1ᶜ := by
      rw [fourier_inversion (monomial x) z.1ᶜ, ← evenFamily_union_oddFamily,
        Finset.sum_union disjoint_evenFamily_oddFamily, hsumE, hsumO, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        rw [chi_compl_right, Even.neg_one_pow (mem_evenFamily.mp hS), one_mul]
      · refine Finset.sum_congr rfl fun T hT => ?_
        rw [chi_compl_right, Odd.neg_one_pow (mem_oddFamily.mp hT)]; ring
    have hzero : monomial x z.1ᶜ = 0 := by
      have hnot : ¬ x ⊆ z.1ᶜ := by
        intro hsub'
        exact hA_int (Finset.mem_coe.mpr hxA) (Finset.mem_coe.mpr z.2)
          (Finset.subset_compl_iff_disjoint_right.mp hsub')
      simp [monomial_apply, hnot]
    exact ⟨hadd, hsub.trans hzero⟩
  have heqE : restrictedMonomial A x = (2 : ℝ) • mE := by
    ext z
    obtain ⟨h1, h2⟩ := hcoord z
    simp only [restrictedMonomial_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    linarith
  have heqO : restrictedMonomial A x = (2 : ℝ) • mO := by
    ext z
    obtain ⟨h1, h2⟩ := hcoord z
    simp only [restrictedMonomial_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    linarith
  exact ⟨heqE ▸ Submodule.smul_mem _ _ hmE_mem, heqO ▸ Submodule.smul_mem _ _ hmO_mem⟩

/-- The restricted monomials $\{m_x : x \in \mathcal{A} \setminus \mathcal{F}\}$ are linearly
independent. -/
theorem linearIndependent_restrictedMonomial (A F : Finset (Finset (Fin n))) :
    LinearIndependent ℝ (fun x : {x // x ∈ A \ F} => restrictedMonomial A x.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  let supp : Finset {x // x ∈ A \ F} := Finset.univ.filter fun x => c x ≠ 0
  have hsupp : supp.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := supp.exists_min_image (fun x => x.1.card) hsupp
  have hx₀A : x₀.1 ∈ A := (Finset.mem_sdiff.mp x₀.2).1
  have heval := congrArg (fun v : EuclideanSpace ℝ {z // z ∈ A} => v.ofLp ⟨x₀.1, hx₀A⟩) hc
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    restrictedMonomial_apply, WithLp.ofLp_zero, Pi.zero_apply] at heval
  have hzero : ∀ x : {x // x ∈ A \ F}, x ≠ x₀ → c x * monomial x.1 x₀.1 = 0 := by
    intro x hxx₀
    by_cases hcx : c x = 0
    · simp [hcx]
    · have hx_supp : x ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩
      have hnot : ¬ x.1 ⊆ x₀.1 := by
        intro hsub
        have hle : x₀.1.card ≤ x.1.card := hx₀_min x hx_supp
        exact hxx₀ (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hle))
      simp [monomial_apply, hnot]
  rw [Finset.sum_eq_single x₀ (fun x _ hxx₀ => hzero x hxx₀)
    (fun h => (h (Finset.mem_univ _)).elim)] at heval
  simp only [monomial_apply, subset_refl, ↓reduceIte, mul_one] at heval
  exact (Finset.mem_filter.mp hx₀_mem).2 heval

/-- If $m_x(z) \ne 0$ for monotone $h$, then $h_+(x) \le h_+(z)$. -/
theorem posPart_ge_of_restrictedMonomial_ne_zero {A : Finset (Finset (Fin n))}
    {h : Finset (Fin n) → ℝ} (hh_mono : Monotone h)
    {x : Finset (Fin n)} {z : {z // z ∈ A}} (hz : (restrictedMonomial A x).ofLp z ≠ 0) :
    posPart h x ≤ posPart h z.1 := by
  simp only [restrictedMonomial_apply, monomial_apply] at hz
  have hsub : x ⊆ z.1 := by
    by_contra hnot
    exact hz (by simp [hnot])
  rw [posPart_apply, posPart_apply]
  exact max_le_max_right 0 (hh_mono hsub)

/-- Every flag subspace $W_t$ is contained in $U \cap V$. -/
theorem commonFlagSubspace_le_inter {A F : Finset (Finset (Fin n))}
    {h : Finset (Fin n) → ℝ}
    (hF_up : IsUpperSet (F : Set (Finset (Fin n))))
    (hA_int : (A : Set (Finset (Fin n))).Intersecting) (t : ℝ) :
    commonFlagSubspace A F h t ≤ weightedSubspaceE A F ⊓ weightedSubspaceO A F := by
  rw [commonFlagSubspace_def, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact restrictedMonomial_mem_inter hF_up hA_int (Finset.mem_filter.mp x.2).1

/-- The dimension of $W_t$ equals $|\{x \in \mathcal{A} \setminus \mathcal{F} : h_+(x) \ge t\}|$. -/
theorem finrank_commonFlagSubspace (A F : Finset (Finset (Fin n)))
    (h : Finset (Fin n) → ℝ) (t : ℝ) :
    Module.finrank ℝ (commonFlagSubspace A F h t) =
      ((A \ F).filter fun x => t ≤ posPart h x).card := by
  let inc : {x // x ∈ (A \ F).filter fun y => t ≤ posPart h y} → {x // x ∈ A \ F} :=
    fun x => ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
  have hinc : Function.Injective inc := fun a b hab =>
    Subtype.ext (by simpa [inc] using congrArg Subtype.val hab)
  have hli : LinearIndependent ℝ
      (fun x : {x // x ∈ (A \ F).filter fun y => t ≤ posPart h y} =>
        restrictedMonomial A x.1) :=
    (linearIndependent_restrictedMonomial A F).comp inc hinc
  rw [commonFlagSubspace_def, finrank_span_eq_card hli, Fintype.card_coe]

/-- Every vector in $W_t$ is supported on coordinates $z \in \mathcal{A}$ with $h_+(z) \ge t$. -/
theorem mem_commonFlagSubspace_support {A F : Finset (Finset (Fin n))}
    {h : Finset (Fin n) → ℝ} (hh_mono : Monotone h) (t : ℝ)
    {w : EuclideanSpace ℝ {z // z ∈ A}} (hw : w ∈ commonFlagSubspace A F h t)
    (z : {z // z ∈ A}) (hz : w.ofLp z ≠ 0) :
    t ≤ posPart h z.1 := by
  rw [commonFlagSubspace_def] at hw
  revert hz
  refine Submodule.span_induction
    (p := fun w _ => w.ofLp z ≠ 0 → t ≤ posPart h z.1)
    ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨x, rfl⟩ hnz
    exact le_trans (Finset.mem_filter.mp x.2).2
      (posPart_ge_of_restrictedMonomial_ne_zero hh_mono hnz)
  · intro h0; exact (h0 (by simp)).elim
  · intro u v _ _ hu hv huv
    rw [WithLp.ofLp_add, Pi.add_apply] at huv
    by_cases h1 : u.ofLp z = 0
    · exact hv fun h2 => huv (by simp [h1, h2])
    · exact hu h1
  · intro c u _ hu hcu
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hcu
    exact hu fun h1 => hcu (by simp [h1])

/-! ### Singular-Value Bound and Weighted Correlation Inequality -/

private lemma orthonormal_evenCols {A F : Finset (Finset (Fin n))}
    (hA_ant : ∀ x : Finset (Fin n), x ∈ A ↔ xᶜ ∉ A) :
    Orthonormal ℝ (fun S : {S // S ∈ evenFamily n \ F} =>
      (⟨WithLp.toLp 2 fun x : {x // x ∈ A} =>
          evenOrthoMatrix A x ⟨S.1, (Finset.mem_sdiff.mp S.2).1⟩,
        Submodule.subset_span ⟨S, rfl⟩⟩ : weightedSubspaceE A F)) := by
  rw [orthonormal_iff_ite]
  intro S₁ S₂
  change ⟪(WithLp.toLp 2 fun x : {x // x ∈ A} =>
      evenOrthoMatrix A x ⟨S₁.1, (Finset.mem_sdiff.mp S₁.2).1⟩),
    (WithLp.toLp 2 fun x : {x // x ∈ A} =>
      evenOrthoMatrix A x ⟨S₂.1, (Finset.mem_sdiff.mp S₂.2).1⟩)⟫_ℝ = _
  rw [PiLp.inner_apply]
  have hmat := congrFun (congrFun (evenOrthoMatrix_transpose_mul hA_ant)
    ⟨S₁.1, (Finset.mem_sdiff.mp S₁.2).1⟩) ⟨S₂.1, (Finset.mem_sdiff.mp S₂.2).1⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Subtype.mk.injEq] at hmat
  have hsum : (∑ x : {x // x ∈ A},
      ⟪evenOrthoMatrix A x ⟨S₁.1, (Finset.mem_sdiff.mp S₁.2).1⟩,
        evenOrthoMatrix A x ⟨S₂.1, (Finset.mem_sdiff.mp S₂.2).1⟩⟫_ℝ) =
      ∑ x : {x // x ∈ A},
        evenOrthoMatrix A x ⟨S₁.1, (Finset.mem_sdiff.mp S₁.2).1⟩ *
          evenOrthoMatrix A x ⟨S₂.1, (Finset.mem_sdiff.mp S₂.2).1⟩ := by
    refine Finset.sum_congr rfl fun x _ => by simp [RCLike.inner_apply, mul_comm]
  rw [hsum, hmat]
  by_cases h : S₁ = S₂
  · subst h; simp
  · have hne : S₁.1 ≠ S₂.1 := fun heq => h (Subtype.ext heq)
    simp [h, hne]

private lemma orthonormal_oddCols {A F : Finset (Finset (Fin n))}
    (hA_ant : ∀ x : Finset (Fin n), x ∈ A ↔ xᶜ ∉ A) :
    Orthonormal ℝ (fun T : {T // T ∈ oddFamily n \ F} =>
      (⟨WithLp.toLp 2 fun x : {x // x ∈ A} =>
          oddOrthoMatrix A x ⟨T.1, (Finset.mem_sdiff.mp T.2).1⟩,
        Submodule.subset_span ⟨T, rfl⟩⟩ : weightedSubspaceO A F)) := by
  rw [orthonormal_iff_ite]
  intro T₁ T₂
  change ⟪(WithLp.toLp 2 fun x : {x // x ∈ A} =>
      oddOrthoMatrix A x ⟨T₁.1, (Finset.mem_sdiff.mp T₁.2).1⟩),
    (WithLp.toLp 2 fun x : {x // x ∈ A} =>
      oddOrthoMatrix A x ⟨T₂.1, (Finset.mem_sdiff.mp T₂.2).1⟩)⟫_ℝ = _
  rw [PiLp.inner_apply]
  have hmat := congrFun (congrFun (oddOrthoMatrix_transpose_mul hA_ant)
    ⟨T₁.1, (Finset.mem_sdiff.mp T₁.2).1⟩) ⟨T₂.1, (Finset.mem_sdiff.mp T₂.2).1⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Subtype.mk.injEq] at hmat
  have hsum : (∑ x : {x // x ∈ A},
      ⟪oddOrthoMatrix A x ⟨T₁.1, (Finset.mem_sdiff.mp T₁.2).1⟩,
        oddOrthoMatrix A x ⟨T₂.1, (Finset.mem_sdiff.mp T₂.2).1⟩⟫_ℝ) =
      ∑ x : {x // x ∈ A},
        oddOrthoMatrix A x ⟨T₁.1, (Finset.mem_sdiff.mp T₁.2).1⟩ *
          oddOrthoMatrix A x ⟨T₂.1, (Finset.mem_sdiff.mp T₂.2).1⟩ := by
    refine Finset.sum_congr rfl fun x _ => by simp [RCLike.inner_apply, mul_comm]
  rw [hsum, hmat]
  by_cases h : T₁ = T₂
  · subst h; simp
  · have hne : T₁.1 ≠ T₂.1 := fun heq => h (Subtype.ext heq)
    simp [h, hne]

private lemma span_sub_range_eq_top {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (v : ι → E) :
    Submodule.span ℝ (Set.range fun i =>
      (⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ : Submodule.span ℝ (Set.range v))) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  refine Submodule.span_induction
    (p := fun y (hy : y ∈ Submodule.span ℝ (Set.range v)) =>
      (⟨y, hy⟩ : Submodule.span ℝ (Set.range v)) ∈
        Submodule.span ℝ (Set.range fun i =>
          (⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ : Submodule.span ℝ (Set.range v))))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
  · exact Submodule.zero_mem _
  · intro a b ha hb h1 h2; exact Submodule.add_mem _ h1 h2
  · intro c a ha h1; exact Submodule.smul_mem _ c h1

private def posDiagLin {A : Finset (Finset (Fin n))} (h : Finset (Fin n) → ℝ) :
    EuclideanSpace ℝ {x // x ∈ A} →ₗ[ℝ] EuclideanSpace ℝ {x // x ∈ A} where
  toFun v := WithLp.toLp 2 fun x => posPart h x.1 * v.ofLp x
  map_add' u v := by ext x; simp [mul_add]
  map_smul' c v := by ext x; simp; ring

private lemma sum_sq_norm_apply_eq_sum_sq_singularValues {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {ι : Type*} [Fintype ι]
    (L : E →ₗ[ℝ] F) (e : OrthonormalBasis ι ℝ E) :
    ∑ t : ι, ‖L (e t)‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ E), L.singularValues i ^ 2 := by
  have h1 : ∀ t : ι, ‖L (e t)‖ ^ 2 =
      ∑ i : Fin (Module.finrank ℝ E),
        L.singularValues i ^ 2 * ‖L.rightSingularBasis.repr (e t) i‖ ^ 2 := by
    intro t
    have hnorm : ‖L (e t)‖ ^ 2 = RCLike.re ⟪(LinearMap.adjoint L ∘ₗ L) (e t), e t⟫_ℝ := by
      simp [LinearMap.adjoint_inner_left]
    rw [hnorm]
    exact LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis (LinearMap.adjoint L ∘ₗ L)
      L.rightSingularBasis (fun i => L.adjoint_comp_self_rightSingularBasis i) (e t)
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  have hparseval : ∑ t : ι, ‖L.rightSingularBasis.repr (e t) i‖ ^ 2 =
      ‖L.rightSingularBasis i‖ ^ 2 := by
    have hcoord : ∀ t : ι,
        ‖L.rightSingularBasis.repr (e t) i‖ ^ 2 = ‖e.repr (L.rightSingularBasis i) t‖ ^ 2 := by
      intro t
      rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
        real_inner_comm]
    simp_rw [hcoord]
    have hsq := e.sum_sq_norm_inner_right (L.rightSingularBasis i)
    simpa [OrthonormalBasis.repr_apply_apply] using hsq
  rw [hparseval, L.rightSingularBasis.orthonormal.1 i, one_pow, mul_one]

/-- Singular-value lower bound on the off-support block Frobenius norm squared of $K$. -/
theorem common_flag_bound {A F : Finset (Finset (Fin n))}
    {h : Finset (Fin n) → ℝ}
    (hF_up : IsUpperSet (F : Set (Finset (Fin n))))
    (hA_int : (A : Set (Finset (Fin n))).Intersecting)
    (hA_ant : ∀ x : Finset (Fin n), x ∈ A ↔ xᶜ ∉ A)
    (hh_mono : Monotone h) (hPA : ∀ x, 0 < h x → x ∈ A) :
    ∑ x ∈ A \ F, posPart h x ^ 2 ≤
      ∑ S ∈ evenFamily n \ F, ∑ T ∈ oddFamily n \ F,
        (2 * fourierCoeff (posPart h) (symmDiff S T)) ^ 2 := by
  let U := weightedSubspaceE A F
  let V := weightedSubspaceO A F
  let vE : {S // S ∈ evenFamily n \ F} → U := fun S =>
    ⟨WithLp.toLp 2 fun x : {x // x ∈ A} =>
        evenOrthoMatrix A x ⟨S.1, (Finset.mem_sdiff.mp S.2).1⟩,
      Submodule.subset_span ⟨S, rfl⟩⟩
  let vO : {T // T ∈ oddFamily n \ F} → V := fun T =>
    ⟨WithLp.toLp 2 fun x : {x // x ∈ A} =>
        oddOrthoMatrix A x ⟨T.1, (Finset.mem_sdiff.mp T.2).1⟩,
      Submodule.subset_span ⟨T, rfl⟩⟩
  have hUE : Orthonormal ℝ vE := orthonormal_evenCols hA_ant
  have hVO : Orthonormal ℝ vO := orthonormal_oddCols hA_ant
  let bU : OrthonormalBasis {S // S ∈ evenFamily n \ F} ℝ U :=
    OrthonormalBasis.mk hUE (by
      exact le_of_eq (span_sub_range_eq_top _).symm)
  let bV : OrthonormalBasis {T // T ∈ oddFamily n \ F} ℝ V :=
    OrthonormalBasis.mk hVO (by
      exact le_of_eq (span_sub_range_eq_top _).symm)
  let L : V →ₗ[ℝ] U :=
    U.orthogonalProjectionOnto.toLinearMap ∘ₗ posDiagLin h ∘ₗ V.subtype
  have hL_entry : ∀ (S : {S // S ∈ evenFamily n \ F}) (T : {T // T ∈ oddFamily n \ F}),
      ⟪bU S, L (bV T)⟫_ℝ = 2 * fourierCoeff (posPart h) (symmDiff S.1 T.1) := by
    intro S T
    have hbU : (bU S : EuclideanSpace ℝ {x // x ∈ A}) =
        WithLp.toLp 2 fun x : {x // x ∈ A} =>
          evenOrthoMatrix A x ⟨S.1, (Finset.mem_sdiff.mp S.2).1⟩ := by
      simp [bU, vE]
    have hbV : (bV T : EuclideanSpace ℝ {x // x ∈ A}) =
        WithLp.toLp 2 fun x : {x // x ∈ A} =>
          oddOrthoMatrix A x ⟨T.1, (Finset.mem_sdiff.mp T.2).1⟩ := by
      simp [bV, vO]
    have hproj : ⟪bU S, L (bV T)⟫_ℝ =
        ⟪(bU S : EuclideanSpace ℝ {x // x ∈ A}),
          posDiagLin h (bV T : EuclideanSpace ℝ {x // x ∈ A})⟫_ℝ := by
      change ⟪bU S, U.orthogonalProjectionOnto
        (posDiagLin h (bV T : EuclideanSpace ℝ {x // x ∈ A}))⟫_ℝ = _
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (bU S)
        (posDiagLin h (bV T : EuclideanSpace ℝ {x // x ∈ A}))
    rw [hproj, hbU, hbV, PiLp.inner_apply]
    have hK := congrFun (congrFun (weightedKernel_eq_mul_diag_mul hPA)
      ⟨S.1, (Finset.mem_sdiff.mp S.2).1⟩) ⟨T.1, (Finset.mem_sdiff.mp T.2).1⟩
    simp only [weightedKernel_apply, Matrix.mul_apply, Matrix.transpose_apply, posDiagMatrix_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hK
    rw [hK]
    refine Finset.sum_congr rfl fun x _ => by
      simp [posDiagLin]; ring
  have hfrob : ∑ i : Fin (Module.finrank ℝ V), L.singularValues i ^ 2 =
      ∑ S ∈ evenFamily n \ F, ∑ T ∈ oddFamily n \ F,
        (2 * fourierCoeff (posPart h) (symmDiff S T)) ^ 2 := by
    rw [← sum_sq_norm_apply_eq_sum_sq_singularValues L bV]
    have hnormT : ∀ T : {T // T ∈ oddFamily n \ F},
        ‖L (bV T)‖ ^ 2 =
          ∑ S : {S // S ∈ evenFamily n \ F},
            (2 * fourierCoeff (posPart h) (symmDiff S.1 T.1)) ^ 2 := by
      intro T
      rw [← bU.sum_sq_norm_inner_right (L (bV T))]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hL_entry S T, Real.norm_eq_abs, sq_abs]
    simp_rw [hnormT]
    rw [Finset.sum_comm]
    rw [Finset.sum_coe_sort (evenFamily n \ F)
      (fun S => ∑ T : {T // T ∈ oddFamily n \ F},
        (2 * fourierCoeff (posPart h) (symmDiff S T.1)) ^ 2)]
    refine Finset.sum_congr rfl fun S _ => ?_
    exact Finset.sum_coe_sort (oddFamily n \ F)
      (fun T => (2 * fourierCoeff (posPart h) (symmDiff S T)) ^ 2)
  rw [← hfrob]
  set d := (A \ F).card
  have hd_le : d ≤ Module.finrank ℝ V := by
    have h0 : commonFlagSubspace A F h 0 ≤ V :=
      (commonFlagSubspace_le_inter hF_up hA_int 0).trans inf_le_right
    have hfr := Submodule.finrank_mono h0
    rw [finrank_commonFlagSubspace] at hfr
    have hfilt : (A \ F).filter (fun x => (0 : ℝ) ≤ posPart h x) = A \ F :=
      Finset.filter_true_of_mem fun x _ => by rw [posPart_apply]; exact le_max_right (h x) 0
    rwa [hfilt] at hfr
  let e0 : Fin d ≃ {x // x ∈ A \ F} := (Fintype.equivFinOfCardEq (Fintype.card_coe (A \ F))).symm
  let σ : Equiv.Perm (Fin d) := Tuple.sort (fun k : Fin d => OrderDual.toDual (posPart h (e0 k).1))
  let ord : Fin d ≃ {x // x ∈ A \ F} := σ.trans e0
  have hord_anti : Antitone fun k : Fin d => posPart h (ord k).1 := by
    intro i j hij
    exact Tuple.monotone_sort (fun k : Fin d => OrderDual.toDual (posPart h (e0 k).1)) hij
  have hsum_ord : ∑ x ∈ A \ F, posPart h x ^ 2 = ∑ k : Fin d, posPart h (ord k).1 ^ 2 := by
    rw [← Finset.sum_coe_sort (A \ F) (fun x => posPart h x ^ 2)]
    exact (Equiv.sum_comp ord (fun x : {x // x ∈ A \ F} => posPart h x.1 ^ 2)).symm
  rw [hsum_ord]
  have hsing_ge : ∀ k : Fin d,
      posPart h (ord k).1 ^ 2 ≤ L.singularValues k.1 ^ 2 := by
    intro k
    set t := posPart h (ord k).1
    have ht_nonneg : 0 ≤ t := by
      rw [show t = posPart h (ord k).1 from rfl, posPart_apply]
      exact le_max_right _ _
    have hW_le : commonFlagSubspace A F h t ≤ U ⊓ V :=
      commonFlagSubspace_le_inter hF_up hA_int t
    let Wk : Submodule ℝ V := (commonFlagSubspace A F h t).comap V.subtype
    have hWk_card : (k : ℕ) + 1 ≤ Module.finrank ℝ Wk := by
      have hmap : Wk.map V.subtype = commonFlagSubspace A F h t := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype,
          inf_eq_right.mpr (hW_le.trans inf_le_right)]
      have hfin : Module.finrank ℝ Wk = Module.finrank ℝ (commonFlagSubspace A F h t) := by
        rw [← hmap]
        exact (Submodule.finrank_map_subtype_eq V Wk).symm
      rw [hfin, finrank_commonFlagSubspace]
      let S_le : Finset (Fin d) := Finset.univ.filter fun j => j ≤ k
      have hcard_le : S_le.card = (k : ℕ) + 1 := by
        have hS : S_le = Finset.Iic k := by ext j; simp [S_le]
        rw [hS, Fin.card_Iic]
      rw [← hcard_le]
      refine Finset.card_le_card_of_injOn (fun j => (ord j).1) ?_ ?_
      · intro j hj
        have hjk : j ≤ k := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(ord j).2, hord_anti hjk⟩)
      · intro j₁ _ j₂ _ hjeq
        exact ord.injective (Subtype.ext hjeq)
    have hkV : (k : ℕ) < Module.finrank ℝ V := lt_of_lt_of_le k.2 hd_le
    obtain ⟨w, hwW, hwnorm, hweig⟩ :=
      L.isSymmetric_adjoint_comp_self.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank
        rfl ⟨k.1, hkV⟩ Wk hWk_card
    have hw_mem : (w : EuclideanSpace ℝ {z // z ∈ A}) ∈ commonFlagSubspace A F h t := hwW
    have hwU : (w : EuclideanSpace ℝ {z // z ∈ A}) ∈ U := (hW_le hw_mem).1
    have hD_ge : t ≤ ⟪posDiagLin h (w : EuclideanSpace ℝ {z // z ∈ A}),
        (w : EuclideanSpace ℝ {z // z ∈ A})⟫_ℝ := by
      rw [PiLp.inner_apply]
      have h1 : t = ∑ z : {z // z ∈ A}, t * ((w : EuclideanSpace ℝ {z // z ∈ A}).ofLp z) ^ 2 := by
        have hnorm1 : ∑ z : {z // z ∈ A}, ((w : EuclideanSpace ℝ {z // z ∈ A}).ofLp z) ^ 2 = 1 := by
          have hn2 : ‖(w : EuclideanSpace ℝ {z // z ∈ A})‖ ^ 2 = 1 := by
            change ‖w‖ ^ 2 = 1; rw [hwnorm, one_pow]
          rw [EuclideanSpace.norm_sq_eq] at hn2
          simpa [Real.norm_eq_abs, sq_abs] using hn2
        rw [← Finset.mul_sum, hnorm1, mul_one]
      rw [h1]
      refine Finset.sum_le_sum fun z _ => ?_
      simp only [posDiagLin, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial]
      by_cases hz : (w : EuclideanSpace ℝ {z // z ∈ A}).ofLp z = 0
      · simp [hz]
      · have htz : t ≤ posPart h z.1 := mem_commonFlagSubspace_support hh_mono t hw_mem z hz
        nlinarith [sq_nonneg ((w : EuclideanSpace ℝ {z // z ∈ A}).ofLp z)]
    have hinner_Lw : ⟪L w, ⟨(w : EuclideanSpace ℝ {z // z ∈ A}), hwU⟩⟫_ℝ =
        ⟪posDiagLin h (w : EuclideanSpace ℝ {z // z ∈ A}),
          (w : EuclideanSpace ℝ {z // z ∈ A})⟫_ℝ := by
      change ⟪U.orthogonalProjectionOnto (posDiagLin h (w : EuclideanSpace ℝ {z // z ∈ A})),
        ⟨(w : EuclideanSpace ℝ {z // z ∈ A}), hwU⟩⟫_ℝ = _
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
        ⟨(w : EuclideanSpace ℝ {z // z ∈ A}), hwU⟩
        (posDiagLin h (w : EuclideanSpace ℝ {z // z ∈ A}))
    have hcs : t ≤ ‖L w‖ := by
      have h1 := real_inner_le_norm (L w) ⟨(w : EuclideanSpace ℝ {z // z ∈ A}), hwU⟩
      have hwn2 : ‖(⟨(w : EuclideanSpace ℝ {z // z ∈ A}), hwU⟩ : U)‖ = 1 := by
        change ‖(w : EuclideanSpace ℝ {z // z ∈ A})‖ = 1; exact hwnorm
      rw [hinner_Lw, hwn2, mul_one] at h1
      exact le_trans hD_ge h1
    have hsq_le : t ^ 2 ≤ ‖L w‖ ^ 2 := by nlinarith
    have hLw_eq : ‖L w‖ ^ 2 = RCLike.re ⟪(LinearMap.adjoint L ∘ₗ L) w, w⟫_ℝ := by
      simp [LinearMap.adjoint_inner_left]
    have hsing_sq : L.isSymmetric_adjoint_comp_self.eigenvalues rfl ⟨k.1, hkV⟩ =
        L.singularValues k.1 ^ 2 :=
      (LinearMap.sq_singularValues_of_lt L rfl hkV).symm
    linarith [hsq_le, hLw_eq, hweig, hsing_sq]
  calc
    ∑ k : Fin d, posPart h (ord k).1 ^ 2
        ≤ ∑ k : Fin d, L.singularValues k.1 ^ 2 :=
      Finset.sum_le_sum fun k _ => hsing_ge k
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℝ V) => i.1 < d),
          L.singularValues i.1 ^ 2 := by
      refine Finset.sum_bij (fun k _ => ⟨k.1, lt_of_lt_of_le k.2 hd_le⟩)
        (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    _ ≤ ∑ i : Fin (Module.finrank ℝ V), L.singularValues i.1 ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _

/-- Weighted correlation inequality for monotone Boolean $f$ and monotone antipodal $h$:
$\frac{1}{4}\mathcal{E}_h(f) \le \mathrm{Cov}(f, h_+^2)$. -/
theorem weighted_corr_boolean {n : ℕ} {f h : Finset (Fin n) → ℝ}
    (hf_bool : IsBoolValued f) (hf_mono : Monotone f)
    (hh_mono : Monotone h) (hh_ant : IsAntipodal h) :
    (1 / 4 : ℝ) * energy h f ≤ cov f (fun x => posPart h x ^ 2) := by
  by_cases hn : 0 < n
  · let P : Finset (Finset (Fin n)) := Finset.univ.filter fun x => 0 < h x
    have hP_int : (P : Set (Finset (Fin n))).Intersecting := by
      intro x hx y hy hdisj
      have hx' : 0 < h x := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hy' : 0 < h y := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      have hsub : x ⊆ yᶜ := Finset.subset_compl_iff_disjoint_right.mpr hdisj
      have hle : h x ≤ h yᶜ := hh_mono hsub
      rw [isAntipodal_iff.mp hh_ant y] at hle
      linarith
    have : Nontrivial (Finset (Fin n)) := ⟨⟨∅, Finset.univ, by
      intro heq
      have : (⟨0, hn⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := heq ▸ Finset.mem_univ _
      exact Finset.notMem_empty _ this⟩⟩
    obtain ⟨A, hPA_sub, hA_card, hA_int⟩ := hP_int.exists_card_eq
    have hPA : ∀ x, 0 < h x → x ∈ A := fun x hx =>
      hPA_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
    have hA_ant : ∀ x : Finset (Fin n), x ∈ A ↔ xᶜ ∉ A := by
      have hunion : A ∪ A.map ⟨compl, compl_injective⟩ = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [Finset.card_union_of_disjoint hA_int.disjoint_map_compl, Finset.card_map]
        omega
      intro x
      refine ⟨fun hx => Finset.mem_coe.not.mp (hA_int.compl_notMem (Finset.mem_coe.mpr hx)),
        fun hxc => ?_⟩
      have hx_mem : x ∈ A ∪ A.map ⟨compl, compl_injective⟩ := by
        rw [hunion]; exact Finset.mem_univ x
      rcases Finset.mem_union.mp hx_mem with hxA | hxmap
      · exact hxA
      · obtain ⟨y, hyA, hyx⟩ := Finset.mem_map.mp hxmap
        have : xᶜ = y := by rw [← hyx]; exact compl_compl y
        exact (hxc (this ▸ hyA)).elim
    have hF_up : IsUpperSet (supportFamily f : Set (Finset (Fin n))) :=
      (hf_bool.monotone_iff_isUpperSet_supportFamily).mp hf_mono
    have hdef := weighted_deficit_eq hn hf_bool hh_ant hA_ant hPA
    have hbound := common_flag_bound hF_up hA_int hA_ant hh_mono hPA
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := two_pow_pos' n
    have hmul : 0 ≤ (2 : ℝ) ^ n *
        (cov f (fun x => posPart h x ^ 2) - (1 / 4 : ℝ) * energy h f) := by
      rw [hdef]; linarith
    have hnonneg : 0 ≤ cov f (fun x => posPart h x ^ 2) - (1 / 4 : ℝ) * energy h f :=
      nonneg_of_mul_nonneg_right hmul hpos
    linarith
  · have hn0 : n = 0 := by omega
    subst hn0
    have hh0 : ∀ x : Finset (Fin 0), h x = 0 := fun x => by
      have hx : xᶜ = x := by ext i; exact Fin.elim0 i
      have hant := isAntipodal_iff.mp hh_ant x
      rw [hx] at hant
      linarith
    have hpos0 : (fun x : Finset (Fin 0) => posPart h x ^ 2) = fun _ => 0 := funext fun x => by
      simp [posPart_apply, hh0 x]
    have hfc0 : ∀ T : Finset (Fin 0), fourierCoeff h T = 0 := fun T => by
      simp [fourierCoeff_def, hh0]
    have hen0 : energy h f = 0 := by
      rw [energy_def]
      exact Finset.sum_eq_zero fun T _ => by simp [hfc0 T]
    have hcov0 : cov f (fun x => posPart h x ^ 2) = 0 := by
      rw [hpos0, cov_def]
      simp
    rw [hen0, hcov0]
    norm_num

end Papers.arxiv_2609_23595

end
end
