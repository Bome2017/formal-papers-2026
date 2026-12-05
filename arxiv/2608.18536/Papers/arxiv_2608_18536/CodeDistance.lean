module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18536.CliffordGroup

/-!
# Quantum Error-Correcting Codes and the Brown–Fawzi Distance Criterion

This module defines the logical-ancilla computational basis encoding, Knill–Laflamme code distance
(`HasCodeDistanceAtLeast`), and proves Proposition A.1
(`hasCodeDistanceAtLeast_iff_trace_eq_zero`) from
Section 1.1 and Appendix A.1 of Emile Anand, Elia Gorokhovsky, Jennifer Hritz, and Jingtong Sun,
*Good Stabilizer Codes from Shallow Clifford Circuits with Random Matchings* (`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.logicalAncillaBasis`: computational basis embedding
  $|x\rangle_A \otimes |0\rangle_B^{\otimes (n-k)}$.
* `Papers.arxiv_2608_18536.encodedKet`, `Papers.arxiv_2608_18536.encodedMatrixElem`: encoded
  basis states $|\bar{x}\rangle$ and matrix elements $\langle \bar{x} | A | \bar{y} \rangle$.
* `Papers.arxiv_2608_18536.HasCodeDistanceAtLeast`: Knill–Laflamme code distance condition for an
  $[n, k]$ code of distance at least $d + 1$.
* `Papers.arxiv_2608_18536.IsLogicalAncillaPauli`: predicate for
  $\nu \in (\{0,1,2,3\}^k \setminus \{0^k\}) \times \{0,3\}^{n-k}$.
* `Papers.arxiv_2608_18536.hasCodeDistanceAtLeast_iff_trace_eq_zero`: Proposition A.1
  equivalence between code distance $d + 1$ and vanishing Pauli conjugation traces.

## Source correspondence

* `arxiv_ver.tex`:
  - Section 1.1 (lines 129–133): `logicalAncillaBasis`, `encodedKet`, `encodedMatrixElem`,
    `HasCodeDistanceAtLeast`, Proposition A.1.
  - Appendix A.1, Proposition A.1 (`\label{"BF_II1_proof"}`, lines 1109–1127):
    `hasCodeDistanceAtLeast_iff_trace_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix

namespace Papers.arxiv_2608_18536

variable {n k d : ℕ}

/-- Embedding of a $k$-qubit computational basis state $x : \mathrm{Fin}\,k \to \mathrm{Fin}\,2$
into the $n$-qubit computational basis by appending $(n - k)$ ancilla qubits initialized to
$|0\rangle$: $|x\rangle_A \otimes |0\rangle_B^{\otimes (n-k)}$. -/
def logicalAncillaBasis (x : Fin k → Fin 2) : Fin n → Fin 2 :=
  fun i ↦ if h : (i : ℕ) < k then x ⟨i, h⟩ else 0

/-- Definitional expansion of `logicalAncillaBasis`. -/
lemma logicalAncillaBasis_def (x : Fin k → Fin 2) :
    logicalAncillaBasis (n := n) x =
      fun i : Fin n ↦ if h : (i : ℕ) < k then x ⟨i, h⟩ else 0 := rfl

/-- Coordinate evaluation of `logicalAncillaBasis`. -/
@[simp, grind =] lemma logicalAncillaBasis_apply (x : Fin k → Fin 2) (i : Fin n) :
    logicalAncillaBasis x i = if h : (i : ℕ) < k then x ⟨i, h⟩ else 0 := rfl

/-- On a logical site $j : \mathrm{Fin}\,k$ (when $k \le n$), `logicalAncillaBasis x` evaluates to
$x_j$. -/
lemma logicalAncillaBasis_castLE (hk : k ≤ n) (x : Fin k → Fin 2) (j : Fin k) :
    logicalAncillaBasis (n := n) x (Fin.castLE hk j) = x j := by
  simp [logicalAncillaBasis_apply, j.2]

/-- On an ancilla site $i : \mathrm{Fin}\,n$ with $k \le i$, `logicalAncillaBasis x` evaluates to
$0$. -/
lemma logicalAncillaBasis_of_le (x : Fin k → Fin 2) {i : Fin n} (hi : k ≤ (i : ℕ)) :
    logicalAncillaBasis x i = 0 := by
  have hnot : ¬ ((i : ℕ) < k) := not_lt.mpr hi
  simp [logicalAncillaBasis_apply, hnot]

/-- When $k \le n$, `logicalAncillaBasis` is injective. -/
lemma logicalAncillaBasis_injective (hk : k ≤ n) :
    Function.Injective (logicalAncillaBasis (n := n) (k := k)) :=
  fun _ _ h ↦ funext fun j ↦ by
    simpa [logicalAncillaBasis_castLE hk] using congrFun h (Fin.castLE hk j)

/-- The encoded code-space basis vector
$|\bar{x}\rangle = U(|x\rangle \otimes |0\rangle^{\otimes (n-k)})$ associated with an encoding
unitary $U$ and logical basis state $x : \mathrm{Fin}\,k \to \mathrm{Fin}\,2$. -/
def encodedKet (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (x : Fin k → Fin 2) : (Fin n → Fin 2) → ℂ := fun z ↦ U z (logicalAncillaBasis x)

/-- Definitional expansion of `encodedKet`. -/
lemma encodedKet_def (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (x : Fin k → Fin 2) :
    encodedKet U x = fun z ↦ U z (logicalAncillaBasis x) := rfl

/-- Coordinate evaluation of `encodedKet`. -/
@[simp, grind =] lemma encodedKet_apply (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (x : Fin k → Fin 2) (z : Fin n → Fin 2) :
    encodedKet U x z = U z (logicalAncillaBasis x) := rfl

/-- The encoded matrix element $\langle \bar{x} | A | \bar{y} \rangle$ of an $n$-qubit operator $A$
between encoded basis states $|\bar{x}\rangle$ and $|\bar{y}\rangle$. -/
def encodedMatrixElem (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (x y : Fin k → Fin 2) : ℂ :=
  ∑ z₁ : Fin n → Fin 2, ∑ z₂ : Fin n → Fin 2,
    star (encodedKet U x z₁) * A z₁ z₂ * encodedKet U y z₂

/-- Definitional expansion of `encodedMatrixElem`. -/
lemma encodedMatrixElem_def (U A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (x y : Fin k → Fin 2) :
    encodedMatrixElem U A x y =
      ∑ z₁ : Fin n → Fin 2, ∑ z₂ : Fin n → Fin 2,
        star (encodedKet U x z₁) * A z₁ z₂ * encodedKet U y z₂ := rfl

/-- The encoded matrix element $\langle \bar{x} | A | \bar{y} \rangle$ coincides with the
$(\mathrm{logicalAncillaBasis}(x), \mathrm{logicalAncillaBasis}(y))$ entry of $U^\dagger A U$. -/
lemma encodedMatrixElem_eq_conj_apply (U A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (x y : Fin k → Fin 2) :
    encodedMatrixElem U A x y =
      (Uᴴ * A * U) (logicalAncillaBasis x) (logicalAncillaBasis y) := by
  simp only [encodedMatrixElem_def, encodedKet_apply, Matrix.mul_apply,
    conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Knill–Laflamme code distance condition from Section 1.1: an encoding unitary $U$ defines an
$[n, k]$ quantum error-correcting code of distance at least $d + 1$ if for every
$\mu \in \{0,1,2,3\}^n$ with $1 \le w(\mu) \le d$ there exists $C_\mu \in \mathbb{R}$ such that
$\langle \bar{x} | \sigma_\mu | \bar{y} \rangle = C_\mu \delta_{x, y}$ for all
$x, y \in \{0, 1\}^k$. -/
def HasCodeDistanceAtLeast (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (k d : ℕ) : Prop :=
  ∀ μ : Fin n → Fin 4, 1 ≤ pauliWeight μ → pauliWeight μ ≤ d →
    ∃ C : ℝ, ∀ x y : Fin k → Fin 2,
      encodedMatrixElem U (pauliString μ) x y = if x = y then (C : ℂ) else 0

/-- Unfolding characterization of `HasCodeDistanceAtLeast`. -/
@[simp, grind =]
lemma hasCodeDistanceAtLeast_iff (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (k d : ℕ) :
    HasCodeDistanceAtLeast U k d ↔
      ∀ μ : Fin n → Fin 4, 1 ≤ pauliWeight μ → pauliWeight μ ≤ d →
        ∃ C : ℝ, ∀ x y : Fin k → Fin 2,
          encodedMatrixElem U (pauliString μ) x y = if x = y then (C : ℂ) else 0 := Iff.rfl

/-- Predicate for a logical-ancilla Pauli index string
$\nu = (\nu_A, \nu_B) \in (\{0,1,2,3\}^k \setminus \{0^k\}) \times \{0, 3\}^{n-k}$:
at least one logical coordinate $i < k$ is nonzero ($\nu_i \ne 0$) and every ancilla coordinate
$i \ge k$ lies in $\{0, 3\}$ ($\sigma_0 = I$ or $\sigma_3 = Z$). -/
def IsLogicalAncillaPauli (ν : Fin n → Fin 4) : Prop :=
  (∃ i : Fin n, (i : ℕ) < k ∧ ν i ≠ 0) ∧
    ∀ i : Fin n, k ≤ (i : ℕ) → ν i = 0 ∨ ν i = 3

/-- Unfolding characterization of `IsLogicalAncillaPauli`. -/
@[simp, grind =] lemma isLogicalAncillaPauli_iff (ν : Fin n → Fin 4) :
    IsLogicalAncillaPauli (k := k) ν ↔
      (∃ i : Fin n, (i : ℕ) < k ∧ ν i ≠ 0) ∧
        ∀ i : Fin n, k ≤ (i : ℕ) → ν i = 0 ∨ ν i = 3 := Iff.rfl

instance instDecidableIsLogicalAncillaPauli (ν : Fin n → Fin 4) :
    Decidable (IsLogicalAncillaPauli (k := k) ν) := by
  unfold IsLogicalAncillaPauli; infer_instance

private lemma pauliString_logicalAncillaBasis_eq_zero_of_ancilla {ν : Fin n → Fin 4}
    {i : Fin n} (hi : k ≤ (i : ℕ)) (hνi : ¬ (ν i = 0 ∨ ν i = 3))
    (x y : Fin k → Fin 2) :
    pauliString ν (logicalAncillaBasis x) (logicalAncillaBasis y) = 0 := by
  rw [pauliString_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [logicalAncillaBasis_of_le x hi, logicalAncillaBasis_of_le y hi,
    singlePauli_apply_zero_zero]
  simp [hνi]

private lemma pauliString_logicalAncillaBasis_of_ancilla (hk : k ≤ n) {ν : Fin n → Fin 4}
    (hanc : ∀ i : Fin n, k ≤ (i : ℕ) → ν i = 0 ∨ ν i = 3)
    (x y : Fin k → Fin 2) :
    pauliString ν (logicalAncillaBasis x) (logicalAncillaBasis y) =
      pauliString (ν ∘ Fin.castLE hk) x y := by
  let f : Fin n → ℂ := fun i ↦
    singlePauli (ν i) (logicalAncillaBasis x i) (logicalAncillaBasis y i)
  have hsub :
      (∏ i ∈ Finset.univ.image (Fin.castLE hk), f i) = ∏ i : Fin n, f i := by
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hge : k ≤ (i : ℕ) := by
      by_contra hlt; rw [not_le] at hlt
      exact hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    change singlePauli (ν i) (logicalAncillaBasis x i) (logicalAncillaBasis y i) = 1
    rw [logicalAncillaBasis_of_le x hge, logicalAncillaBasis_of_le y hge,
      singlePauli_apply_zero_zero]
    have hanc_i := hanc i hge
    simp [hanc_i]
  rw [pauliString_apply]
  change (∏ i : Fin n, f i) = pauliString (ν ∘ Fin.castLE hk) x y
  rw [← hsub, Finset.prod_image fun a _ b _ h ↦ Fin.castLE_injective hk h]
  simp [f, pauliString_apply]

private lemma exists_encodedMatrixElem_eq_ite_iff_not_isLogicalAncillaPauli
    (hk : k ≤ n) {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hU : IsClifford U)
    (μ : Fin n → Fin 4) :
    (∃ C : ℝ, ∀ x y : Fin k → Fin 2,
      encodedMatrixElem U (pauliString μ) x y = if x = y then (C : ℂ) else 0) ↔
      ¬ IsLogicalAncillaPauli (k := k) (cliffordConjIndex Uᴴ μ) := by
  let ν₀ := cliffordConjIndex Uᴴ μ
  let s₀ := cliffordConjSign Uᴴ μ
  have hconj :
      Uᴴ * pauliString μ * U = (if s₀ then (-1 : ℂ) else 1) • pauliString ν₀ := by
    have h := hU.conjTranspose.conj_pauliString μ
    rwa [conjTranspose_conjTranspose] at h
  have helem (x y : Fin k → Fin 2) :
      encodedMatrixElem U (pauliString μ) x y =
        (if s₀ then (-1 : ℂ) else 1) *
          pauliString ν₀ (logicalAncillaBasis x) (logicalAncillaBasis y) := by
    rw [encodedMatrixElem_eq_conj_apply, hconj, Matrix.smul_apply, smul_eq_mul]
  refine ⟨fun ⟨C, hC⟩ hlog ↦ ?_, fun hnot ↦ ?_⟩
  · rcases hlog with ⟨⟨i₀, hi₀, hν₀i⟩, hanc⟩
    have hmat :
        (if s₀ then (-1 : ℂ) else 1) • pauliString (ν₀ ∘ Fin.castLE hk) =
          (C : ℂ) • (1 : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ) := by
      ext x y; have hxy := hC x y
      rw [helem, pauliString_logicalAncillaBasis_of_ancilla hk hanc] at hxy
      simpa [Matrix.one_apply] using hxy
    have hnez : ν₀ ∘ Fin.castLE hk ≠ 0 := fun h0 ↦ hν₀i (congrFun h0 ⟨i₀.1, hi₀⟩)
    have htr := congrArg (fun M ↦ (M * pauliString (ν₀ ∘ Fin.castLE hk)).trace) hmat
    simp only [smul_mul_assoc, Matrix.one_mul, trace_smul, pauliString_mul_self,
      trace_one, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
      Nat.cast_pow, Nat.cast_ofNat, trace_pauliString, hnez, ↓reduceIte,
      smul_eq_mul, mul_zero] at htr
    have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    rcases mul_eq_zero.mp htr with hs | h2
    · split_ifs at hs <;> norm_num at hs
    · exact h2k h2
  · by_cases hanc : ∀ i : Fin n, k ≤ (i : ℕ) → ν₀ i = 0 ∨ ν₀ i = 3
    · have hlog0 : ∀ i : Fin n, (i : ℕ) < k → ν₀ i = 0 := by
        intro i hi; by_contra hne; exact hnot ⟨⟨i, hi, hne⟩, hanc⟩
      have hcast0 : ν₀ ∘ Fin.castLE hk = 0 := funext fun j ↦ hlog0 (Fin.castLE hk j) j.2
      refine ⟨if s₀ then -1 else 1, fun x y ↦ ?_⟩
      rw [helem, pauliString_logicalAncillaBasis_of_ancilla hk hanc, hcast0,
        pauliString_zero, Matrix.one_apply]
      cases s₀ <;> split_ifs <;> simp
    · push Not at hanc
      rcases hanc with ⟨i₀, hi₀, hν₀i⟩
      refine ⟨0, fun x y ↦ ?_⟩
      rw [helem, pauliString_logicalAncillaBasis_eq_zero_of_ancilla hi₀
        (by tauto) x y, mul_zero]
      simp

/-- **Proposition A.1**:
A Clifford unitary $U \in \mathcal{C}_n$ defines an $[n, k]$ quantum error-correcting code of
distance at least $d + 1$ if and only if for all logical-ancilla Pauli strings
$\nu = (\nu_A, \nu_B)$ with $\nu_A \in \{0,1,2,3\}^k \setminus \{0^k\}$ and
$\nu_B \in \{0, 3\}^{n-k}$, and all $\mu \in \{0,1,2,3\}^n$ of weight $1 \le w(\mu) \le d$,
$\mathrm{tr}[\sigma_\mu U \sigma_\nu U^\dagger] = 0$. -/
theorem hasCodeDistanceAtLeast_iff_trace_eq_zero (hk : k ≤ n)
    {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hU : IsClifford U) :
    HasCodeDistanceAtLeast U k d ↔
      ∀ ν : Fin n → Fin 4, IsLogicalAncillaPauli (k := k) ν →
        ∀ μ : Fin n → Fin 4, 1 ≤ pauliWeight μ → pauliWeight μ ≤ d →
          (pauliString μ * (U * pauliString ν * Uᴴ)).trace = 0 := by
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have htr_zero (μ ν : Fin n → Fin 4) :
      (pauliString μ * (U * pauliString ν * Uᴴ)).trace = 0 ↔
        cliffordConjIndex U ν ≠ μ := by
    rw [trace_pauliString_mul_conj_pauliString hU μ ν]
    by_cases h : cliffordConjIndex U ν = μ
    · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, iff_false]
      cases cliffordConjSign U ν <;> simp [h2n]
    · simp [h]
  refine ⟨fun hdist ν hν μ h1 hd ↦ ?_, fun htr μ h1 hd ↦ ?_⟩
  · have hnot := (exists_encodedMatrixElem_eq_ite_iff_not_isLogicalAncillaPauli hk hU μ).mp
      (hdist μ h1 hd)
    rw [htr_zero]; intro heq; apply hnot
    have hνeq : cliffordConjIndex Uᴴ μ = ν := by
      rw [← heq]; exact cliffordConjIndex_conjTranspose_apply hU ν
    rwa [hνeq]
  · rw [exists_encodedMatrixElem_eq_ite_iff_not_isLogicalAncillaPauli hk hU μ]
    intro hlog
    have hzero := (htr_zero μ (cliffordConjIndex Uᴴ μ)).mp
      (htr (cliffordConjIndex Uᴴ μ) hlog μ h1 hd)
    exact hzero (cliffordConjIndex_apply_conjTranspose hU μ)

end Papers.arxiv_2608_18536
