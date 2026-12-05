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

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2608_18536.CliffordGroup

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity

/-!
# Random Matching Circuit Architecture and Depth-$T$ Encoders

This module formalizes the random-matching circuit architecture (Definition 2.2, and Equation
`\label{equation: encoder}`) of Emile
Anand, Elia Gorokhovsky, Jennifer Hritz, and Jingtong Sun, *Good Stabilizer Codes from Shallow
Clifford Circuits with Random Matchings* (`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.slotPairEquiv`,
  `Papers.arxiv_2608_18536.pairTupleEquiv`,
  `Papers.arxiv_2608_18536.matchingLayerMatrix`: unitary matrix of a parallel layer of $n / 2$
  two-qubit gates arranged on an ordered perfect matching $\sigma \in S_n$.
* `Papers.arxiv_2608_18536.pmfFinPi`,
  `Papers.arxiv_2608_18536.randomMatchingLayerDist`,
  `Papers.arxiv_2608_18536.randomMatchingCircuitDist`: finite product `PMF` over `Fin m`, random
  matching layer $\Gamma$, and depth-$T$ encoder $U_T = \Gamma^{(T)} \cdots \Gamma^{(1)}$.
* `Papers.arxiv_2608_18536.isClifford_of_mem_randomMatchingLayerDist_support`,
  `Papers.arxiv_2608_18536.isClifford_of_mem_randomMatchingCircuitDist_support`: preservation of
  the $n$-qubit Clifford group across layers and depth-$T$ encoders.

## Source correspondence

* `arxiv_ver.tex`:
  - Section 2.1, Definition 2.2 (`\label{definition: random matching layer}`, lines 264–267):
    `matchingLayerMatrix`, `randomMatchingLayerDist`.
  - Section 2.1, Equation `(equation: encoder)` (line 269): `randomMatchingCircuitDist`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped ENNReal

namespace Papers.arxiv_2608_18536

/-! ### 1. Matching Layers and Permutation-Indexed Gate Arrays -/

/-- Equivalence identifying `Fin (n / 2) × Fin 2` with `Fin n` for even $n$ via
$(k, 0) \mapsto 2k$ and $(k, 1) \mapsto 2k + 1$. -/
def slotPairEquiv {n : ℕ} (hn : Even n) : Fin (n / 2) × Fin 2 ≃ Fin n where
  toFun ka := if ka.2 = 0 then ⟨2 * ka.1.1, by omega⟩ else ⟨2 * ka.1.1 + 1, by omega⟩
  invFun i := (⟨i.1 / 2, by obtain ⟨m, hm⟩ := hn; omega⟩, if i.1 % 2 = 0 then 0 else 1)
  left_inv := by
    rintro ⟨⟨k, hk⟩, a⟩
    fin_cases a
    · refine Prod.ext (Fin.ext (by dsimp; omega)) ?_
      change (if (2 * k) % 2 = 0 then (0 : Fin 2) else 1) = 0
      rw [Nat.mul_mod_right]; rfl
    · refine Prod.ext (Fin.ext (by dsimp; omega)) ?_
      change (if (2 * k + 1) % 2 = 0 then (0 : Fin 2) else 1) = 1
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      simp [hmod]
  right_inv := by
    intro ⟨i, hi⟩
    by_cases hmod : i % 2 = 0 <;> simp [hmod, Fin.ext_iff] <;> omega

/-- Value of `slotPairEquiv` on `(k, 0)`. -/
@[simp, grind =] lemma slotPairEquiv_zero {n : ℕ} (hn : Even n) (k : Fin (n / 2)) :
    (slotPairEquiv hn (k, 0)).1 = 2 * k.1 := by
  simp [slotPairEquiv]

/-- Value of `slotPairEquiv` on `(k, 1)`. -/
@[simp, grind =] lemma slotPairEquiv_one {n : ℕ} (hn : Even n) (k : Fin (n / 2)) :
    (slotPairEquiv hn (k, 1)).1 = 2 * k.1 + 1 := by
  simp [slotPairEquiv]

/-- Equivalence `(Fin (n / 2) → Fin 2 → Fin 2) ≃ (Fin n → Fin 2)` induced by an ordered
perfect matching $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$ when $n$ is even. -/
def pairTupleEquiv {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n)) :
    (Fin (n / 2) → Fin 2 → Fin 2) ≃ (Fin n → Fin 2) where
  toFun x i :=
    let ka := ((slotPairEquiv hn).trans σ).symm i
    x ka.1 ka.2
  invFun y k a := y (σ (slotPairEquiv hn (k, a)))
  left_inv x := by
    funext k a
    dsimp only
    have hinv : ((slotPairEquiv hn).trans σ).symm (σ (slotPairEquiv hn (k, a))) = (k, a) :=
      ((slotPairEquiv hn).trans σ).symm_apply_apply (k, a)
    rw [hinv]
  right_inv y := by
    funext i
    dsimp only
    have happ : σ (slotPairEquiv hn (((slotPairEquiv hn).trans σ).symm i)) = i :=
      ((slotPairEquiv hn).trans σ).apply_symm_apply i
    exact congrArg y happ

/-- Inverse evaluation of `pairTupleEquiv`. -/
@[simp, grind =] lemma pairTupleEquiv_symm_apply {n : ℕ} (hn : Even n)
    (σ : Equiv.Perm (Fin n)) (y : Fin n → Fin 2) (k : Fin (n / 2)) (a : Fin 2) :
    (pairTupleEquiv hn σ).symm y k a = y (σ (slotPairEquiv hn (k, a))) := rfl

/-- Forward evaluation of `pairTupleEquiv` at a matched slot index `σ (slotPairEquiv hn (k, a))`. -/
@[simp, grind =] lemma pairTupleEquiv_apply_slot {n : ℕ} (hn : Even n)
    (σ : Equiv.Perm (Fin n)) (x : Fin (n / 2) → Fin 2 → Fin 2)
    (k : Fin (n / 2)) (a : Fin 2) :
    pairTupleEquiv hn σ x (σ (slotPairEquiv hn (k, a))) = x k a := by
  exact congrFun (congrFun ((pairTupleEquiv hn σ).symm_apply_apply x) k) a

/-- Unitary/operator matrix $\Gamma = \prod_{k=1}^{n/2} G_k$ obtained by applying the two-qubit
gates $G_k$ on the matched qubit pairs $(\sigma(2k), \sigma(2k+1))$ in parallel. -/
def matchingLayerMatrix {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n))
    (G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  (Matrix.piKronecker G).reindex (pairTupleEquiv hn σ) (pairTupleEquiv hn σ)

/-- Definitional expansion of `matchingLayerMatrix`. -/
lemma matchingLayerMatrix_def {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n))
    (G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    matchingLayerMatrix hn σ G =
      (Matrix.piKronecker G).reindex (pairTupleEquiv hn σ) (pairTupleEquiv hn σ) := rfl

/-- Entrywise evaluation of `matchingLayerMatrix`. -/
@[simp] lemma matchingLayerMatrix_apply {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n))
    (G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) (x y : Fin n → Fin 2) :
    matchingLayerMatrix hn σ G x y =
      ∏ k : Fin (n / 2),
        G k ((pairTupleEquiv hn σ).symm x k) ((pairTupleEquiv hn σ).symm y k) := by
  simp [matchingLayerMatrix_def, Matrix.piKronecker_apply]

/-- Applying the identity gate on every matched pair yields the $n$-qubit identity matrix. -/
@[simp] lemma matchingLayerMatrix_one {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n)) :
    matchingLayerMatrix hn σ (fun _ ↦ 1) = 1 := by
  rw [matchingLayerMatrix_def, Matrix.piKronecker_one]
  ext x y; simp [Matrix.one_apply, (pairTupleEquiv hn σ).symm.injective.eq_iff]

/-- Multiplication of matching-layer operators along the same matching $\sigma$ acts gatewise. -/
lemma matchingLayerMatrix_mul {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n))
    (G₁ G₂ : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    matchingLayerMatrix hn σ G₁ * matchingLayerMatrix hn σ G₂ =
      matchingLayerMatrix hn σ (fun k ↦ G₁ k * G₂ k) := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [matchingLayerMatrix_apply]
  rw [← Equiv.sum_comp (pairTupleEquiv hn σ)]
  simp only [Equiv.symm_apply_apply]
  have hpi := congr_fun₂ (Matrix.piKronecker_mul G₁ G₂)
    ((pairTupleEquiv hn σ).symm x) ((pairTupleEquiv hn σ).symm y)
  simpa [Matrix.mul_apply, Matrix.piKronecker_apply] using hpi

/-- Conjugate transpose of a matching-layer operator acts gatewise. -/
@[simp] lemma matchingLayerMatrix_conjTranspose {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n))
    (G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    (matchingLayerMatrix hn σ G)ᴴ = matchingLayerMatrix hn σ (fun k ↦ (G k)ᴴ) := by
  ext x y; simp [matchingLayerMatrix_def]

/-- Any parallel layer of two-qubit unitaries on an ordered matching is unitary. -/
lemma matchingLayerMatrix_mem_unitaryGroup {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n))
    {G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ}
    (hG : ∀ k, G k ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ) :
    matchingLayerMatrix hn σ G ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    matchingLayerMatrix_conjTranspose, matchingLayerMatrix_mul]
  have h1 : (fun k ↦ G k * (G k)ᴴ) = fun _ ↦ 1 := funext fun k ↦ by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hG k
  rw [h1, matchingLayerMatrix_one]

/-- Expressing an $n$-qubit Pauli string $\sigma_\nu$ as a `matchingLayerMatrix` of its
pair-grouped two-qubit Pauli strings induced by $\sigma$. -/
lemma pauliString_eq_matchingLayerMatrix {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n))
    (ν : Fin n → Fin 4) :
    pauliString ν =
      matchingLayerMatrix hn σ
        (fun k ↦ pauliString (fun a ↦ ν (σ (slotPairEquiv hn (k, a))))) := by
  ext x y
  simp only [matchingLayerMatrix_apply, pauliString_apply, pairTupleEquiv_symm_apply]
  calc
    ∏ i : Fin n, singlePauli (ν i) (x i) (y i)
        = ∏ ka : Fin (n / 2) × Fin 2,
            singlePauli (ν (σ (slotPairEquiv hn ka)))
              (x (σ (slotPairEquiv hn ka))) (y (σ (slotPairEquiv hn ka))) :=
          (Equiv.prod_comp ((slotPairEquiv hn).trans σ)
            fun i ↦ singlePauli (ν i) (x i) (y i)).symm
    _ = ∏ k : Fin (n / 2), ∏ a : Fin 2,
            singlePauli (ν (σ (slotPairEquiv hn (k, a))))
              (x (σ (slotPairEquiv hn (k, a)))) (y (σ (slotPairEquiv hn (k, a)))) :=
          Fintype.prod_prod_type _

/-- Conjugating an $n$-qubit Pauli string $\sigma_\nu$ by a matching layer $\Gamma(\sigma, G)$
conjugates the pair-grouped two-qubit Pauli strings independently. -/
lemma matchingLayerMatrix_conj_pauliString {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n))
    (G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) (ν : Fin n → Fin 4) :
    matchingLayerMatrix hn σ G * pauliString ν * (matchingLayerMatrix hn σ G)ᴴ =
      matchingLayerMatrix hn σ (fun k ↦
        G k * pauliString (fun a ↦ ν (σ (slotPairEquiv hn (k, a)))) * (G k)ᴴ) := by
  conv_lhs =>
    rw [pauliString_eq_matchingLayerMatrix hn σ ν, matchingLayerMatrix_conjTranspose,
      matchingLayerMatrix_mul, matchingLayerMatrix_mul]

private lemma exists_bool_prod_sign' {ι : Type*} [Fintype ι] (s : ι → Bool) :
    ∃ b : Bool, (∏ i : ι, (if s i then (-1 : ℂ) else 1)) = if b then (-1 : ℂ) else 1 := by
  classical
  refine Finset.prod_induction (fun i ↦ if s i then (-1 : ℂ) else 1)
    (fun c ↦ ∃ b : Bool, c = if b then (-1 : ℂ) else 1) ?_ ⟨false, by simp⟩ ?_
  · rintro _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩; exact ⟨xor b₁ b₂, by cases b₁ <;> cases b₂ <;> simp⟩
  · intro i _; exact ⟨s i, rfl⟩

/-- Any matching layer built from two-qubit Clifford gates belongs to the $n$-qubit Clifford group
$\mathcal{C}_n$. -/
theorem isClifford_matchingLayerMatrix {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n))
    {G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ}
    (hG : ∀ k, IsClifford (G k)) :
    IsClifford (matchingLayerMatrix hn σ G) := by
  refine ⟨matchingLayerMatrix_mem_unitaryGroup hn σ fun k ↦ (hG k).1, fun ν ↦ ?_⟩
  let νp : Fin (n / 2) → Fin 2 → Fin 4 := fun k a ↦ ν (σ (slotPairEquiv hn (k, a)))
  choose s μ hconj using fun k ↦ (hG k).2 (νp k)
  obtain ⟨b, hb⟩ := exists_bool_prod_sign' s
  let μ' : Fin n → Fin 4 := fun i ↦
    let ka := ((slotPairEquiv hn).trans σ).symm i
    μ ka.1 ka.2
  have hμ'_eq (k : Fin (n / 2)) (a : Fin 2) : μ' (σ (slotPairEquiv hn (k, a))) = μ k a := by
    have hinv : ((slotPairEquiv hn).trans σ).symm (σ (slotPairEquiv hn (k, a))) = (k, a) :=
      ((slotPairEquiv hn).trans σ).symm_apply_apply (k, a)
    change μ (((slotPairEquiv hn).trans σ).symm (σ (slotPairEquiv hn (k, a)))).1
      (((slotPairEquiv hn).trans σ).symm (σ (slotPairEquiv hn (k, a)))).2 = μ k a
    rw [hinv]
  refine ⟨b, μ', ?_⟩
  rw [matchingLayerMatrix_conj_pauliString]
  ext x y
  simp only [matchingLayerMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm :
      (∏ k : Fin (n / 2), (G k * pauliString (νp k) * (G k)ᴴ)
          ((pairTupleEquiv hn σ).symm x k) ((pairTupleEquiv hn σ).symm y k)) =
      (if b then (-1 : ℂ) else 1) *
        ∏ k : Fin (n / 2), pauliString (μ k)
          ((pairTupleEquiv hn σ).symm x k) ((pairTupleEquiv hn σ).symm y k) := by
    simp_rw [hconj, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, hb]
  rw [hterm]; congr 1
  have hP := congr_fun₂ (pauliString_eq_matchingLayerMatrix hn σ μ') x y
  simp only [matchingLayerMatrix_apply] at hP
  rw [hP]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  congr 1; funext a; exact (hμ'_eq k a).symm

/-- Applying parallel single-qubit gates $L_i$ via matched two-qubit tensor gates
$L_{\sigma(2k)} \otimes L_{\sigma(2k+1)}$ reproduces $\bigotimes_{i=1}^n L_i$. -/
theorem matchingLayerMatrix_piKronecker_single {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n))
    (L : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    matchingLayerMatrix hn σ
        (fun k ↦ Matrix.piKronecker (fun a ↦ L (σ (slotPairEquiv hn (k, a))))) =
      Matrix.piKronecker L := by
  ext x y
  simp only [matchingLayerMatrix_apply, Matrix.piKronecker_apply, pairTupleEquiv_symm_apply]
  calc
    ∏ k : Fin (n / 2), ∏ a : Fin 2,
        L (σ (slotPairEquiv hn (k, a))) (x (σ (slotPairEquiv hn (k, a))))
          (y (σ (slotPairEquiv hn (k, a))))
        = ∏ ka : Fin (n / 2) × Fin 2,
            L (σ (slotPairEquiv hn ka)) (x (σ (slotPairEquiv hn ka)))
              (y (σ (slotPairEquiv hn ka))) :=
          (Fintype.prod_prod_type (fun ka : Fin (n / 2) × Fin 2 ↦
            L (σ (slotPairEquiv hn ka)) (x (σ (slotPairEquiv hn ka)))
              (y (σ (slotPairEquiv hn ka))))).symm
    _ = ∏ i : Fin n, L i (x i) (y i) :=
          Equiv.prod_comp ((slotPairEquiv hn).trans σ) fun i ↦ L i (x i) (y i)

/-! ### 2. Finite Product `PMF` and Random Matching Layer / Circuit Distributions -/

/-- Finite independent product probability mass function over `Fin m`. -/
def pmfFinPi {α : Type*} : {m : ℕ} → (Fin m → PMF α) → PMF (Fin m → α)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, p =>
      (p 0).bind fun x₀ ↦
        (pmfFinPi (fun i ↦ p i.succ)).bind fun xs ↦
          PMF.pure (Fin.cons x₀ xs)

/-- Zero-length product `pmfFinPi` is the point mass on `Fin.elim0`. -/
@[simp] lemma pmfFinPi_zero {α : Type*} (p : Fin 0 → PMF α) :
    pmfFinPi p = PMF.pure Fin.elim0 := rfl

/-- Inductive step of `pmfFinPi`. -/
lemma pmfFinPi_succ {α : Type*} {m : ℕ} (p : Fin (m + 1) → PMF α) :
    pmfFinPi p =
      (p 0).bind fun x₀ ↦
        (pmfFinPi (fun i ↦ p i.succ)).bind fun xs ↦
          PMF.pure (Fin.cons x₀ xs) := rfl

/-- Probability mass evaluation of `pmfFinPi`: `pmfFinPi p f = ∏ i, p i (f i)`. -/
@[simp] theorem pmfFinPi_apply {α : Type*} :
    ∀ {m : ℕ} (p : Fin m → PMF α) (f : Fin m → α), pmfFinPi p f = ∏ i : Fin m, p i (f i)
  | 0, p, f => by
    have hf : f = Fin.elim0 := Subsingleton.elim _ _
    subst hf; simp [pmfFinPi_zero]
  | m + 1, p, f => by
    classical
    rw [pmfFinPi_succ, PMF.bind_apply, Fin.prod_univ_succ]
    have hinner (x₀ : α) :
        (pmfFinPi (fun i ↦ p i.succ)).bind (fun xs ↦ PMF.pure (Fin.cons x₀ xs)) f =
          (if x₀ = f 0 then 1 else 0) * ∏ i : Fin m, p i.succ (f i.succ) := by
      rw [PMF.bind_apply]
      have heq (xs : Fin m → α) :
          (Fin.cons x₀ xs = f) ↔ (x₀ = f 0 ∧ xs = Fin.tail f) :=
        ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩,
          fun ⟨hx, hxs⟩ ↦ by rw [hx, hxs, Fin.cons_self_tail]⟩
      by_cases hx : x₀ = f 0
      · rw [ite_eq_left hx, one_mul, tsum_eq_single (Fin.tail f)]
        · rw [pmfFinPi_apply, PMF.pure_apply, ite_eq_left ((heq _).mpr ⟨hx, rfl⟩).symm, mul_one]
          rfl
        · intro xs hne
          have hnot : f ≠ Fin.cons x₀ xs := fun hc ↦ hne ((heq xs).mp hc.symm).2
          simp [PMF.pure_apply, ite_eq_right hnot]
      · rw [ite_eq_right hx, zero_mul]
        refine tsum_eq_zero_iff.mpr fun xs ↦ ?_
        have hnot : f ≠ Fin.cons x₀ xs := fun hc ↦ hx ((heq xs).mp hc.symm).1
        simp [PMF.pure_apply, ite_eq_right hnot]
    simp_rw [hinner]
    rw [tsum_eq_single (f 0)]
    · simp
    · intro x₀ hx; simp [ite_eq_right hx]

/-- Support membership characterization for `pmfFinPi`. -/
lemma pmfFinPi_mem_support_iff {α : Type*} {m : ℕ}
    (p : Fin m → PMF α) (f : Fin m → α) :
    f ∈ (pmfFinPi p).support ↔ ∀ i : Fin m, f i ∈ (p i).support := by
  simp [PMF.mem_support_iff, pmfFinPi_apply, Finset.prod_eq_zero_iff]

/-- Mapping coordinatewise over `pmfFinPi` commutes with `pmfFinPi`. -/
theorem pmfFinPi_map {α β : Type*} :
    ∀ {m : ℕ} (p : Fin m → PMF α) (f : Fin m → α → β),
      (pmfFinPi p).map (fun x i ↦ f i (x i)) = pmfFinPi (fun i ↦ (p i).map (f i))
  | 0, p, f => by
    rw [pmfFinPi_zero, pmfFinPi_zero, PMF.pure_map]
    congr 1; exact Subsingleton.elim _ _
  | m + 1, p, f => by
    rw [pmfFinPi_succ, pmfFinPi_succ, PMF.map_bind]
    simp only [PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def]
    refine congrArg ((p 0).bind) (funext fun x₀ ↦ ?_)
    have ih := pmfFinPi_map (fun i : Fin m ↦ p i.succ) (fun i ↦ f i.succ)
    rw [← ih, PMF.bind_map]
    refine congrArg ((pmfFinPi (fun i : Fin m ↦ p i.succ)).bind) (funext fun xs ↦ ?_)
    congr 1; funext i; refine Fin.cases rfl (fun _ ↦ rfl) i

/-- **Definition 2.2 (Random matching layer $\Gamma$,
lines 264–267)**: samples a uniformly random permutation $\sigma \in S_n$ defining an ordered
perfect matching of $[n]$, together with $n / 2$ independent two-qubit gates $G_k \sim p_2$, and
outputs $\prod_k G_k$ acting on the matched qubit pairs. -/
def randomMatchingLayerDist {n : ℕ} (hn : Even n)
    (p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)) :
    PMF (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  (PMF.uniformFintype (Equiv.Perm (Fin n))).bind fun σ ↦
    (pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).map (matchingLayerMatrix hn σ)

/-- Definitional unfolding of `randomMatchingLayerDist`. -/
lemma randomMatchingLayerDist_def {n : ℕ} (hn : Even n)
    (p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)) :
    randomMatchingLayerDist hn p₂ =
      (PMF.uniformFintype (Equiv.Perm (Fin n))).bind fun σ ↦
        (pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).map (matchingLayerMatrix hn σ) := rfl

/-- **Equation `(equation: encoder)` (Depth-$T$ random matching circuit $U_T$, line 269)**:
$U_T = \Gamma^{(T)} \Gamma^{(T-1)} \cdots \Gamma^{(1)}$, where each layer $\Gamma^{(t)}$ is drawn
independently from `randomMatchingLayerDist hn p₂`. -/
def randomMatchingCircuitDist {n : ℕ} (hn : Even n)
    (p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)) :
    ℕ → PMF (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
  | 0 => PMF.pure 1
  | T + 1 =>
      (randomMatchingCircuitDist hn p₂ T).bind fun V ↦
        (randomMatchingLayerDist hn p₂).bind fun Γ ↦
          PMF.pure (Γ * V)

/-- Depth-$0$ random matching circuit is the identity matrix. -/
@[simp] lemma randomMatchingCircuitDist_zero {n : ℕ} (hn : Even n)
    (p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)) :
    randomMatchingCircuitDist hn p₂ 0 = PMF.pure 1 := rfl

/-- Inductive step of `randomMatchingCircuitDist`: left-multiplying by an independent layer. -/
lemma randomMatchingCircuitDist_succ {n : ℕ} (hn : Even n)
    (p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)) (T : ℕ) :
    randomMatchingCircuitDist hn p₂ (T + 1) =
      (randomMatchingCircuitDist hn p₂ T).bind fun V ↦
        (randomMatchingLayerDist hn p₂).bind fun Γ ↦
          PMF.pure (Γ * V) := rfl

/-- Every sample in the support of a random matching layer derived from a Clifford-supported
distribution $p_2$ is an $n$-qubit Clifford operator. -/
theorem isClifford_of_mem_randomMatchingLayerDist_support {n : ℕ} (hn : Even n)
    {p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)}
    (hp₂ : ∀ G ∈ p₂.support, IsClifford G)
    {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : U ∈ (randomMatchingLayerDist hn p₂).support) : IsClifford U := by
  rw [randomMatchingLayerDist_def, PMF.mem_support_bind_iff] at hU
  rcases hU with ⟨σ, _, hU⟩
  rw [PMF.mem_support_map_iff] at hU
  rcases hU with ⟨G, hG, rfl⟩
  rw [pmfFinPi_mem_support_iff] at hG
  exact isClifford_matchingLayerMatrix hn σ fun k ↦ hp₂ (G k) (hG k)

/-- Every sample in the support of a depth-$T$ random matching circuit derived from a
Clifford-supported distribution $p_2$ is an $n$-qubit Clifford operator. -/
theorem isClifford_of_mem_randomMatchingCircuitDist_support {n : ℕ} (hn : Even n)
    {p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)}
    (hp₂ : ∀ G ∈ p₂.support, IsClifford G) :
    ∀ {T : ℕ} {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ},
      U ∈ (randomMatchingCircuitDist hn p₂ T).support → IsClifford U
  | 0, _, hU => by
    rw [randomMatchingCircuitDist_zero, PMF.mem_support_pure_iff] at hU
    subst hU; exact isClifford_one
  | T + 1, U, hU => by
    rw [randomMatchingCircuitDist_succ, PMF.mem_support_bind_iff] at hU
    rcases hU with ⟨V, hV, hU⟩
    rw [PMF.mem_support_bind_iff] at hU
    rcases hU with ⟨Γ, hΓ, hU⟩
    rw [PMF.mem_support_pure_iff] at hU
    subst hU
    exact (isClifford_of_mem_randomMatchingLayerDist_support hn hp₂ hΓ).mul
      (isClifford_of_mem_randomMatchingCircuitDist_support hn hp₂ hV)

end Papers.arxiv_2608_18536
