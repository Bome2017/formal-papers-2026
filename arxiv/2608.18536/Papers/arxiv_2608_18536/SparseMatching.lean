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

public import Papers.arxiv_2608_18536.CircuitEnsemble
public import Papers.arxiv_2608_18536.CodeDistance

import Mathlib.Tactic.Positivity

/-!
# Sparse Random-Matching Circuits, Operator Support, and Forward Light Cones

This module formalizes the sparse random-matching circuit ensemble, operator support preservation,
and forward light cones used in Proposition A.2 (`\label{prop: light-cone}`, lines 193–200 and
Appendix A.2, lines 1130–1165) of Emile Anand, Elia Gorokhovsky, Jennifer Hritz, and Jingtong
Sun, *Good Stabilizer Codes from Shallow Clifford Circuits with Random Matchings*
(`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.embedTwoQubitGate`,
  `Papers.arxiv_2608_18536.sparseMatchingLayerMatrix`,
  `Papers.arxiv_2608_18536.sparseMatchingCircuitDist`: sparse depth-$T$ random-matching circuit
  model applying arbitrary two-qubit unitary gates on $B_r \le n / 2$ uniformly random disjoint
  pairs at layer $r$.
* `Papers.arxiv_2608_18536.SupportedOn`: operator support predicate on $S \subseteq [n]$.
* `Papers.arxiv_2608_18536.stepLightCone`, `Papers.arxiv_2608_18536.circuitLightCone`: forward
  light cone $L_r(i)$ of qubit $i$ under a sequence of matchings.
* `Papers.arxiv_2608_18536.supportedOn_conj_sparseMatchingLayerMatrix`,
  `Papers.arxiv_2608_18536.pauliSupport_subset_of_supportedOn`: light-cone support propagation
  and Pauli support inclusion.

## Source correspondence

* `arxiv_ver.tex`:
  - Section 1.3, Proposition A.2 (lines 193–200).
  - Appendix A.2, Proposition A.2 (`\label{prop: light-cone}`, lines 1130–1156).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped ENNReal

namespace Papers.arxiv_2608_18536

/-! ### 1. Sparse Matching Layers and Circuit Ensemble -/

/-- Embedding of a two-qubit gate $G$ on distinct qubits $(u, v)$ of an $n$-qubit system, acting as
the identity on all other qubits $[n] \setminus \{u, v\}$. -/
def embedTwoQubitGate {n : ℕ} (u v : Fin n) (_huv : u ≠ v)
    (G : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y ↦
    (if ∀ j : Fin n, j ≠ u → j ≠ v → x j = y j then 1 else 0) * G ![x u, x v] ![y u, y v]

/-- Entrywise evaluation of `embedTwoQubitGate`. -/
@[simp] lemma embedTwoQubitGate_apply {n : ℕ} (u v : Fin n) (huv : u ≠ v)
    (G : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) (x y : Fin n → Fin 2) :
    embedTwoQubitGate u v huv G x y =
      (if ∀ j : Fin n, j ≠ u → j ≠ v → x j = y j then 1 else 0) * G ![x u, x v] ![y u, y v] :=
  rfl

/-- Embedding the two-qubit identity yields the $n$-qubit identity matrix. -/
@[simp] lemma embedTwoQubitGate_one {n : ℕ} (u v : Fin n) (huv : u ≠ v) :
    embedTwoQubitGate u v huv 1 = 1 := by
  ext x y
  rw [embedTwoQubitGate_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy]
    by_cases hout : ∀ j : Fin n, j ≠ u → j ≠ v → x j = y j
    · rw [ite_eq_left hout]
      have hne : ![x u, x v] ≠ ![y u, y v] := by
        intro heq
        apply hxy; funext j
        by_cases hju : j = u
        · subst hju; simpa using congrFun heq 0
        · by_cases hjv : j = v
          · subst hjv; simpa using congrFun heq 1
          · exact hout j hju hjv
      rw [ite_eq_right hne, mul_zero]
    · rw [ite_eq_right hout, zero_mul]

/-- Conjugate transpose of an embedded two-qubit gate equals the embedding of $G^\dagger$. -/
@[simp] lemma embedTwoQubitGate_conjTranspose {n : ℕ} (u v : Fin n) (huv : u ≠ v)
    (G : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    (embedTwoQubitGate u v huv G)ᴴ = embedTwoQubitGate u v huv Gᴴ := by
  ext x y
  simp only [conjTranspose_apply, embedTwoQubitGate_apply, star_mul']
  by_cases hout : ∀ j : Fin n, j ≠ u → j ≠ v → x j = y j
  · have hout' : ∀ j : Fin n, j ≠ u → j ≠ v → y j = x j :=
      fun j h1 h2 ↦ (hout j h1 h2).symm
    rw [ite_eq_left hout, ite_eq_left hout']
    simp
  · have hout' : ¬ ∀ j : Fin n, j ≠ u → j ≠ v → y j = x j :=
      fun h ↦ hout fun j h1 h2 ↦ (h j h1 h2).symm
    rw [ite_eq_right hout, ite_eq_right hout']
    simp

private def twoBitVecEquiv : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun v := (v 0, v 1)
  invFun ab := ![ab.1, ab.2]
  left_inv v := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl

/-- Multiplication of embedded two-qubit gates on the same pair `(u, v)`. -/
lemma embedTwoQubitGate_mul {n : ℕ} (u v : Fin n) (huv : u ≠ v)
    (G₁ G₂ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    embedTwoQubitGate u v huv G₁ * embedTwoQubitGate u v huv G₂ =
      embedTwoQubitGate u v huv (G₁ * G₂) := by
  ext x z
  rw [Matrix.mul_apply, embedTwoQubitGate_apply]
  by_cases hxz : ∀ j : Fin n, j ≠ u → j ≠ v → x j = z j
  · rw [ite_eq_left hxz, one_mul]
    let f : Fin 2 × Fin 2 → Fin n → Fin 2 := fun ab j ↦
      if j = u then ab.1 else if j = v then ab.2 else x j
    have hsum_zero : ∀ y : Fin n → Fin 2,
        y ∉ Finset.univ.image f →
          embedTwoQubitGate u v huv G₁ x y * embedTwoQubitGate u v huv G₂ y z = 0 := fun y hy ↦ by
      have hex : ∃ j : Fin n, j ≠ u ∧ j ≠ v ∧ x j ≠ y j := by
        by_contra hall; push Not at hall
        apply hy; refine Finset.mem_image.mpr ⟨(y u, y v), Finset.mem_univ _, funext fun j ↦ ?_⟩
        by_cases hju : j = u
        · subst hju; simp [f]
        · by_cases hjv : j = v
          · subst hjv; simp [f, huv.symm]
          · simp [f, hju, hjv, hall j hju hjv]
      rcases hex with ⟨j, hju, hjv, hjne⟩
      have hn : ¬ ∀ k : Fin n, k ≠ u → k ≠ v → x k = y k := fun h ↦ hjne (h j hju hjv)
      rw [embedTwoQubitGate_apply, ite_eq_right hn, zero_mul, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
      (fun y _ hy ↦ hsum_zero y hy)]
    have hinj : ∀ a ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
        ∀ b ∈ (Finset.univ : Finset (Fin 2 × Fin 2)), f a = f b → a = b := by
      intro a _ b _ hab
      have hu := congrFun hab u
      have hv := congrFun hab v
      simp only [f, ↓reduceIte, huv.symm] at hu hv
      exact Prod.ext hu hv
    rw [Finset.sum_image hinj]
    have hterm (ab : Fin 2 × Fin 2) :
        embedTwoQubitGate u v huv G₁ x (f ab) * embedTwoQubitGate u v huv G₂ (f ab) z =
          G₁ ![x u, x v] ![ab.1, ab.2] * G₂ ![ab.1, ab.2] ![z u, z v] := by
      have hx : ∀ j : Fin n, j ≠ u → j ≠ v → x j = f ab j := fun j h1 h2 ↦ by
        simp [f, h1, h2]
      have hz : ∀ j : Fin n, j ≠ u → j ≠ v → f ab j = z j := fun j h1 h2 ↦ by
        simp [f, h1, h2, hxz j h1 h2]
      have hfu : f ab u = ab.1 := by simp [f]
      have hfv : f ab v = ab.2 := by simp [f, huv.symm]
      rw [embedTwoQubitGate_apply, embedTwoQubitGate_apply, ite_eq_left hx, ite_eq_left hz,
        one_mul, one_mul, hfu, hfv]
    simp_rw [hterm]
    rw [Matrix.mul_apply, ← Equiv.sum_comp twoBitVecEquiv.symm]
    rfl
  · rw [ite_eq_right hxz, zero_mul]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases h1 : ∀ j : Fin n, j ≠ u → j ≠ v → x j = y j
    · have h2 : ¬ ∀ j : Fin n, j ≠ u → j ≠ v → y j = z j := fun h ↦
        hxz fun j hju hjv ↦ (h1 j hju hjv).trans (h j hju hjv)
      rw [embedTwoQubitGate_apply u v huv G₂, ite_eq_right h2, zero_mul, mul_zero]
    · rw [embedTwoQubitGate_apply u v huv G₁, ite_eq_right h1, zero_mul, zero_mul]

/-- Embedding a two-qubit unitary gate produces an $n$-qubit unitary gate. -/
lemma embedTwoQubitGate_mem_unitaryGroup {n : ℕ} (u v : Fin n) (huv : u ≠ v)
    {G : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ}
    (hG : G ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ) :
    embedTwoQubitGate u v huv G ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    embedTwoQubitGate_conjTranspose, embedTwoQubitGate_mul]
  have h1 : G * Gᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hG
  rw [h1, embedTwoQubitGate_one]

/-- First endpoint $\sigma(2m)$ of the $m$-th matched pair in a sparse matching layer. -/
def sparsePairLeft {n b : ℕ} (hb : 2 * b ≤ n) (σ : Equiv.Perm (Fin n)) (m : Fin b) : Fin n :=
  σ ⟨2 * m.1, by omega⟩

/-- Second endpoint $\sigma(2m + 1)$ of the $m$-th matched pair in a sparse matching layer. -/
def sparsePairRight {n b : ℕ} (hb : 2 * b ≤ n) (σ : Equiv.Perm (Fin n)) (m : Fin b) : Fin n :=
  σ ⟨2 * m.1 + 1, by omega⟩

/-- Distinctness of the two endpoints of the $m$-th pair. -/
lemma sparsePairLeft_ne_right {n b : ℕ} (hb : 2 * b ≤ n) (σ : Equiv.Perm (Fin n)) (m : Fin b) :
    sparsePairLeft hb σ m ≠ sparsePairRight hb σ m := fun h ↦ by
  have hv := congrArg Fin.val (σ.injective h)
  dsimp at hv; omega

/-- Distinct pairs in a sparse matching layer are disjoint. -/
lemma sparsePair_disjoint {n b : ℕ} (hb : 2 * b ≤ n) (σ : Equiv.Perm (Fin n))
    {k m : Fin b} (hkm : k ≠ m) :
    sparsePairLeft hb σ k ≠ sparsePairLeft hb σ m ∧
      sparsePairLeft hb σ k ≠ sparsePairRight hb σ m ∧
      sparsePairRight hb σ k ≠ sparsePairLeft hb σ m ∧
      sparsePairRight hb σ k ≠ sparsePairRight hb σ m := by
  have hne : k.1 ≠ m.1 := Fin.val_ne_of_ne hkm
  refine ⟨fun h ↦ hne ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ hne ?_⟩
  · have hv := congrArg Fin.val (σ.injective h); dsimp at hv; omega
  · have hv := congrArg Fin.val (σ.injective h); dsimp at hv; omega
  · have hv := congrArg Fin.val (σ.injective h); dsimp at hv; omega
  · have hv := congrArg Fin.val (σ.injective h); dsimp at hv; omega

/-- Sequential product of the first $m$ embedded two-qubit gates on a sparse matching. -/
def sparseLayerPrefix {n b : ℕ} (hb : 2 * b ≤ n) (σ : Equiv.Perm (Fin n))
    (G : Fin b → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    (m : ℕ) → m ≤ b → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ
  | 0, _ => 1
  | m + 1, hm =>
      embedTwoQubitGate (sparsePairLeft hb σ ⟨m, hm⟩) (sparsePairRight hb σ ⟨m, hm⟩)
        (sparsePairLeft_ne_right hb σ ⟨m, hm⟩) (G ⟨m, hm⟩) *
      sparseLayerPrefix hb σ G m (Nat.le_of_succ_le hm)

/-- Parallel sparse matching layer placing gates $G_0, \dots, G_{b-1}$ on the $b$ disjoint pairs
$(\sigma(2m), \sigma(2m+1))$. -/
def sparseMatchingLayerMatrix {n b : ℕ} (hb : 2 * b ≤ n) (σ : Equiv.Perm (Fin n))
    (G : Fin b → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  sparseLayerPrefix hb σ G b le_rfl

/-- A sparse matching layer built from two-qubit unitaries is unitary. -/
lemma sparseMatchingLayerMatrix_mem_unitaryGroup {n b : ℕ} (hb : 2 * b ≤ n)
    (σ : Equiv.Perm (Fin n)) (G : Fin b → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)
    (hG : ∀ m : Fin b, G m ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ) :
    sparseMatchingLayerMatrix hb σ G ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  have hpref : ∀ (m : ℕ) (hm : m ≤ b),
      sparseLayerPrefix hb σ G m hm ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := fun m ↦ by
    induction m with
    | zero => intro _; exact OneMemClass.one_mem _
    | succ m ih =>
      intro hm
      exact Submonoid.mul_mem _
        (embedTwoQubitGate_mem_unitaryGroup _ _ _ (hG ⟨m, hm⟩))
        (ih (Nat.le_of_succ_le hm))
  exact hpref b le_rfl

/-- Ensemble of $T$ independent sparse random-matching layers: layer $r$ samples a uniformly
random permutation $\sigma_r \in S_n$ (defining $B_r \le n / 2$ disjoint pairs) and conditional
two-qubit gates $G_r \sim g_r(\sigma_r)$, multiplying $\Gamma^{(T)} \cdots \Gamma^{(1)}$ onto the
state matrix. -/
def sparseMatchingCircuitDist {n : ℕ} (T : ℕ) (B : ℕ → ℕ)
    (hB : ∀ r < T, 2 * B r ≤ n)
    (gDist : (r : ℕ) → Equiv.Perm (Fin n) →
      PMF (Fin (B r) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)) :
    (t : ℕ) → t ≤ T → PMF (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
  | 0, _ => PMF.pure 1
  | t + 1, ht =>
      (sparseMatchingCircuitDist T B hB gDist t (Nat.le_of_succ_le ht)).bind fun V ↦
        (PMF.uniformFintype (Equiv.Perm (Fin n))).bind fun σ ↦
          (gDist t σ).bind fun G ↦
            PMF.pure (sparseMatchingLayerMatrix (hB t ht) σ G * V)

/-! ### 2. Operator Support and Forward Light Cone -/

/-- Operator $A$ is supported on a subset $S \subseteq \mathrm{Fin}\,n$ if $A$ acts as the
identity on $[n] \setminus S$ and depends only on the coordinates in $S$. -/
def SupportedOn {n : ℕ} (S : Finset (Fin n))
    (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) : Prop :=
  ∃ B : (↥S → Fin 2) → (↥S → Fin 2) → ℂ,
    ∀ x y : Fin n → Fin 2,
      A x y = (if ∀ j : Fin n, j ∉ S → x j = y j then 1 else 0) *
        B (fun j ↦ x j.1) (fun j ↦ y j.1)

/-- The single-qubit Pauli operator $X_i$ is supported on $\{i\}$. -/
lemma supportedOn_pauliX_singleton {n : ℕ} (i : Fin n) :
    SupportedOn ({i} : Finset (Fin n))
      (pauliString (Function.update (0 : Fin n → Fin 4) i 1)) := by
  refine ⟨fun a b ↦ singlePauli 1 (a ⟨i, Finset.mem_singleton_self i⟩)
      (b ⟨i, Finset.mem_singleton_self i⟩), fun x y ↦ ?_⟩
  rw [pauliString_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : singlePauli (Function.update (0 : Fin n → Fin 4) i 1 i) (x i) (y i) =
      singlePauli 1 (x i) (y i) := by simp
  have hrest :
      (∏ j ∈ Finset.univ.erase i,
          singlePauli (Function.update (0 : Fin n → Fin 4) i 1 j) (x j) (y j)) =
        if ∀ j : Fin n, j ∉ ({i} : Finset (Fin n)) → x j = y j then 1 else 0 := by
    have hfac (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
        singlePauli (Function.update (0 : Fin n → Fin 4) i 1 j) (x j) (y j) =
          if x j = y j then (1 : ℂ) else 0 := by
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [Function.update_of_ne hne, singlePauli_zero, Matrix.one_apply]
    rw [Finset.prod_congr rfl hfac]
    by_cases hall : ∀ j : Fin n, j ∉ ({i} : Finset (Fin n)) → x j = y j
    · rw [ite_eq_left hall]
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hne : j ∉ ({i} : Finset (Fin n)) := by simpa using (Finset.mem_erase.mp hj).1
      rw [ite_eq_left (hall j hne)]
    · rw [ite_eq_right hall]
      push Not at hall
      rcases hall with ⟨j, hj, hjne⟩
      have hmem : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨by simpa using hj, Finset.mem_univ _⟩
      exact Finset.prod_eq_zero hmem (ite_eq_right hjne)
  rw [hi, hrest, mul_comm]

/-- Support monotonicity under enlarging `S ⊆ T`. -/
lemma supportedOn_mono {n : ℕ} {S T : Finset (Fin n)} (hST : S ⊆ T)
    {A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hA : SupportedOn S A) :
    SupportedOn T A := by
  rcases hA with ⟨B, hB⟩
  refine ⟨fun a b ↦ (if ∀ j : ↥T, j.1 ∉ S → a j = b j then 1 else 0) *
      B (fun j ↦ a ⟨j.1, hST j.2⟩) (fun j ↦ b ⟨j.1, hST j.2⟩), fun x y ↦ ?_⟩
  rw [hB x y, ← mul_assoc]
  congr 1
  by_cases hS : ∀ j : Fin n, j ∉ S → x j = y j
  · have hT : ∀ j : Fin n, j ∉ T → x j = y j := fun j hj ↦ hS j fun hjS ↦ hj (hST hjS)
    have hTS : ∀ j : ↥T, j.1 ∉ S → x j.1 = y j.1 := fun j hj ↦ hS j.1 hj
    rw [ite_eq_left hS, ite_eq_left hT, ite_eq_left hTS, mul_one]
  · rw [ite_eq_right hS]
    by_cases hT : ∀ j : Fin n, j ∉ T → x j = y j
    · have hnot : ¬ ∀ j : ↥T, j.1 ∉ S → x j.1 = y j.1 := fun hall ↦ hS fun j hjS ↦ by
        by_cases hjT : j ∈ T
        · exact hall ⟨j, hjT⟩ hjS
        · exact hT j hjT
      rw [ite_eq_left hT, ite_eq_right hnot, mul_zero]
    · rw [ite_eq_right hT, zero_mul]

/-- Multiplying two operators supported on $S$ stays supported on $S$. -/
lemma supportedOn_mul {n : ℕ} {S : Finset (Fin n)}
    {A₁ A₂ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (h₁ : SupportedOn S A₁) (h₂ : SupportedOn S A₂) : SupportedOn S (A₁ * A₂) := by
  rcases h₁ with ⟨B₁, hB₁⟩
  rcases h₂ with ⟨B₂, hB₂⟩
  refine ⟨fun a c ↦ ∑ b : ↥S → Fin 2, B₁ a b * B₂ b c, fun x z ↦ ?_⟩
  rw [Matrix.mul_apply]
  by_cases hxz : ∀ j : Fin n, j ∉ S → x j = z j
  · rw [ite_eq_left hxz, one_mul]
    let f : (↥S → Fin 2) → Fin n → Fin 2 := fun b j ↦ if hj : j ∈ S then b ⟨j, hj⟩ else x j
    have hzero : ∀ y : Fin n → Fin 2,
        y ∉ Finset.univ.image f → A₁ x y * A₂ y z = 0 := fun y hy ↦ by
      have hex : ∃ j : Fin n, j ∉ S ∧ x j ≠ y j := by
        by_contra hall; push Not at hall
        apply hy
        refine Finset.mem_image.mpr ⟨fun j ↦ y j.1, Finset.mem_univ _, funext fun j ↦ ?_⟩
        by_cases hj : j ∈ S
        · simp [f, hj]
        · rw [show f (fun j : ↥S ↦ y j.1) j = x j by simp [f, hj]]
          exact hall j hj
      rcases hex with ⟨j, hj, hjne⟩
      have hnot : ¬ ∀ k : Fin n, k ∉ S → x k = y k := fun h ↦ hjne (h j hj)
      rw [hB₁ x y, ite_eq_right hnot, zero_mul, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
      (fun y _ hy ↦ hzero y hy)]
    have hinj : ∀ a ∈ (Finset.univ : Finset (↥S → Fin 2)),
        ∀ b ∈ (Finset.univ : Finset (↥S → Fin 2)), f a = f b → a = b := by
      intro a _ b _ hab
      funext j
      have hj := congrFun hab j.1
      simpa [f, j.2] using hj
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hx : ∀ j : Fin n, j ∉ S → x j = f b j := fun j hj ↦ by simp [f, hj]
    have hz : ∀ j : Fin n, j ∉ S → f b j = z j := fun j hj ↦ by simp [f, hj, hxz j hj]
    have hfb : (fun j : ↥S ↦ f b j.1) = b := funext fun j ↦ by simp [f, j.2]
    rw [hB₁ x (f b), hB₂ (f b) z, hfb, ite_eq_left hx, ite_eq_left hz, one_mul, one_mul]
  · rw [ite_eq_right hxz, zero_mul]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [hB₁ x y, hB₂ y z]
    by_cases h1 : ∀ j : Fin n, j ∉ S → x j = y j
    · have h2 : ¬ ∀ j : Fin n, j ∉ S → y j = z j := fun h ↦
        hxz fun j hj ↦ (h1 j hj).trans (h j hj)
      rw [ite_eq_right h2, zero_mul, mul_zero]
    · rw [ite_eq_right h1, zero_mul, zero_mul]

/-- Any embedded two-qubit gate on $\{u, v\}$ is supported on $\{u, v\}$. -/
lemma supportedOn_embedTwoQubitGate {n : ℕ} (u v : Fin n) (huv : u ≠ v)
    (G : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    SupportedOn ({u, v} : Finset (Fin n)) (embedTwoQubitGate u v huv G) := by
  refine ⟨fun a b ↦ G ![a ⟨u, by simp⟩, a ⟨v, by simp⟩] ![b ⟨u, by simp⟩, b ⟨v, by simp⟩],
    fun x y ↦ ?_⟩
  rw [embedTwoQubitGate_apply]
  have heq : (∀ j : Fin n, j ≠ u → j ≠ v → x j = y j) ↔
      (∀ j : Fin n, j ∉ ({u, v} : Finset (Fin n)) → x j = y j) := by
    simp [and_imp]
  by_cases hout : ∀ j : Fin n, j ≠ u → j ≠ v → x j = y j
  · rw [ite_eq_left hout, ite_eq_left (heq.mp hout)]
  · rw [ite_eq_right hout, ite_eq_right (mt heq.mpr hout)]

/-- An embedded two-qubit gate on $\{u, v\}$ with $u, v \notin S$ commutes with any operator
supported on $S$, hence leaves it invariant under unitary conjugation. -/
lemma embedTwoQubitGate_conj_of_disjoint {n : ℕ} {S : Finset (Fin n)} {u v : Fin n} (huv : u ≠ v)
    (hu : u ∉ S) (hv : v ∉ S) {G : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ}
    (hG : G ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ)
    {A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hA : SupportedOn S A) :
    embedTwoQubitGate u v huv G * A * (embedTwoQubitGate u v huv G)ᴴ = A := by
  have hcomm : embedTwoQubitGate u v huv G * A = A * embedTwoQubitGate u v huv G := by
    rcases hA with ⟨B, hB⟩
    ext x z
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let y₀ : Fin n → Fin 2 := fun j ↦ if j = u ∨ j = v then z j else x j
    let y₁ : Fin n → Fin 2 := fun j ↦ if j = u ∨ j = v then x j else z j
    have hL_single : ∀ y : Fin n → Fin 2, y ≠ y₀ →
        embedTwoQubitGate u v huv G x y * A y z = 0 := fun y hy ↦ by
      rw [embedTwoQubitGate_apply, hB y z]
      by_cases h1 : ∀ j : Fin n, j ≠ u → j ≠ v → x j = y j
      · by_cases h2 : ∀ j : Fin n, j ∉ S → y j = z j
        · exfalso; apply hy; funext j
          by_cases hjuv : j = u ∨ j = v
          · have hjS : j ∉ S := fun hjS ↦ hjuv.elim (fun e ↦ hu (e ▸ hjS)) (fun e ↦ hv (e ▸ hjS))
            simp [y₀, hjuv, h2 j hjS]
          · simp only [not_or] at hjuv
            simp [y₀, hjuv.1, hjuv.2, (h1 j hjuv.1 hjuv.2).symm]
        · rw [ite_eq_right h2, zero_mul, mul_zero]
      · rw [ite_eq_right h1, zero_mul, zero_mul]
    have hR_single : ∀ y : Fin n → Fin 2, y ≠ y₁ →
        A x y * embedTwoQubitGate u v huv G y z = 0 := fun y hy ↦ by
      rw [hB x y, embedTwoQubitGate_apply]
      by_cases h1 : ∀ j : Fin n, j ∉ S → x j = y j
      · by_cases h2 : ∀ j : Fin n, j ≠ u → j ≠ v → y j = z j
        · exfalso; apply hy; funext j
          by_cases hjuv : j = u ∨ j = v
          · have hjS : j ∉ S := fun hjS ↦ hjuv.elim (fun e ↦ hu (e ▸ hjS)) (fun e ↦ hv (e ▸ hjS))
            simp [y₁, hjuv, (h1 j hjS).symm]
          · simp only [not_or] at hjuv
            simp [y₁, hjuv.1, hjuv.2, h2 j hjuv.1 hjuv.2]
        · rw [ite_eq_right h2, zero_mul, mul_zero]
      · rw [ite_eq_right h1, zero_mul, zero_mul]
    rw [Finset.sum_eq_single y₀ (fun y _ hy ↦ hL_single y hy) (by simp),
      Finset.sum_eq_single y₁ (fun y _ hy ↦ hR_single y hy) (by simp)]
    rw [embedTwoQubitGate_apply, hB y₀ z, hB x y₁, embedTwoQubitGate_apply]
    by_cases hxz : ∀ j : Fin n, j ∉ S → j ≠ u → j ≠ v → x j = z j
    · have h1 : ∀ j : Fin n, j ≠ u → j ≠ v → x j = y₀ j := fun j hju hjv ↦ by
        simp [y₀, hju, hjv]
      have h2 : ∀ j : Fin n, j ∉ S → y₀ j = z j := fun j hjS ↦ by
        by_cases hjuv : j = u ∨ j = v
        · simp [y₀, hjuv]
        · simp only [not_or] at hjuv
          simp [y₀, hjuv.1, hjuv.2, hxz j hjS hjuv.1 hjuv.2]
      have h3 : ∀ j : Fin n, j ∉ S → x j = y₁ j := fun j hjS ↦ by
        by_cases hjuv : j = u ∨ j = v
        · simp [y₁, hjuv]
        · simp only [not_or] at hjuv
          simp [y₁, hjuv.1, hjuv.2, hxz j hjS hjuv.1 hjuv.2]
      have h4 : ∀ j : Fin n, j ≠ u → j ≠ v → y₁ j = z j := fun j hju hjv ↦ by
        simp [y₁, hju, hjv]
      have hy0S : (fun j : ↥S ↦ y₀ j.1) = fun j : ↥S ↦ x j.1 := funext fun j ↦ by
        have hju : j.1 ≠ u := fun e ↦ hu (e ▸ j.2)
        have hjv : j.1 ≠ v := fun e ↦ hv (e ▸ j.2)
        simp [y₀, hju, hjv]
      have hy1S : (fun j : ↥S ↦ y₁ j.1) = fun j : ↥S ↦ z j.1 := funext fun j ↦ by
        have hju : j.1 ≠ u := fun e ↦ hu (e ▸ j.2)
        have hjv : j.1 ≠ v := fun e ↦ hv (e ▸ j.2)
        simp [y₁, hju, hjv]
      have hy0uv : ![y₀ u, y₀ v] = ![z u, z v] := by simp [y₀]
      have hy1uv : ![y₁ u, y₁ v] = ![x u, x v] := by simp [y₁]
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4,
        one_mul, one_mul, one_mul, one_mul, hy0S, hy1S, hy0uv, hy1uv, mul_comm]
    · push Not at hxz
      rcases hxz with ⟨j, hjS, hju, hjv, hjne⟩
      have hL0 : ¬ ∀ k : Fin n, k ∉ S → y₀ k = z k := fun h ↦
        hjne (by simpa [y₀, hju, hjv] using h j hjS)
      have hR0 : ¬ ∀ k : Fin n, k ∉ S → x k = y₁ k := fun h ↦
        hjne (by simpa [y₁, hju, hjv] using h j hjS)
      rw [ite_eq_right hL0, ite_eq_right hR0, zero_mul, mul_zero, zero_mul, zero_mul]
  have hunit := embedTwoQubitGate_mem_unitaryGroup u v huv hG
  have hmul : embedTwoQubitGate u v huv G * (embedTwoQubitGate u v huv G)ᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hunit
  rw [hcomm, Matrix.mul_assoc, hmul, Matrix.mul_one]

/-- Forward light cone after one sparse matching layer of $b$ disjoint pairs from $\sigma$. -/
def stepLightCone {n b : ℕ} (hb : 2 * b ≤ n) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ (Finset.univ : Finset (Fin b)).biUnion fun m ↦
    if sparsePairLeft hb σ m ∈ S ∨ sparsePairRight hb σ m ∈ S then
      {sparsePairLeft hb σ m, sparsePairRight hb σ m}
    else ∅

/-- Definitional unfolding of `stepLightCone`. -/
lemma stepLightCone_def {n b : ℕ} (hb : 2 * b ≤ n) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) :
    stepLightCone hb σ S =
      S ∪ (Finset.univ : Finset (Fin b)).biUnion fun m ↦
        if sparsePairLeft hb σ m ∈ S ∨ sparsePairRight hb σ m ∈ S then
          {sparsePairLeft hb σ m, sparsePairRight hb σ m}
        else ∅ := rfl

/-- Recursive forward light cone $L_t(i)$ of qubit $i$ across $t$ sparse matching layers. -/
def circuitLightCone {n : ℕ} (T : ℕ) (B : ℕ → ℕ) (hB : ∀ r < T, 2 * B r ≤ n)
    (σs : (r : ℕ) → r < T → Equiv.Perm (Fin n)) (i : Fin n) : (t : ℕ) → t ≤ T → Finset (Fin n)
  | 0, _ => {i}
  | t + 1, ht =>
      stepLightCone (hB t ht) (σs t ht)
        (circuitLightCone T B hB σs i t (Nat.le_of_succ_le ht))

private lemma supportedOn_conj_sparseLayerPrefix {n b : ℕ} (hb : 2 * b ≤ n)
    (σ : Equiv.Perm (Fin n)) (G : Fin b → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)
    (hG : ∀ m : Fin b, G m ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ)
    (S : Finset (Fin n)) {A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hA : SupportedOn S A) :
    ∀ (m : ℕ) (hm : m ≤ b),
      SupportedOn (S ∪ ((Finset.range m).biUnion fun k ↦
        if hk : k < b then
          if sparsePairLeft hb σ ⟨k, hk⟩ ∈ S ∨ sparsePairRight hb σ ⟨k, hk⟩ ∈ S then
            {sparsePairLeft hb σ ⟨k, hk⟩, sparsePairRight hb σ ⟨k, hk⟩}
          else ∅
        else ∅))
        (sparseLayerPrefix hb σ G m hm * A * (sparseLayerPrefix hb σ G m hm)ᴴ)
  | 0, _ => by simpa [sparseLayerPrefix] using hA
  | m + 1, hm => by
    let ih := supportedOn_conj_sparseLayerPrefix hb σ G hG S hA m (Nat.le_of_succ_le hm)
    let L_m := S ∪ ((Finset.range m).biUnion fun k ↦
      if hk : k < b then
        if sparsePairLeft hb σ ⟨k, hk⟩ ∈ S ∨ sparsePairRight hb σ ⟨k, hk⟩ ∈ S then
          {sparsePairLeft hb σ ⟨k, hk⟩, sparsePairRight hb σ ⟨k, hk⟩}
        else ∅
      else ∅)
    let u := sparsePairLeft hb σ ⟨m, hm⟩
    let v := sparsePairRight hb σ ⟨m, hm⟩
    let huv := sparsePairLeft_ne_right hb σ ⟨m, hm⟩
    let W := embedTwoQubitGate u v huv (G ⟨m, hm⟩)
    let A_m := sparseLayerPrefix hb σ G m (Nat.le_of_succ_le hm) * A *
      (sparseLayerPrefix hb σ G m (Nat.le_of_succ_le hm))ᴴ
    have hconj_eq :
        sparseLayerPrefix hb σ G (m + 1) hm * A * (sparseLayerPrefix hb σ G (m + 1) hm)ᴴ =
          W * A_m * Wᴴ := by
      dsimp only [sparseLayerPrefix, W, A_m, u, v, huv]
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hconj_eq]
    have hm_lt : m < b := hm
    have hrange :
        (S ∪ ((Finset.range (m + 1)).biUnion fun k ↦
          if hk : k < b then
            if sparsePairLeft hb σ ⟨k, hk⟩ ∈ S ∨ sparsePairRight hb σ ⟨k, hk⟩ ∈ S then
              {sparsePairLeft hb σ ⟨k, hk⟩, sparsePairRight hb σ ⟨k, hk⟩}
            else ∅
          else ∅)) =
        L_m ∪ (if u ∈ S ∨ v ∈ S then {u, v} else ∅) := by
      rw [Finset.range_add_one, Finset.biUnion_insert, dite_eq_left_of_eq_true (eq_true hm_lt),
        Finset.union_comm _ ((Finset.range m).biUnion _), ← Finset.union_assoc]
    rw [hrange]
    have hu_iff : u ∈ L_m ↔ u ∈ S := by
      refine ⟨fun h ↦ ?_, fun h ↦ Finset.mem_union_left _ h⟩
      rcases Finset.mem_union.mp h with hS | hU
      · exact hS
      · rcases Finset.mem_biUnion.mp hU with ⟨k, hk_range, hk_mem⟩
        have hkm : k < m := Finset.mem_range.mp hk_range
        have hk_b : k < b := hkm.trans hm_lt
        rw [dite_eq_left_of_eq_true (eq_true hk_b)] at hk_mem
        split_ifs at hk_mem
        · have hdisj := sparsePair_disjoint hb σ
            (k := ⟨k, hk_b⟩) (m := ⟨m, hm_lt⟩) (Fin.ne_of_val_ne hkm.ne)
          rcases Finset.mem_insert.mp hk_mem with heq | heq
          · exact (hdisj.1 heq.symm).elim
          · exact (hdisj.2.2.1 (Finset.mem_singleton.mp heq).symm).elim
        · simp at hk_mem
    have hv_iff : v ∈ L_m ↔ v ∈ S := by
      refine ⟨fun h ↦ ?_, fun h ↦ Finset.mem_union_left _ h⟩
      rcases Finset.mem_union.mp h with hS | hU
      · exact hS
      · rcases Finset.mem_biUnion.mp hU with ⟨k, hk_range, hk_mem⟩
        have hkm : k < m := Finset.mem_range.mp hk_range
        have hk_b : k < b := hkm.trans hm_lt
        rw [dite_eq_left_of_eq_true (eq_true hk_b)] at hk_mem
        split_ifs at hk_mem
        · have hdisj := sparsePair_disjoint hb σ
            (k := ⟨k, hk_b⟩) (m := ⟨m, hm_lt⟩) (Fin.ne_of_val_ne hkm.ne)
          rcases Finset.mem_insert.mp hk_mem with heq | heq
          · exact (hdisj.2.1 heq.symm).elim
          · exact (hdisj.2.2.2 (Finset.mem_singleton.mp heq).symm).elim
        · simp at hk_mem
    by_cases huvS : u ∈ S ∨ v ∈ S
    · rw [ite_eq_left huvS]
      have hW : SupportedOn (L_m ∪ {u, v}) W :=
        supportedOn_mono Finset.subset_union_right (supportedOn_embedTwoQubitGate u v huv _)
      have hWH : SupportedOn (L_m ∪ {u, v}) Wᴴ := by
        simpa [W, embedTwoQubitGate_conjTranspose] using
          supportedOn_mono Finset.subset_union_right (supportedOn_embedTwoQubitGate u v huv _)
      have hAm : SupportedOn (L_m ∪ {u, v}) A_m :=
        supportedOn_mono Finset.subset_union_left ih
      exact supportedOn_mul (supportedOn_mul hW hAm) hWH
    · rw [ite_eq_right huvS, Finset.union_empty]
      push Not at huvS
      have huL : u ∉ L_m := fun h ↦ huvS.1 (hu_iff.mp h)
      have hvL : v ∉ L_m := fun h ↦ huvS.2 (hv_iff.mp h)
      rw [embedTwoQubitGate_conj_of_disjoint huv huL hvL (hG ⟨m, hm⟩) ih]
      exact ih

/-- Conjugating an operator supported on $S$ by `sparseMatchingLayerMatrix` gives an operator
supported on `stepLightCone hb σ S`. -/
lemma supportedOn_conj_sparseMatchingLayerMatrix {n b : ℕ} (hb : 2 * b ≤ n)
    (σ : Equiv.Perm (Fin n)) (G : Fin b → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)
    (hG : ∀ m : Fin b, G m ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ)
    (S : Finset (Fin n)) {A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hA : SupportedOn S A) :
    SupportedOn (stepLightCone hb σ S)
      (sparseMatchingLayerMatrix hb σ G * A * (sparseMatchingLayerMatrix hb σ G)ᴴ) := by
  have h := supportedOn_conj_sparseLayerPrefix hb σ G hG S hA b le_rfl
  have hset : stepLightCone hb σ S =
      (S ∪ ((Finset.range b).biUnion fun k ↦
        if hk : k < b then
          if sparsePairLeft hb σ ⟨k, hk⟩ ∈ S ∨ sparsePairRight hb σ ⟨k, hk⟩ ∈ S then
            {sparsePairLeft hb σ ⟨k, hk⟩, sparsePairRight hb σ ⟨k, hk⟩}
          else ∅
        else ∅)) := by
    ext q
    simp only [stepLightCone, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_range]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨m, hm⟩
      exact ⟨m.1, m.2, by simp [hm]⟩
    · rintro ⟨k, hk, hmem⟩
      rw [dite_eq_left_of_eq_true (eq_true hk)] at hmem
      exact ⟨⟨k, hk⟩, hmem⟩
  rw [hset, sparseMatchingLayerMatrix]
  exact h

/-- If $(-1)^s \sigma_\mu$ is supported on $S$, then $\mathrm{supp}(\mu) \subseteq S$, hence
$w(\mu) \le |S|$. -/
lemma pauliSupport_subset_of_supportedOn {n : ℕ} {S : Finset (Fin n)} {s : Bool}
    {μ : Fin n → Fin 4}
    (hsupp : SupportedOn S ((if s then (-1 : ℂ) else 1) • pauliString μ)) :
    pauliSupport μ ⊆ S := by
  rcases hsupp with ⟨B, hB⟩
  intro j hj
  by_contra hjS
  rw [mem_pauliSupport_iff] at hj
  let u_fn : Fin 4 → Fin 2 := fun _ ↦ 0
  let v_fn : Fin 4 → Fin 2 := fun a ↦ if a = 1 ∨ a = 2 then 1 else 0
  have huv_ne : ∀ a : Fin 4, singlePauli a (u_fn a) (v_fn a) ≠ 0 := by
    intro a; fin_cases a <;> simp [u_fn, v_fn, singlePauli_def]
  let x₀ : Fin n → Fin 2 := fun k ↦ u_fn (μ k)
  let y₀ : Fin n → Fin 2 := fun k ↦ v_fn (μ k)
  have hs_ne : (if s then (-1 : ℂ) else 1) ≠ 0 := by cases s <;> norm_num
  have hprod_ne : ∀ k : Fin n, singlePauli (μ k) (x₀ k) (y₀ k) ≠ 0 := fun k ↦ huv_ne (μ k)
  have hxy0_ne : ((if s then (-1 : ℂ) else 1) • pauliString μ) x₀ y₀ ≠ 0 := by
    rw [Matrix.smul_apply, smul_eq_mul, pauliString_apply]
    exact mul_ne_zero hs_ne (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hprod_ne k)
  have hout_eq : ∀ k : Fin n, k ∉ S → x₀ k = y₀ k := by
    by_contra hnot
    apply hxy0_ne
    rw [hB x₀ y₀, ite_eq_right hnot, zero_mul]
  have hj_eq : x₀ j = y₀ j := hout_eq j hjS
  have hμj_03 : μ j = 0 ∨ μ j = 3 := by
    by_contra h12
    have h' : μ j = 1 ∨ μ j = 2 := by
      have hval : (μ j).1 < 4 := (μ j).2
      have hne0 : (μ j).1 ≠ 0 := fun h ↦ h12 (Or.inl (Fin.ext h))
      have hne3 : (μ j).1 ≠ 3 := fun h ↦ h12 (Or.inr (Fin.ext h))
      rcases (by omega : (μ j).1 = 1 ∨ (μ j).1 = 2) with h1 | h2
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext h2)
    have hv1 : v_fn (μ j) = 1 := ite_eq_left h'
    have hx0 : x₀ j = 0 := rfl
    have hy1 : y₀ j = 1 := hv1
    rw [hx0, hy1] at hj_eq
    exact zero_ne_one hj_eq
  have hμj_eq3 : μ j = 3 := hμj_03.resolve_left hj
  let x₁ : Fin n → Fin 2 := Function.update x₀ j 1
  let y₁ : Fin n → Fin 2 := Function.update y₀ j 1
  have hS_x : (fun k : ↥S ↦ x₁ k.1) = fun k : ↥S ↦ x₀ k.1 := funext fun k ↦ by
    have hkj : k.1 ≠ j := fun h ↦ hjS (h ▸ k.2)
    simp [x₁, hkj]
  have hS_y : (fun k : ↥S ↦ y₁ k.1) = fun k : ↥S ↦ y₀ k.1 := funext fun k ↦ by
    have hkj : k.1 ≠ j := fun h ↦ hjS (h ▸ k.2)
    simp [y₁, hkj]
  have hout_eq1 : ∀ k : Fin n, k ∉ S → x₁ k = y₁ k := fun k hkS ↦ by
    by_cases hkj : k = j
    · subst hkj; simp [x₁, y₁]
    · simp [x₁, y₁, hkj, hout_eq k hkS]
  have hmat_eq :
      ((if s then (-1 : ℂ) else 1) • pauliString μ) x₀ y₀ =
        ((if s then (-1 : ℂ) else 1) • pauliString μ) x₁ y₁ := by
    rw [hB x₀ y₀, hB x₁ y₁, ite_eq_left hout_eq, ite_eq_left hout_eq1, hS_x, hS_y]
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    pauliString_apply, pauliString_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)] at hmat_eq
  have hrest_eq :
      (∏ k ∈ Finset.univ.erase j, singlePauli (μ k) (x₁ k) (y₁ k)) =
        ∏ k ∈ Finset.univ.erase j, singlePauli (μ k) (x₀ k) (y₀ k) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    simp [x₁, y₁, hkj]
  rw [hrest_eq] at hmat_eq
  have hrest_ne : (∏ k ∈ Finset.univ.erase j, singlePauli (μ k) (x₀ k) (y₀ k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hprod_ne k
  have hfac := mul_right_cancel₀ hrest_ne (mul_left_cancel₀ hs_ne hmat_eq)
  have hx0j : x₀ j = 0 := rfl
  have hy0j : y₀ j = 0 := by simp [y₀, v_fn, hμj_eq3]
  have hx1j : x₁ j = 1 := by simp [x₁]
  have hy1j : y₁ j = 1 := by simp [y₁]
  rw [hx0j, hy0j, hx1j, hy1j, hμj_eq3] at hfac
  simp only [singlePauli_def] at hfac
  norm_num at hfac

end Papers.arxiv_2608_18536
