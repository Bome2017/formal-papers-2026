module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell West, M. Cerezo, Martin Larocca,
   "Ambient unitaries don't enable shallow group designs", arXiv:2608.13528,
   https://arxiv.org/abs/2608.13528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13528.Defs

/-!
# One-Dimensional Nearest-Neighbour Quantum Circuits and Heisenberg Lightcones

This module models one-dimensional nearest-neighbour quantum circuits of depth `L` on `n` qubits
and proves the Heisenberg lightcone bound used in Sections 3.1–3.3 of Maxwell West, M. Cerezo, and
Martin Larocca, *"Ambient unitaries don't enable shallow group designs"* (`arXiv:2608.13528`).

## Main definitions

* `Papers.arxiv_2608_13528.splitQubitsEquiv`: canonical bipartition of `n` qubits into the first
  `m` qubits and remaining `n - m` qubits.
* `Papers.arxiv_2608_13528.SupportedOn`: predicate asserting that an operator on `n` qubits acts
  as the identity outside a subset `S ⊆ Fin n`.
* `Papers.arxiv_2608_13528.IsNearestNeighbourGate`,
  `Papers.arxiv_2608_13528.IsNearestNeighbourLayer`,
  `Papers.arxiv_2608_13528.IsDepthLCircuit`: nearest-neighbour 1D gates, layers, and depth-`L`
  circuits.

## Main results

* `Papers.arxiv_2608_13528.SupportedOn.comm_of_disjoint`: operators supported on disjoint qubit
  subsets commute.
* `Papers.arxiv_2608_13528.supportedOn_adMatrix_depthLCircuit`: a depth-`L` nearest-neighbour
  1D circuit spreads an operator supported on `[a, b]` to at most `[a - L, b + L]`.
* `Papers.arxiv_2608_13528.exists_kronecker_one_adMatrix_depthLCircuit`: lightcone factorization
  `Ad_U(O) = O_L ⊗ I` on the first `m` qubits whenever `j₀ + L < m`.
-/

public section

namespace Papers.arxiv_2608_13528

open Matrix Cslib.Quantum Finset
open scoped Kronecker

/-! ### Multi-qubit bipartitions and operator support -/

/-- Splitting `n` qubits into the first `m` qubits and the remaining `n - m` qubits. -/
def splitQubitsEquiv (m n : ℕ) (hm : m ≤ n) :
    (Fin n → Bool) ≃ (Fin m → Bool) × (Fin (n - m) → Bool) where
  toFun x := (fun i ↦ x ⟨i.1, lt_of_lt_of_le i.2 hm⟩, fun j ↦ x ⟨m + j.1, by omega⟩)
  invFun p k := if hk : k.1 < m then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - m, by omega⟩
  left_inv x := by
    ext k
    by_cases hk : k.1 < m
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp
      omega
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    ext i
    · simp [i.2]
    · simp [show ¬(m + i.1 < m) by omega]

theorem splitQubitsEquiv_symm_apply_lt {m n : ℕ} (hm : m ≤ n)
    (p : (Fin m → Bool) × (Fin (n - m) → Bool)) {k : Fin n} (hk : k.1 < m) :
    (splitQubitsEquiv m n hm).symm p k = p.1 ⟨k.1, hk⟩ := by
  simp [splitQubitsEquiv, hk]

theorem splitQubitsEquiv_symm_apply_ge {m n : ℕ} (hm : m ≤ n)
    (p : (Fin m → Bool) × (Fin (n - m) → Bool)) {k : Fin n} (hk : m ≤ k.1) :
    (splitQubitsEquiv m n hm).symm p k = p.2 ⟨k.1 - m, by omega⟩ := by
  simp [splitQubitsEquiv, show ¬ k.1 < m by omega]

/-- A matrix `M` on `n` qubits is **supported on** `S ⊆ Fin n` if it acts as the identity on all
qubits outside `S` (equivalently, `M = M_S ⊗ I_{Sᶜ}`). -/
def SupportedOn {n : ℕ} (S : Finset (Fin n))
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  (∀ x y : Fin n → Bool, (∃ i ∉ S, x i ≠ y i) → M x y = 0) ∧
  (∀ x y x' y' : Fin n → Bool,
    (∀ i ∈ S, x i = x' i ∧ y i = y' i) →
    (∀ i ∉ S, x i = y i) →
    (∀ i ∉ S, x' i = y' i) →
    M x y = M x' y')

theorem SupportedOn.mono {n : ℕ} {S T : Finset (Fin n)} (hST : S ⊆ T)
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : SupportedOn S M) :
    SupportedOn T M := by
  refine ⟨fun x y ⟨i, hiT, hxy⟩ ↦ hM.1 x y ⟨i, fun hiS ↦ hiT (hST hiS), hxy⟩,
    fun x y x' y' hagree hxy hx'y' ↦ ?_⟩
  by_cases hS : ∀ i ∉ S, x i = y i
  · have hS' : ∀ i ∉ S, x' i = y' i := fun i hiS ↦ by
      by_cases hiT : i ∈ T
      · rw [← (hagree i hiT).1, ← (hagree i hiT).2, hS i hiS]
      · exact hx'y' i hiT
    exact hM.2 x y x' y' (fun i hiS ↦ hagree i (hST hiS)) hS hS'
  · push Not at hS
    obtain ⟨i, hiS, hne⟩ := hS
    have hiT : i ∈ T := by
      by_contra hiT
      exact hne (hxy i hiT)
    have hne' : x' i ≠ y' i := by
      rw [← (hagree i hiT).1, ← (hagree i hiT).2]; exact hne
    rw [hM.1 x y ⟨i, hiS, hne⟩, hM.1 x' y' ⟨i, hiS, hne'⟩]

theorem supportedOn_one {n : ℕ} (S : Finset (Fin n)) :
    SupportedOn S (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  refine ⟨fun x y ⟨i, _, hne⟩ ↦ ?_, fun x y x' y' hagree hxy hx'y' ↦ ?_⟩
  · have : x ≠ y := fun h ↦ hne (congr_fun h i)
    simp [this]
  · have hiff : x = y ↔ x' = y' := by
      constructor
      · rintro rfl; ext i; by_cases hi : i ∈ S
        · rw [← (hagree i hi).1, ← (hagree i hi).2]
        · exact hx'y' i hi
      · rintro rfl; ext i; by_cases hi : i ∈ S
        · rw [(hagree i hi).1, (hagree i hi).2]
        · exact hxy i hi
    by_cases h : x = y
    · simp [Matrix.one_apply, h, hiff.mp h]
    · simp [h, mt hiff.mpr h]

theorem SupportedOn.conjTranspose {n : ℕ} {S : Finset (Fin n)}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : SupportedOn S M) :
    SupportedOn S Mᴴ := by
  refine ⟨fun x y ⟨i, hi, hne⟩ ↦ ?_, fun x y x' y' hagree hxy hx'y' ↦ ?_⟩
  · simp [conjTranspose_apply, hM.1 y x ⟨i, hi, hne.symm⟩]
  · simp only [conjTranspose_apply]
    congr 1
    exact hM.2 y x y' x' (fun i hi ↦ ⟨(hagree i hi).2, (hagree i hi).1⟩)
      (fun i hi ↦ (hxy i hi).symm) (fun i hi ↦ (hx'y' i hi).symm)

theorem SupportedOn.mul {n : ℕ} {S : Finset (Fin n)}
    {M N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : SupportedOn S M) (hN : SupportedOn S N) :
    SupportedOn S (M * N) := by
  refine ⟨fun x y ⟨i, hi, hne⟩ ↦ ?_, fun x y x' y' hagree hxy hx'y' ↦ ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hxz : x i = z i
    · rw [hN.1 z y ⟨i, hi, hxz ▸ hne⟩, mul_zero]
    · rw [hM.1 x z ⟨i, hi, hxz⟩, zero_mul]
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    let f : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun z i ↦ if i ∈ S then z i else if z i = x i then x' i else
            if z i = x' i then x i else z i
        invFun := fun z i ↦ if i ∈ S then z i else if z i = x' i then x i else
            if z i = x i then x' i else z i
        left_inv := fun z ↦ by
          ext i
          by_cases hi : i ∈ S
          · simp [hi]
          · simp only [hi, ↓reduceIte]
            cases hz : z i <;> cases hx : x i <;> cases hx' : x' i <;> rfl
        right_inv := fun z ↦ by
          ext i
          by_cases hi : i ∈ S
          · simp [hi]
          · simp only [hi, ↓reduceIte]
            cases hz : z i <;> cases hx : x i <;> cases hx' : x' i <;> rfl }
    refine Fintype.sum_equiv f _ _ fun z ↦ ?_
    by_cases hz : ∀ i ∉ S, x i = z i
    · have hfz : ∀ i ∉ S, x' i = f z i := fun i hi ↦ by
        simp [f, hi, (hz i hi).symm]
      have hM_eq : M x z = M x' (f z) :=
        hM.2 x z x' (f z) (fun i hi ↦ ⟨(hagree i hi).1, by simp [f, hi]⟩) hz hfz
      have hN_eq : N z y = N (f z) y' :=
        hN.2 z y (f z) y' (fun i hi ↦ ⟨by simp [f, hi], (hagree i hi).2⟩)
          (fun i hi ↦ (hz i hi).symm.trans (hxy i hi))
          (fun i hi ↦ (hfz i hi).symm.trans (hx'y' i hi))
      rw [hM_eq, hN_eq]
    · push Not at hz
      obtain ⟨i, hi, hne⟩ := hz
      have hne' : x' i ≠ f z i := by
        change x' i ≠ if i ∈ S then z i else if z i = x i then x' i else
            if z i = x' i then x i else z i
        simp only [hi, ↓reduceIte]
        cases hz' : z i <;> cases hx' : x i <;> cases hx'' : x' i <;> simp_all
      rw [hM.1 x z ⟨i, hi, hne⟩, hM.1 x' (f z) ⟨i, hi, hne'⟩, zero_mul, zero_mul]

/-- Operators supported on disjoint sets of qubits commute. -/
theorem SupportedOn.comm_of_disjoint {n : ℕ} {S T : Finset (Fin n)} (hd : Disjoint S T)
    {M N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : SupportedOn S M) (hN : SupportedOn T N) :
    M * N = N * M := by
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hST : ∀ i, i ∉ S → i ∉ T → x i = y i
  · let z₁ : Fin n → Bool := fun i ↦ if i ∈ S then y i else x i
    let z₂ : Fin n → Bool := fun i ↦ if i ∈ T then y i else x i
    have hL : ∑ z, M x z * N z y = M x z₁ * N z₁ y := by
      refine Finset.sum_eq_single z₁ (fun z _ hne ↦ ?_) (by simp)
      have hex : ∃ i, z i ≠ z₁ i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      by_cases hiS : i ∈ S
      · have hiT : i ∉ T := Finset.disjoint_left.mp hd hiS
        simp only [z₁, hiS, ↓reduceIte] at hi
        rw [hN.1 z y ⟨i, hiT, hi⟩, mul_zero]
      · simp only [z₁, hiS, ↓reduceIte] at hi
        rw [hM.1 x z ⟨i, hiS, hi.symm⟩, zero_mul]
    have hR : ∑ z, N x z * M z y = N x z₂ * M z₂ y := by
      refine Finset.sum_eq_single z₂ (fun z _ hne ↦ ?_) (by simp)
      have hex : ∃ i, z i ≠ z₂ i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      by_cases hiT : i ∈ T
      · have hiS : i ∉ S := Finset.disjoint_right.mp hd hiT
        simp only [z₂, hiT, ↓reduceIte] at hi
        rw [hM.1 z y ⟨i, hiS, hi⟩, mul_zero]
      · simp only [z₂, hiT, ↓reduceIte] at hi
        rw [hN.1 x z ⟨i, hiT, hi.symm⟩, zero_mul]
    rw [hL, hR, mul_comm]
    congr 1
    · exact hN.2 z₁ y x z₂
        (fun i hiT ↦ ⟨by simp [z₁, Finset.disjoint_right.mp hd hiT], by simp [z₂, hiT]⟩)
        (fun i hiT ↦ by
          by_cases hiS : i ∈ S
          · simp [z₁, hiS]
          · simp [z₁, hiS, hST i hiS hiT])
        (fun i hiT ↦ by simp [z₂, hiT])
    · exact hM.2 x z₁ z₂ y
        (fun i hiS ↦ ⟨by simp [z₂, Finset.disjoint_left.mp hd hiS], by simp [z₁, hiS]⟩)
        (fun i hiS ↦ by simp [z₁, hiS])
        (fun i hiS ↦ by
          by_cases hiT : i ∈ T
          · simp [z₂, hiT]
          · simp [z₂, hiT, hST i hiS hiT])
  · push Not at hST
    obtain ⟨i, hiS, hiT, hne⟩ := hST
    have hzero : ∀ z, M x z * N z y = 0 := fun z ↦ by
      by_cases hxz : x i = z i
      · rw [hN.1 z y ⟨i, hiT, hxz ▸ hne⟩, mul_zero]
      · rw [hM.1 x z ⟨i, hiS, hxz⟩, zero_mul]
    have hzero' : ∀ z, N x z * M z y = 0 := fun z ↦ by
      by_cases hxz : x i = z i
      · rw [hM.1 z y ⟨i, hiS, hxz ▸ hne⟩, mul_zero]
      · rw [hN.1 x z ⟨i, hiT, hxz⟩, zero_mul]
    rw [Finset.sum_eq_zero fun z _ ↦ hzero z, Finset.sum_eq_zero fun z _ ↦ hzero' z]

/-- A matrix supported on the first `m` qubits splits as `M_L ⊗ₖ 1` under `splitQubitsEquiv`. -/
theorem SupportedOn.exists_kronecker_one {m n : ℕ} (hm : m ≤ n)
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : SupportedOn (Finset.univ.filter fun i : Fin n ↦ i.1 < m) M) :
    ∃ M_L : Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
      M.submatrix (splitQubitsEquiv m n hm).symm (splitQubitsEquiv m n hm).symm =
        M_L ⊗ₖ (1 : Matrix (Fin (n - m) → Bool) (Fin (n - m) → Bool) ℂ) := by
  let e := splitQubitsEquiv m n hm
  let z0 : Fin (n - m) → Bool := fun _ ↦ false
  refine ⟨fun xL yL ↦ M (e.symm (xL, z0)) (e.symm (yL, z0)), ?_⟩
  ext ⟨xL, xR⟩ ⟨yL, yR⟩
  change M (e.symm (xL, xR)) (e.symm (yL, yR)) =
    M (e.symm (xL, z0)) (e.symm (yL, z0)) * (if xR = yR then 1 else 0)
  by_cases hR : xR = yR
  · subst hR
    simp only [↓reduceIte, mul_one]
    refine hM.2 (e.symm (xL, xR)) (e.symm (yL, xR)) (e.symm (xL, z0)) (e.symm (yL, z0))
      (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [e, splitQubitsEquiv, hi]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [e, splitQubitsEquiv, hi]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [e, splitQubitsEquiv, hi]
  · simp only [hR, ↓reduceIte, mul_zero]
    have hex : ∃ j : Fin (n - m), xR j ≠ yR j := by
      by_contra h; push Not at h; exact hR (funext h)
    obtain ⟨j, hj⟩ := hex
    refine hM.1 _ _ ⟨⟨m + j.1, by omega⟩, ?_, ?_⟩
    · simp [Finset.mem_filter]
    · change (if hk : m + j.1 < m then xL ⟨m + j.1, hk⟩ else xR ⟨m + j.1 - m, by omega⟩) ≠
        (if hk : m + j.1 < m then yL ⟨m + j.1, hk⟩ else yR ⟨m + j.1 - m, by omega⟩)
      simp only [show ¬(m + j.1 < m) by omega, ↓reduceDIte]
      have hidx : (⟨m + j.1 - m, by omega⟩ : Fin (n - m)) = j := Fin.ext (by dsimp; omega)
      simpa only [hidx] using hj

/-- If a unitary `U` splits as `U_L ⊗ₖ 1`, then `U_L` is unitary. -/
theorem mem_unitaryGroup_of_kronecker_one_mem {ιL ιR : Type*} [Fintype ιL] [DecidableEq ιL]
    [Fintype ιR] [DecidableEq ιR] [Nonempty ιR] {U_L : Matrix ιL ιL ℂ}
    (h : (U_L ⊗ₖ (1 : Matrix ιR ιR ℂ)) ∈ unitaryGroup (ιL × ιR) ℂ) :
    U_L ∈ unitaryGroup ιL ℂ := by
  have h1 : (U_L ⊗ₖ (1 : Matrix ιR ιR ℂ))ᴴ * (U_L ⊗ₖ (1 : Matrix ιR ιR ℂ)) = 1 :=
    (mem_unitaryGroup_iff').mp h
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul] at h1
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  obtain ⟨r⟩ := ‹Nonempty ιR›
  ext i j
  have := congr_fun (congr_fun h1 (i, r)) (j, r)
  simpa [kroneckerMap_apply, Matrix.one_apply] using this

/-- A single-qubit Pauli operator `X^a Z^b` supported on qubit `j` is supported on `{j}`. -/
theorem supportedOn_pauliString_single {n : ℕ} (j : Fin n) (ax az : Bool) :
    SupportedOn {j} (pauliString (Pi.single j ax) (Pi.single j az)) := by
  refine ⟨fun x y ⟨i, hi, hne⟩ ↦ ?_, fun x y x' y' hagree hxy hx'y' ↦ ?_⟩
  · rw [Finset.mem_singleton] at hi
    rw [pauliString_apply]
    have hnot : y ≠ x + Pi.single j ax := by
      intro heq
      have := congr_fun heq i
      simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero] at this
      exact hne this.symm
    simp [hnot]
  · rw [pauliString_apply, pauliString_apply]
    have h1 : (y = x + Pi.single j ax) ↔ (y' = x' + Pi.single j ax) := by
      constructor
      · intro h; ext i
        by_cases hi : i = j
        · subst hi
          have := congr_fun h i
          have ha := hagree i (Finset.mem_singleton_self i)
          simpa [Pi.add_apply, ha.1, ha.2] using this
        · have hi' : i ∉ ({j} : Finset (Fin n)) := by simp [hi]
          simp [Pi.add_apply, Pi.single_eq_of_ne hi, (hx'y' i hi').symm]
      · intro h; ext i
        by_cases hi : i = j
        · subst hi
          have := congr_fun h i
          have ha := hagree i (Finset.mem_singleton_self i)
          simpa [Pi.add_apply, ← ha.1, ← ha.2] using this
        · have hi' : i ∉ ({j} : Finset (Fin n)) := by simp [hi]
          simp [Pi.add_apply, Pi.single_eq_of_ne hi, (hxy i hi').symm]
    have hdot : Pi.single j az ⬝ᵥ y = Pi.single j az ⬝ᵥ y' := by
      simp only [dotProduct]
      rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp),
        Finset.sum_eq_single j (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp),
        (hagree j (Finset.mem_singleton_self j)).2]
    by_cases hy : y = x + Pi.single j ax
    · rw [hdot]; simp only [hy, h1.mp hy, ↓reduceIte]
    · simp only [hy, mt h1.mpr hy, ↓reduceIte]

/-! ### Nearest-neighbour 1D circuits and Heisenberg lightcones -/

/-- A **nearest-neighbour gate** on a 1D line of `n` qubits: a unitary supported on a set `S` of
diameter at most `1` (empty, a single qubit, or an adjacent pair `{i, i + 1}`). -/
def IsNearestNeighbourGate (n : ℕ) (U : unitaryGroup (Fin n → Bool) ℂ)
    (S : Finset (Fin n)) : Prop :=
  SupportedOn S (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ∧
  ∀ i ∈ S, ∀ j ∈ S, i.1 ≤ j.1 + 1 ∧ j.1 ≤ i.1 + 1

/-- A **nearest-neighbour layer** (depth 1): a product of pairwise-disjoint nearest-neighbour
gates. -/
def IsNearestNeighbourLayer (n : ℕ) (U : unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  ∃ gates : List (Finset (Fin n) × unitaryGroup (Fin n → Bool) ℂ),
    gates.Pairwise (fun a b ↦ Disjoint a.1 b.1) ∧
    (∀ g ∈ gates, IsNearestNeighbourGate n g.2 g.1) ∧
    U = (gates.map Prod.snd).prod

/-- A **depth-`L` nearest-neighbour circuit** on a 1D line of `n` qubits: a product of `L`
nearest-neighbour layers. -/
def IsDepthLCircuit (n L : ℕ) (U : unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  ∃ layers : Fin L → unitaryGroup (Fin n → Bool) ℂ,
    (∀ l, IsNearestNeighbourLayer n (layers l)) ∧
    U = (List.ofFn layers).prod

/-- The contiguous qubit interval `{i : Fin n | a ≤ i.1 ∧ i.1 ≤ b}`. -/
def qubitInterval (n a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 ≤ b

/-- Applying a single nearest-neighbour layer expands the support of an operator on `[a, b]` by at
most one qubit on each side, to `[a - 1, b + 1]`. -/
theorem supportedOn_adMatrix_nearestNeighbourLayer {n a b : ℕ}
    {U : unitaryGroup (Fin n → Bool) ℂ} (hU : IsNearestNeighbourLayer n U)
    {O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hO : SupportedOn (qubitInterval n a b) O) :
    SupportedOn (qubitInterval n (a - 1) (b + 1)) (adMatrix (U : Matrix _ _ ℂ) O) := by
  classical
  obtain ⟨gates, hpair, hgates, rfl⟩ := hU
  let I := qubitInterval n a b
  let I' := qubitInterval n (a - 1) (b + 1)
  have hsubI : I ⊆ I' := fun i hi ↦ by
    simp only [I, I', qubitInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  have hcomm_prod : ∀ (x : Finset (Fin n) × unitaryGroup (Fin n → Bool) ℂ)
      (ys : List (Finset (Fin n) × unitaryGroup (Fin n → Bool) ℂ)),
      IsNearestNeighbourGate n x.2 x.1 →
      (∀ y ∈ ys, IsNearestNeighbourGate n y.2 y.1 ∧ Disjoint x.1 y.1) →
      x.2 * (ys.map Prod.snd).prod = (ys.map Prod.snd).prod * x.2 := by
    intro x ys hx hys
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have hy := hys y (List.mem_cons_self ..)
      have hcomm_xy : x.2 * y.2 = y.2 * x.2 := by
        apply Subtype.ext
        exact hx.1.comm_of_disjoint hy.2 hy.1.1
      simp only [List.map_cons, List.prod_cons, ← mul_assoc, hcomm_xy]
      rw [mul_assoc, ih (fun z hz ↦ hys z (List.mem_cons_of_mem y hz)), ← mul_assoc]
  have hpart : ∀ (l : List (Finset (Fin n) × unitaryGroup (Fin n → Bool) ℂ)),
      l.Pairwise (fun x y ↦ Disjoint x.1 y.1) →
      (∀ x ∈ l, IsNearestNeighbourGate n x.2 x.1) →
      (l.map Prod.snd).prod =
        ((l.filter (fun x ↦ decide (¬ Disjoint x.1 I))).map Prod.snd).prod *
        ((l.filter (fun x ↦ decide (Disjoint x.1 I))).map Prod.snd).prod := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons x xs ih =>
      intro hp hx
      have hpx : ∀ y ∈ xs, Disjoint x.1 y.1 := (List.pairwise_cons.mp hp).1
      have hpxs : xs.Pairwise (fun y z ↦ Disjoint y.1 z.1) := (List.pairwise_cons.mp hp).2
      have hxx : IsNearestNeighbourGate n x.2 x.1 := hx x (List.mem_cons_self ..)
      have hxxs : ∀ y ∈ xs, IsNearestNeighbourGate n y.2 y.1 := fun y hy ↦
        hx y (List.mem_cons_of_mem x hy)
      have hrec := ih hpxs hxxs
      by_cases hd : Disjoint x.1 I
      · simp only [List.filter_cons, hd, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, decide_true, List.map_cons, List.prod_cons, hrec]
        rw [← mul_assoc, hcomm_prod x _ hxx (fun y hy ↦ by
          have hyxs : y ∈ xs := (List.mem_filter.mp hy).1
          exact ⟨hxxs y hyxs, hpx y hyxs⟩), mul_assoc]
      · simp only [List.filter_cons, hd, not_false_eq_true, decide_true,
          decide_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons, hrec,
          mul_assoc]
  let hit := gates.filter (fun x ↦ decide (¬ Disjoint x.1 I))
  let miss := gates.filter (fun x ↦ decide (Disjoint x.1 I))
  have hprod : (gates.map Prod.snd).prod = (hit.map Prod.snd).prod * (miss.map Prod.snd).prod :=
    hpart gates hpair hgates
  rw [hprod, Submonoid.coe_mul, adMatrix_mul]
  have hmiss_fix : adMatrix ((miss.map Prod.snd).prod : Matrix _ _ ℂ) O = O := by
    have hcomm_miss : ∀ (l : List (Finset (Fin n) × unitaryGroup (Fin n → Bool) ℂ)),
        (∀ x ∈ l, IsNearestNeighbourGate n x.2 x.1 ∧ Disjoint x.1 I) →
        adMatrix ((l.map Prod.snd).prod : Matrix _ _ ℂ) O = O := by
      intro l
      induction l with
      | nil => intro _; simp [adMatrix_one]
      | cons x xs ihl =>
        intro hl
        have hx := hl x (List.mem_cons_self ..)
        have hxs := ihl fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
        have hxUU : (x.2 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
            (x.2 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ = 1 :=
          (mem_unitaryGroup_iff).mp x.2.prop
        rw [List.map_cons, List.prod_cons, Submonoid.coe_mul, adMatrix_mul, hxs, adMatrix_apply,
          hx.1.1.comm_of_disjoint hx.2 hO, Matrix.mul_assoc, hxUU, Matrix.mul_one]
    refine hcomm_miss miss fun x hx ↦ ?_
    obtain ⟨hmem, hpred⟩ := List.mem_filter.mp hx
    exact ⟨hgates x hmem, of_decide_eq_true hpred⟩
  rw [hmiss_fix]
  have hhit_supp : SupportedOn I' ((hit.map Prod.snd).prod : Matrix _ _ ℂ) := by
    have hsupp_list : ∀ (l : List (Finset (Fin n) × unitaryGroup (Fin n → Bool) ℂ)),
        (∀ x ∈ l, SupportedOn I' (x.2 : Matrix _ _ ℂ)) →
        SupportedOn I' ((l.map Prod.snd).prod : Matrix _ _ ℂ) := by
      intro l
      induction l with
      | nil => intro _; simpa using supportedOn_one I'
      | cons x xs ihl =>
        intro hl
        rw [List.map_cons, List.prod_cons, Submonoid.coe_mul]
        exact (hl x (List.mem_cons_self ..)).mul (ihl fun y hy ↦ hl y (List.mem_cons_of_mem x hy))
    refine hsupp_list hit fun x hx ↦ ?_
    obtain ⟨hmem, hpred⟩ := List.mem_filter.mp hx
    have hnd : ¬ Disjoint x.1 I := of_decide_eq_true hpred
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨k, hkx, hkI⟩ := hnd
    have hgx := hgates x hmem
    refine hgx.1.mono fun i hi ↦ ?_
    have hdiam := hgx.2 i hi k hkx
    simp only [I, I', qubitInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hkI ⊢
    omega
  rw [adMatrix_apply]
  exact (hhit_supp.mul (hO.mono hsubI)).mul hhit_supp.conjTranspose

/-- **Heisenberg lightcone bound**: a depth-`L` nearest-neighbour 1D circuit spreads an operator
supported on `[a, b]` to at most `[a - L, b + L]`. -/
theorem supportedOn_adMatrix_depthLCircuit {n L a b : ℕ}
    {U : unitaryGroup (Fin n → Bool) ℂ} (hU : IsDepthLCircuit n L U)
    {O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hO : SupportedOn (qubitInterval n a b) O) :
    SupportedOn (qubitInterval n (a - L) (b + L)) (adMatrix (U : Matrix _ _ ℂ) O) := by
  induction L generalizing a b U with
  | zero =>
    obtain ⟨layers, _, rfl⟩ := hU
    simpa [adMatrix_one] using hO
  | succ L ih =>
    obtain ⟨layers, hlayers, rfl⟩ := hU
    rw [List.ofFn_succ, List.prod_cons, Submonoid.coe_mul, adMatrix_mul]
    have htl := ih ⟨fun l ↦ layers l.succ, fun l ↦ hlayers l.succ, rfl⟩ hO
    have hhd := supportedOn_adMatrix_nearestNeighbourLayer (hlayers 0) htl
    refine hhd.mono fun i hi ↦ ?_
    simp only [qubitInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega

/-- A depth-`L` nearest-neighbour 1D circuit maps a single-qubit operator at qubit `j₀` into the
first `m` qubits whenever `j₀.1 + L < m`. -/
theorem exists_kronecker_one_adMatrix_depthLCircuit {n L m : ℕ} (hm : m ≤ n)
    {j₀ : Fin n} (hcone : j₀.1 + L < m)
    {U : unitaryGroup (Fin n → Bool) ℂ} (hU : IsDepthLCircuit n L U)
    {O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hO : SupportedOn {j₀} O) :
    ∃ O_L : Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
      (adMatrix (U : Matrix _ _ ℂ) O).submatrix
          (splitQubitsEquiv m n hm).symm (splitQubitsEquiv m n hm).symm =
        O_L ⊗ₖ (1 : Matrix (Fin (n - m) → Bool) (Fin (n - m) → Bool) ℂ) := by
  have hO' : SupportedOn (qubitInterval n j₀.1 j₀.1) O := by
    refine hO.mono fun i hi ↦ ?_
    rw [Finset.mem_singleton] at hi
    subst hi
    simp [qubitInterval]
  have hspread := supportedOn_adMatrix_depthLCircuit hU hO'
  apply SupportedOn.exists_kronecker_one hm
  refine hspread.mono fun i hi ↦ ?_
  simp only [qubitInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

/-- The identity unitary is a depth-`L` nearest-neighbour 1D circuit for every `L`. -/
theorem isDepthLCircuit_one (n L : ℕ) :
    IsDepthLCircuit n L (1 : unitaryGroup (Fin n → Bool) ℂ) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ ⟨[], by simp, by simp, by simp⟩, ?_⟩
  induction L with
  | zero => simp
  | succ L ih => rw [List.ofFn_succ, List.prod_cons, one_mul, ← ih]

/-- A single nearest-neighbour gate forms a depth-`1` nearest-neighbour 1D circuit. -/
theorem isDepthLCircuit_of_gate {n : ℕ} {U : unitaryGroup (Fin n → Bool) ℂ} {S : Finset (Fin n)}
    (hU : IsNearestNeighbourGate n U S) : IsDepthLCircuit n 1 U := by
  refine ⟨fun _ ↦ U, fun _ ↦ ⟨[(S, U)], by simp, by simpa using hU, by simp⟩, by simp⟩

/-- Any single-qubit unitary gate supported on `{j}` is a depth-`1` nearest-neighbour 1D
circuit. -/
theorem isDepthLCircuit_of_supportedOn_singleton {n : ℕ} {U : unitaryGroup (Fin n → Bool) ℂ}
    {j : Fin n} (hU : SupportedOn {j} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) :
    IsDepthLCircuit n 1 U :=
  isDepthLCircuit_of_gate ⟨hU, fun i hi k hk ↦ by
    rw [Finset.mem_singleton] at hi hk; subst hi; subst hk; omega⟩

/-- The inverse of a nearest-neighbour 1D layer is again a nearest-neighbour 1D layer. -/
theorem isNearestNeighbourLayer_inv {n : ℕ} {U : unitaryGroup (Fin n → Bool) ℂ}
    (hU : IsNearestNeighbourLayer n U) : IsNearestNeighbourLayer n U⁻¹ := by
  obtain ⟨gates, hpair, hgates, rfl⟩ := hU
  refine ⟨gates.reverse.map (fun g ↦ (g.1, g.2⁻¹)), ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact List.pairwise_reverse.mpr (hpair.imp fun h ↦ h.symm)
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    have hg'spec := hgates g' (List.mem_reverse.mp hg')
    refine ⟨?_, hg'spec.2⟩
    have hinv : ((g'.2⁻¹ : unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        (g'.2 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ := rfl
    rw [hinv]
    exact hg'spec.1.conjTranspose
  · simp only [List.map_map, Function.comp_def, List.map_reverse]
    rw [List.prod_inv_reverse]
    simp [List.map_map, Function.comp_def]

/-- Sequential composition of depth-`L₁` and depth-`L₂` nearest-neighbour 1D circuits has depth
`L₁ + L₂`. -/
theorem isDepthLCircuit_mul {n L₁ L₂ : ℕ} {U₁ U₂ : unitaryGroup (Fin n → Bool) ℂ}
    (h₁ : IsDepthLCircuit n L₁ U₁) (h₂ : IsDepthLCircuit n L₂ U₂) :
    IsDepthLCircuit n (L₁ + L₂) (U₁ * U₂) := by
  obtain ⟨layers₁, hl₁, rfl⟩ := h₁
  obtain ⟨layers₂, hl₂, rfl⟩ := h₂
  refine ⟨Fin.addCases layers₁ layers₂, ?_, ?_⟩
  · intro l
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
    · simpa using hl₁ i
    · simpa using hl₂ j
  · rw [List.ofFn_add, List.prod_append]
    congr 1
    · exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ by
        simp only [Fin.addCases, Fin.val_castLE, i.2, ↓reduceDIte]; rfl))
    · exact congrArg List.prod (congrArg List.ofFn (funext fun j ↦ by simp))

/-- The inverse of a depth-`L` nearest-neighbour 1D circuit has depth `L`. -/
theorem isDepthLCircuit_inv {n L : ℕ} {U : unitaryGroup (Fin n → Bool) ℂ}
    (hU : IsDepthLCircuit n L U) : IsDepthLCircuit n L U⁻¹ := by
  obtain ⟨layers, hlayers, rfl⟩ := hU
  refine ⟨fun l ↦ (layers l.rev)⁻¹, fun l ↦ isNearestNeighbourLayer_inv (hlayers l.rev), ?_⟩
  rw [List.prod_inv_reverse]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_ofFn, List.length_map,
      List.length_ofFn, Fin.rev]
    congr 2
    ext
    dsimp
    omega

/-- Conjugating a depth-`L` nearest-neighbour 1D circuit by a depth-`L_Λ` unitary intertwiner
produces a depth-`(L + 2 * L_Λ)` nearest-neighbour 1D circuit (`main.tex:1064`). -/
theorem isDepthLCircuit_conj {n L_Λ L : ℕ} {Λ U : unitaryGroup (Fin n → Bool) ℂ}
    (hΛ : IsDepthLCircuit n L_Λ Λ) (hU : IsDepthLCircuit n L U) :
    IsDepthLCircuit n (L + 2 * L_Λ) (Λ * U * Λ⁻¹) := by
  have h1 := isDepthLCircuit_mul (isDepthLCircuit_mul hΛ hU) (isDepthLCircuit_inv hΛ)
  have hdepth : L_Λ + L + L_Λ = L + 2 * L_Λ := by omega
  rwa [hdepth] at h1

end Papers.arxiv_2608_13528
