module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kremer, Nicolas Dupuis, "Efficient
   Classical Simulation of Heuristic Peaked Quantum Circuits", arXiv:2604.21908,
   https://arxiv.org/abs/2604.21908. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Frontier.Quantum.WireNetwork.ActiveSplit
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Foundations.Quantum.Measurement

/-!
# Quantum Circuit Permutations, Reindexing, and Linear Transpilation

This module formalizes the circuit-level objects and transformations of Kremer and Dupuis,
*"Efficient Classical Simulation of Heuristic Peaked Quantum Circuits"* (`arXiv:2604.21908`,
Sections 1–2):

- Computational basis state `|0⟩^{⊗ N}` (`allZeroKet`), nearest-neighbor bonds `leftSite` /
  `rightSite`, SWAP gates `swapGate` / `placedSwap` / `adjSwap`, and qubit permutation unitaries
  `permOp` on canonical `Cslib.Quantum` carriers.
- Qubit wire reindexing (`reindexGate`, `reindexCircuit`) and mirror circuit inversion
  (`daggerGate`, `daggerCircuit`), with exact conjugation and cancellation identities
  (Section 2.2.3, Section 4).
- Linear (nearest-neighbor) connectivity (`IsLinearGate`, `IsLinearCircuit`) and constructive
  exact transpilation (`transpileGate`, `transpileLinear`) via adjacent SWAP staircases
  (Section 2.1, Algorithm 1 lines 120 and 152).
-/

public section

namespace Papers.arxiv_2604_21908

open Cslib.Quantum Matrix Finset

/-! ### Computational Basis, Permutations, and SWAP Gates -/

/-- The all-zero computational basis bitstring `0^N` on `N` qubits. -/
@[expose] def allZero (N : ℕ) : Fin N → Bool :=
  fun _ ↦ false

/-- Every bit of the all-zero bitstring `allZero N` is `false`. -/
theorem allZero_apply (N : ℕ) (q : Fin N) : allZero N q = false := by rfl

/-- The all-zero `N`-qubit state `|0⟩^{⊗ N}`. -/
@[expose] noncomputable def allZeroKet (N : ℕ) : Qubits N :=
  ket (allZero N)

/-- Computational-basis amplitudes of `allZeroKet N`. -/
theorem allZeroKet_apply (N : ℕ) (x : Fin N → Bool) :
    (allZeroKet N).ofLp x = if x = allZero N then 1 else 0 :=
  ket_apply (allZero N) x

/-- The all-zero state `|0⟩^{⊗ N}` has unit Euclidean norm. -/
theorem norm_allZeroKet (N : ℕ) : ‖allZeroKet N‖ = 1 :=
  norm_ket (allZero N)

/-- The left qubit `i` of nearest-neighbor bond `i ∈ {0, ..., N - 2}`. -/
@[expose] def leftSite {N : ℕ} (i : Fin (N - 1)) : Fin N :=
  ⟨i.val, by omega⟩

/-- The right qubit `i + 1` of nearest-neighbor bond `i ∈ {0, ..., N - 2}`. -/
@[expose] def rightSite {N : ℕ} (i : Fin (N - 1)) : Fin N :=
  ⟨i.val + 1, by omega⟩

/-- Underlying index value of `leftSite i`. -/
theorem leftSite_val {N : ℕ} (i : Fin (N - 1)) : (leftSite i).val = i.val := by rfl

/-- Underlying index value of `rightSite i`. -/
theorem rightSite_val {N : ℕ} (i : Fin (N - 1)) : (rightSite i).val = i.val + 1 := by rfl

/-- The two endpoints of every nearest-neighbor bond are distinct. -/
theorem leftSite_ne_rightSite {N : ℕ} (i : Fin (N - 1)) : leftSite i ≠ rightSite i := by
  intro h
  have hv : (leftSite i).val = (rightSite i).val := congrArg Fin.val h
  simp only [leftSite, rightSite] at hv
  omega

/-- The 2-wire embedding sending wire `0 ↦ a` and wire `1 ↦ b` for distinct qubits `a ≠ b`. -/
@[expose] def pairEmb {N : ℕ} {a b : Fin N} (hab : a ≠ b) : Fin 2 ↪ Fin N where
  toFun k := if k = 0 then a else b
  inj' k₁ k₂ h := by
    fin_cases k₁ <;> fin_cases k₂ <;> simp_all

@[simp] theorem pairEmb_zero {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    pairEmb hab 0 = a := rfl

@[simp] theorem pairEmb_one {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    pairEmb hab 1 = b := rfl

/-- The bitstring permutation on 2 qubits that swaps qubit 0 and qubit 1. -/
@[expose] def swapBits : Equiv.Perm (Fin 2 → Bool) :=
  Equiv.arrowCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl Bool)

/-- The 2-qubit SWAP unitary gate. -/
@[expose] noncomputable def swapGate : Gate 2 :=
  Gate.ofPerm swapBits

/-- The 2-qubit SWAP gate is self-inverse (`SWAP^2 = I`). -/
theorem swapGate_mul_self : swapGate * swapGate = 1 := by
  ext y x
  change ∑ z : Fin 2 → Bool,
      (swapGate : Matrix _ _ ℂ) y z * (swapGate : Matrix _ _ ℂ) z x =
    (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x
  simp only [swapGate, Gate.ofPerm_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
  have hinv : ∀ z : Fin 2 → Bool, swapBits (swapBits z) = z := by
    intro z
    funext k
    fin_cases k <;> rfl
  simp [hinv]

/-- The 2-qubit SWAP gate is Hermitian (`SWAP† = SWAP`). -/
theorem star_swapGate : star swapGate = swapGate := by
  have h : swapGate = swapGate⁻¹ := eq_inv_of_mul_eq_one_left swapGate_mul_self
  simpa [Unitary.star_eq_inv] using h.symm

/-- A SWAP gate placed on two distinct qubits `a ≠ b`. -/
@[expose] noncomputable def placedSwap {N : ℕ} {a b : Fin N} (hab : a ≠ b) : PlacedGate N :=
  ⟨2, swapGate, pairEmb hab⟩

/-- A nearest-neighbor SWAP gate on bond `(i, i + 1)`. -/
@[expose] noncomputable def adjSwap {N : ℕ} (i : Fin (N - 1)) : PlacedGate N :=
  placedSwap (leftSite_ne_rightSite i)

/-- The unitary operator `P_π` on `N` qubits induced by a qubit permutation `π : Perm (Fin N)`,
acting on computational basis states by `P_π |x⟩ = |x ∘ π⁻¹⟩`. -/
@[expose] noncomputable def permOp {N : ℕ} (π : Equiv.Perm (Fin N)) :
    Matrix.unitaryGroup (Fin N → Bool) ℂ :=
  Gate.ofPerm (Equiv.arrowCongr π (Equiv.refl Bool))

/-- Matrix entry formula for the qubit permutation operator `permOp π`. -/
theorem permOp_apply {N : ℕ} (π : Equiv.Perm (Fin N)) (y x : Fin N → Bool) :
    (permOp π : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      if y = x ∘ π.symm then 1 else 0 := by
  simp only [permOp, Gate.ofPerm_apply]
  rfl

/-- The identity permutation induces the identity unitary operator. -/
theorem permOp_one {N : ℕ} : permOp (1 : Equiv.Perm (Fin N)) = 1 := by
  ext y x
  change (permOp (1 : Equiv.Perm (Fin N)) : Matrix _ _ ℂ) y x =
    (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x
  rw [permOp_apply, Matrix.one_apply]
  have h1 : x ∘ (1 : Equiv.Perm (Fin N)).symm = x := rfl
  rw [h1]

/-- `permOp` is a group homomorphism from `Perm (Fin N)` to the unitary group on `N` qubits. -/
theorem permOp_mul {N : ℕ} (π σ : Equiv.Perm (Fin N)) :
    permOp (π * σ) = permOp π * permOp σ := by
  ext y x
  change (permOp (π * σ) : Matrix _ _ ℂ) y x =
    ∑ z : Fin N → Bool, (permOp π : Matrix _ _ ℂ) y z * (permOp σ : Matrix _ _ ℂ) z x
  simp only [permOp_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcomp : x ∘ (π * σ).symm = (x ∘ σ.symm) ∘ π.symm := by
    funext q
    rfl
  rw [hcomp]

/-- `permOp` preserves inverses: `P_{π⁻¹} = P_π⁻¹`. -/
theorem permOp_inv {N : ℕ} (π : Equiv.Perm (Fin N)) :
    permOp π⁻¹ = (permOp π)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← permOp_mul, inv_mul_cancel, permOp_one]

/-- Action of `permOp π` on a computational basis state `|x⟩`. -/
theorem permOp_eval_ket {N : ℕ} (π : Equiv.Perm (Fin N)) (x : Fin N → Bool) :
    unitaryEquiv (permOp π) (ket x) = ket (x ∘ π.symm) := by
  ext y
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, permOp_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The all-zero input state `|0⟩^{⊗ N}` is invariant under every qubit permutation `P_π`. -/
theorem permOp_allZeroKet {N : ℕ} (π : Equiv.Perm (Fin N)) :
    unitaryEquiv (permOp π) (allZeroKet N) = allZeroKet N := by
  rw [allZeroKet, permOp_eval_ket]
  rfl

/-- Matrix-vector form of permutation invariance of `|0⟩^{⊗ N}`. -/
theorem permOp_mulVec_allZero {N : ℕ} (π : Equiv.Perm (Fin N)) :
    (permOp π : Matrix _ _ ℂ) *ᵥ (allZeroKet N).ofLp = (allZeroKet N).ofLp := by
  simpa [unitaryEquiv_apply] using congrArg WithLp.ofLp (permOp_allZeroKet π)

/-- A placed SWAP gate on qubits `(a, b)` equals the permutation operator `P_{(a b)}`. -/
theorem placedSwap_matrix_eq_permOp {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    (placedSwap hab).matrix = permOp (Equiv.swap a b) := by
  ext y x
  rw [PlacedGate.matrix_apply, permOp_apply]
  change (if ∀ j, (¬∃ i : Fin 2, pairEmb hab i = j) → y j = x j then
      (swapGate : Matrix _ _ ℂ) (y ∘ pairEmb hab) (x ∘ pairEmb hab) else 0) =
    if y = x ∘ (Equiv.swap a b).symm then 1 else 0
  have hiff :
      ((∀ j, (¬∃ i : Fin 2, pairEmb hab i = j) → y j = x j) ∧
        y ∘ pairEmb hab = swapBits (x ∘ pairEmb hab)) ↔
      y = x ∘ (Equiv.swap a b).symm := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hja : j = a
      · subst hja
        have h0 := congrFun hon 0
        simpa [swapBits, Equiv.arrowCongr, Equiv.swap_apply_left] using h0
      · by_cases hjb : j = b
        · subst hjb
          have h1 := congrFun hon 1
          simpa [swapBits, Equiv.arrowCongr, Equiv.swap_apply_right] using h1
        · have hnot : ¬∃ i : Fin 2, pairEmb hab i = j := by
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hja hi.symm
            · exact hjb hi.symm
          have hsw : (Equiv.swap a b).symm j = j := by
            simpa [Equiv.symm_swap] using Equiv.swap_apply_of_ne_of_ne hja hjb
          rw [Function.comp_apply, hsw]
          exact hoff j hnot
    · intro hy
      subst hy
      refine ⟨?_, ?_⟩
      · intro j hj
        have hja : j ≠ a := fun h ↦ hj ⟨0, by simp [h]⟩
        have hjb : j ≠ b := fun h ↦ hj ⟨1, by simp [h]⟩
        simp [Function.comp, Equiv.swap_apply_of_ne_of_ne hja hjb]
      · funext i
        fin_cases i
        · simp [swapBits, Equiv.arrowCongr, Function.comp, Equiv.swap_apply_left]
        · simp [swapBits, Equiv.arrowCongr, Function.comp, Equiv.swap_apply_right]
  simp only [swapGate, Gate.ofPerm_apply]
  split_ifs <;> first | rfl | exfalso; grind

/-- A nearest-neighbor SWAP gate on bond `i` equals `permOp (Equiv.swap i (i + 1))`. -/
theorem adjSwap_matrix_eq_permOp {N : ℕ} (i : Fin (N - 1)) :
    (adjSwap i).matrix = permOp (Equiv.swap (leftSite i) (rightSite i)) :=
  placedSwap_matrix_eq_permOp (leftSite_ne_rightSite i)

/-- Every nearest-neighbor SWAP gate is self-inverse. -/
theorem adjSwap_matrix_mul_self {N : ℕ} (i : Fin (N - 1)) :
    (adjSwap i).matrix * (adjSwap i).matrix = 1 := by
  rw [adjSwap_matrix_eq_permOp, ← permOp_mul, Equiv.swap_mul_self, permOp_one]

/-- Distinct qubit permutations induce distinct unitary operators `permOp`. -/
theorem permOp_injective {N : ℕ} : Function.Injective (@permOp N) := by
  intro π σ h
  ext q
  by_contra hne
  let x : Fin N → Bool := fun j ↦ decide (j = q)
  have hket := congrArg (fun U ↦ unitaryEquiv U (ket x)) h
  rw [permOp_eval_ket, permOp_eval_ket] at hket
  have heq : (ket (x ∘ π.symm)).ofLp (x ∘ π.symm) = (ket (x ∘ σ.symm)).ofLp (x ∘ π.symm) := by
    rw [hket]
  have hfun : x ∘ π.symm = x ∘ σ.symm := by
    by_contra hfun
    simp [ket_apply, hfun] at heq
  have hval := congrFun hfun (π q)
  simp only [x, Function.comp, Equiv.symm_apply_apply, decide_true] at hval
  have hsymm : σ.symm (π q) = q := of_decide_eq_true hval.symm
  have hπσ : π q = σ q := by
    have := congrArg σ hsymm
    simpa using this
  exact hne (congrArg Fin.val hπσ)

/-- `permOp π = 1` if and only if `π = 1`. -/
theorem permOp_eq_one_iff {N : ℕ} (π : Equiv.Perm (Fin N)) : permOp π = 1 ↔ π = 1 := by
  constructor
  · intro h
    exact permOp_injective (h.trans permOp_one.symm)
  · rintro rfl
    exact permOp_one

/-! ### Qubit Reindexing and Circuit Inverses -/

/-- Relabel the wires of a placed gate by a qubit permutation `π`. -/
@[expose] def reindexGate {N : ℕ} (π : Equiv.Perm (Fin N)) (g : PlacedGate N) : PlacedGate N :=
  g.mapWires π.toEmbedding

/-- Relabel the wires of every gate in a circuit by a qubit permutation `π`
(Section 2.2.3, Algorithm 1 lines 150–151). -/
@[expose] def reindexCircuit {N : ℕ} (π : Equiv.Perm (Fin N)) (C : Circuit N) : Circuit N :=
  Circuit.mapWires π.toEmbedding C

/-- Reindexing by a permutation does not change circuit gate count. -/
theorem reindexCircuit_length {N : ℕ} (π : Equiv.Perm (Fin N)) (C : Circuit N) :
    (reindexCircuit π C).length = C.length := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    change (g.mapWires π.toEmbedding :: reindexCircuit π C).length = (g :: C).length
    simp only [List.length_cons, ih]

/-- Reindexing distributes over circuit concatenation. -/
theorem reindexCircuit_append {N : ℕ} (π : Equiv.Perm (Fin N)) (C D : Circuit N) :
    reindexCircuit π (C ++ D) = reindexCircuit π C ++ reindexCircuit π D := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    change g.mapWires π.toEmbedding :: reindexCircuit π (C ++ D) =
      g.mapWires π.toEmbedding :: (reindexCircuit π C ++ reindexCircuit π D)
    rw [ih]

/-- Reindexing by the identity permutation leaves a circuit unchanged. -/
theorem reindexCircuit_one {N : ℕ} (C : Circuit N) : reindexCircuit 1 C = C := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    change g.mapWires (1 : Equiv.Perm (Fin N)).toEmbedding :: reindexCircuit 1 C = g :: C
    rw [ih]
    congr 1

/-- Composing two qubit reindexings corresponds to permutation multiplication. -/
theorem reindexCircuit_mul {N : ℕ} (π σ : Equiv.Perm (Fin N)) (C : Circuit N) :
    reindexCircuit (π * σ) C = reindexCircuit π (reindexCircuit σ C) := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    change g.mapWires (π * σ).toEmbedding :: reindexCircuit (π * σ) C =
      (g.mapWires σ.toEmbedding).mapWires π.toEmbedding :: reindexCircuit π (reindexCircuit σ C)
    rw [ih]
    congr 1

/-- Reindexing wires preserves 2-locality of a quantum circuit. -/
theorem twoLocal_reindexCircuit {N : ℕ} (π : Equiv.Perm (Fin N)) {C : Circuit N}
    (hC : Cslib.Circuits.Frontier.TwoLocal C) :
    Cslib.Circuits.Frontier.TwoLocal (reindexCircuit π C) := by
  intro g hg
  simp only [reindexCircuit, Circuit.mapWires, List.mem_map] at hg
  rcases hg with ⟨g₀, hg₀, rfl⟩
  exact hC g₀ hg₀

/-- Every matrix entry of `permOp π * M * permOp π⁻¹` equals `M (y ∘ π) (x ∘ π)`. -/
theorem permOp_conj_apply {N : ℕ} (π : Equiv.Perm (Fin N))
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (y x : Fin N → Bool) :
    ((permOp π : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * M *
      (permOp π⁻¹ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) y x =
      M (y ∘ π) (x ∘ π) := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, permOp_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  have hL : ∀ z : Fin N → Bool, (y = z ∘ π.symm) ↔ z = y ∘ π := by
    intro z
    constructor
    · intro h
      funext q
      have := congrFun h (π q)
      simpa [Function.comp] using this.symm
    · intro h
      funext q
      have := congrFun h (π.symm q)
      simpa [Function.comp] using this.symm
  simp only [hL, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hR : x ∘ π⁻¹.symm = x ∘ π := by
    funext q
    rfl
  simp [hR]

/-- Conjugating a placed gate by `permOp π` reindexes its wires by `π`. -/
theorem matrix_reindexGate {N : ℕ} (π : Equiv.Perm (Fin N)) (g : PlacedGate N) :
    (reindexGate π g).matrix = permOp π * g.matrix * (permOp π)⁻¹ := by
  ext y x
  rw [← permOp_inv]
  change ((g.mapWires π.toEmbedding).matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
    ((permOp π : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
      (g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
      (permOp π⁻¹ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) y x
  rw [PlacedGate.matrix_mapWires, permOp_conj_apply]
  have hAgree : AgreeOff π.toEmbedding y x := by
    intro j hj
    exact False.elim (hj (π.symm j) (by simp))
  simp [hAgree]

/-- Conjugating a circuit unitary by `permOp π` reindexes all circuit wires by `π`. -/
theorem matrix_reindexCircuit {N : ℕ} (π : Equiv.Perm (Fin N)) (C : Circuit N) :
    (reindexCircuit π C).matrix = permOp π * C.matrix * (permOp π)⁻¹ := by
  induction C with
  | nil =>
    simp [reindexCircuit, Circuit.mapWires_nil, Circuit.matrix_nil]
  | cons g C ih =>
    change Circuit.matrix (reindexGate π g :: reindexCircuit π C) = _
    rw [Circuit.matrix_cons, Circuit.matrix_cons, ih, matrix_reindexGate]
    group

/-- The adjoint (inverse) of a placed quantum gate. -/
@[expose] noncomputable def daggerGate {N : ℕ} (g : PlacedGate N) : PlacedGate N :=
  ⟨g.arity, g.gate⁻¹, g.wires⟩

/-- The adjoint (mirror inverse) `C†` of a quantum circuit `C`. -/
@[expose] noncomputable def daggerCircuit {N : ℕ} (C : Circuit N) : Circuit N :=
  (C.map daggerGate).reverse

/-- The unitary of `daggerGate g` is `g.matrix⁻¹`. -/
theorem matrix_daggerGate {N : ℕ} (g : PlacedGate N) :
    (daggerGate g).matrix = g.matrix⁻¹ :=
  map_inv (place g.wires) g.gate

/-- The unitary of the mirror-inverse circuit `daggerCircuit C` is `C.matrix⁻¹`. -/
theorem matrix_daggerCircuit {N : ℕ} (C : Circuit N) :
    (daggerCircuit C).matrix = C.matrix⁻¹ := by
  induction C with
  | nil =>
    simp [daggerCircuit, Circuit.matrix_nil]
  | cons g C ih =>
    simp only [daggerCircuit, List.map_cons, List.reverse_cons, Circuit.matrix_append,
      Circuit.matrix_cons, Circuit.matrix_nil, one_mul, _root_.mul_inv_rev]
    rw [matrix_daggerGate]
    exact congrArg (g.matrix⁻¹ * ·) ih

/-- An unobfuscated mirror circuit `C ++ daggerCircuit C` evaluates to the identity unitary. -/
theorem matrix_append_daggerCircuit {N : ℕ} (C : Circuit N) :
    (C ++ daggerCircuit C).matrix = 1 := by
  rw [Circuit.matrix_append, matrix_daggerCircuit, inv_mul_cancel]

/-- Taking the mirror inverse commutes with qubit reindexing. -/
theorem daggerCircuit_reindexCircuit {N : ℕ} (π : Equiv.Perm (Fin N)) (C : Circuit N) :
    daggerCircuit (reindexCircuit π C) = reindexCircuit π (daggerCircuit C) := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    change daggerCircuit (reindexGate π g :: reindexCircuit π C) =
      reindexCircuit π ((daggerGate g :: C.map daggerGate).reverse)
    simp only [daggerCircuit, List.map_cons, List.reverse_cons]
    rw [reindexCircuit_append]
    exact congrArg (· ++ [reindexGate π (daggerGate g)]) ih

/-- Taking the mirror inverse of a circuit ending with gate `g` prepends `daggerGate g`. -/
theorem daggerCircuit_append_singleton {N : ℕ} (V : Circuit N) (g : PlacedGate N) :
    daggerCircuit (V ++ [g]) = daggerGate g :: daggerCircuit V := by
  simp [daggerCircuit, List.map_append, List.reverse_append]

/-- Taking the mirror inverse preserves 2-locality of a quantum circuit. -/
theorem twoLocal_daggerCircuit {N : ℕ} {C : Circuit N}
    (hC : Cslib.Circuits.Frontier.TwoLocal C) :
    Cslib.Circuits.Frontier.TwoLocal (daggerCircuit C) := by
  intro g hg
  simp only [daggerCircuit, List.mem_reverse, List.mem_map] at hg
  rcases hg with ⟨g₀, hg₀, rfl⟩
  exact hC g₀ hg₀

/-! ### Linear-Connectivity Circuits and Exact Transpilation -/

/-- A placed gate obeys linear (nearest-neighbor) connectivity if it acts on at most 2 qubits and
any 2-qubit gate acts on adjacent wires `|w_0 - w_1| = 1` (Section 2.1). -/
@[expose] def IsLinearGate {N : ℕ} (g : PlacedGate N) : Prop :=
  g.arity ≤ 2 ∧
    ∀ h : g.arity = 2,
      Int.natAbs ((g.wires (Fin.cast h.symm 0)).val - (g.wires (Fin.cast h.symm 1)).val : ℤ) = 1

/-- A circuit has linear (nearest-neighbor) connectivity if every gate in it does. -/
@[expose] def IsLinearCircuit {N : ℕ} (C : Circuit N) : Prop :=
  ∀ g ∈ C, IsLinearGate g

/-- Every nearest-neighbor SWAP gate is linear. -/
theorem isLinearGate_adjSwap {N : ℕ} (i : Fin (N - 1)) : IsLinearGate (adjSwap i) := by
  refine ⟨le_rfl, ?_⟩
  intro _
  change Int.natAbs ((leftSite i).val - (rightSite i).val : ℤ) = 1
  simp only [leftSite, rightSite]
  omega

/-- A staircase of adjacent SWAPs moving wire `a` rightward step-by-step to `a + d`. -/
noncomputable def swapStaircase {N : ℕ} (a : ℕ) : (d : ℕ) → a + d < N → Circuit N
  | 0, _ => []
  | d + 1, h =>
    adjSwap ⟨a, by omega⟩ :: swapStaircase (a + 1) d (by omega)

/-- Every gate in `swapStaircase` is a nearest-neighbor SWAP gate. -/
theorem isLinearCircuit_swapStaircase {N : ℕ} (a d : ℕ) (h : a + d < N) :
    IsLinearCircuit (swapStaircase a d h) := by
  induction d generalizing a with
  | zero =>
    intro g hg
    simp [swapStaircase] at hg
  | succ d ih =>
    intro g hg
    simp only [swapStaircase, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact isLinearGate_adjSwap _
    · exact ih (a + 1) (by omega) g hg

/-- The qubit permutation realized by `swapStaircase a d h`. -/
def staircasePerm {N : ℕ} (a : ℕ) : (d : ℕ) → a + d < N → Equiv.Perm (Fin N)
  | 0, _ => 1
  | d + 1, h =>
    staircasePerm (a + 1) d (by omega) *
      Equiv.swap (leftSite ⟨a, by omega⟩) (rightSite ⟨a, by omega⟩)

/-- The unitary of `swapStaircase` equals `permOp (staircasePerm ...)`. -/
theorem matrix_swapStaircase {N : ℕ} (a d : ℕ) (h : a + d < N) :
    (swapStaircase a d h).matrix = permOp (staircasePerm a d h) := by
  induction d generalizing a with
  | zero =>
    simp [swapStaircase, staircasePerm, Circuit.matrix_nil, permOp_one]
  | succ d ih =>
    simp only [swapStaircase, staircasePerm, Circuit.matrix_cons]
    rw [ih, adjSwap_matrix_eq_permOp, ← permOp_mul]

/-- The inverse of `swapStaircase` is its reversal. -/
theorem matrix_swapStaircase_reverse {N : ℕ} (a d : ℕ) (h : a + d < N) :
    Circuit.matrix (swapStaircase a d h).reverse = (swapStaircase a d h).matrix⁻¹ := by
  induction d generalizing a with
  | zero =>
    simp [swapStaircase, Circuit.matrix_nil]
  | succ d ih =>
    simp only [swapStaircase, List.reverse_cons, Circuit.matrix_append, Circuit.matrix_cons,
      Circuit.matrix_nil, one_mul, _root_.mul_inv_rev]
    rw [ih (a + 1) (by omega)]
    have hinv : (adjSwap ⟨a, by omega⟩ : PlacedGate N).matrix =
        (adjSwap ⟨a, by omega⟩).matrix⁻¹ :=
      eq_inv_of_mul_eq_one_left (adjSwap_matrix_mul_self _)
    rw [← hinv]

private theorem staircasePerm_apply_eq {N : ℕ} (a d : ℕ) (h : a + d < N) :
    staircasePerm a d h ⟨a, by omega⟩ = ⟨a + d, h⟩ := by
  induction d generalizing a with
  | zero =>
    simp [staircasePerm]
  | succ d ih =>
    simp only [staircasePerm, Equiv.Perm.coe_mul, Function.comp_apply]
    have hswap : Equiv.swap (leftSite (N := N) ⟨a, by omega⟩) (rightSite ⟨a, by omega⟩)
        ⟨a, by omega⟩ = ⟨a + 1, by omega⟩ := by
      simp [leftSite, rightSite]
    rw [hswap]
    have hrec := ih (a + 1) (by omega)
    exact hrec.trans (Fin.ext (by dsimp; omega))

private theorem staircasePerm_apply_gt {N : ℕ} (a d : ℕ) (h : a + d < N)
    (q : Fin N) (hq : a + d < q.val) :
    staircasePerm a d h q = q := by
  induction d generalizing a with
  | zero =>
    simp [staircasePerm]
  | succ d ih =>
    simp only [staircasePerm, Equiv.Perm.coe_mul, Function.comp_apply]
    have hne1 : q ≠ leftSite ⟨a, by omega⟩ := by
      intro heq
      have := congrArg Fin.val heq
      simp [leftSite] at this
      omega
    have hne2 : q ≠ rightSite ⟨a, by omega⟩ := by
      intro heq
      have := congrArg Fin.val heq
      simp [rightSite] at this
      omega
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    exact ih (a + 1) (by omega) (by omega)

/-- Transpile a single placed gate (of arity `≤ 2`) into a linear-connectivity circuit using
adjacent SWAP staircases (Section 2.1). -/
noncomputable def transpileGate {N : ℕ} (g : PlacedGate N) : Circuit N :=
  if h2 : g.arity = 2 then
    let w0 : Fin N := g.wires (Fin.cast h2.symm 0)
    let w1 : Fin N := g.wires (Fin.cast h2.symm 1)
    let U : Gate 2 := h2 ▸ g.gate
    if hlt : w0.val < w1.val then
      let s := swapStaircase w0.val (w1.val - w0.val - 1) (by have := w1.isLt; omega)
      let gAdj : PlacedGate N := ⟨2, U, pairEmb
        (a := ⟨w1.val - 1, by have := w1.isLt; omega⟩) (b := w1) (by
          intro h
          have hv := congrArg Fin.val h
          dsimp at hv
          omega)⟩
      s ++ [gAdj] ++ s.reverse
    else
      let hgt : w1.val < w0.val := by
        have hne : w0 ≠ w1 := by
          intro heq
          have h01 := g.wires.injective heq
          have hv := congrArg Fin.val h01
          simp at hv
        have hv : w0.val ≠ w1.val := fun h ↦ hne (Fin.ext h)
        omega
      let s := swapStaircase w1.val (w0.val - w1.val - 1) (by have := w0.isLt; omega)
      let gAdj : PlacedGate N := ⟨2, U, pairEmb
        (a := w0) (b := ⟨w0.val - 1, by have := w0.isLt; omega⟩) (by
          intro h
          have hv := congrArg Fin.val h
          dsimp at hv
          omega)⟩
      s ++ [gAdj] ++ s.reverse
  else
    [g]

/-- Constructive transpiler from any 2-local all-to-all circuit to linear (nearest-neighbor)
connectivity (Section 2.1, Algorithm 1 line 120). -/
noncomputable def transpileLinear {N : ℕ} (C : Circuit N) : Circuit N :=
  C.flatMap transpileGate

/-- Transpiling a gate of arity `≤ 2` yields a linear-connectivity circuit. -/
theorem isLinearCircuit_transpileGate {N : ℕ} {g : PlacedGate N} (hg : g.arity ≤ 2) :
    IsLinearCircuit (transpileGate g) := by
  unfold transpileGate
  by_cases h2 : g.arity = 2
  · simp only [h2, ↓reduceDIte]
    by_cases hlt : (g.wires (Fin.cast h2.symm 0)).val < (g.wires (Fin.cast h2.symm 1)).val
    · simp only [hlt, ↓reduceDIte]
      intro x hx
      simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hx
      rcases hx with (hx | rfl) | hx
      · exact isLinearCircuit_swapStaircase _ _ _ x hx
      · refine ⟨le_rfl, ?_⟩
        intro _
        change Int.natAbs (((g.wires (Fin.cast h2.symm 1)).val - 1 : ℕ) -
          (g.wires (Fin.cast h2.symm 1)).val : ℤ) = 1
        omega
      · exact isLinearCircuit_swapStaircase _ _ _ x hx
    · simp only [hlt, ↓reduceDIte]
      intro x hx
      simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hx
      rcases hx with (hx | rfl) | hx
      · exact isLinearCircuit_swapStaircase _ _ _ x hx
      · refine ⟨le_rfl, ?_⟩
        intro _
        have hgt : (g.wires (Fin.cast h2.symm 1)).val < (g.wires (Fin.cast h2.symm 0)).val := by
          have hne : g.wires (Fin.cast h2.symm 0) ≠ g.wires (Fin.cast h2.symm 1) := by
            intro heq
            have hv := congrArg Fin.val (g.wires.injective heq)
            simp at hv
          have hv : (g.wires (Fin.cast h2.symm 0)).val ≠ (g.wires (Fin.cast h2.symm 1)).val :=
            fun h ↦ hne (Fin.ext h)
          omega
        change Int.natAbs ((g.wires (Fin.cast h2.symm 0)).val -
          ((g.wires (Fin.cast h2.symm 0)).val - 1 : ℕ) : ℤ) = 1
        omega
      · exact isLinearCircuit_swapStaircase _ _ _ x hx
  · simp only [h2, ↓reduceDIte]
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨hg, fun h ↦ False.elim (h2 h)⟩

/-- Transpiling any 2-local circuit produces a linear-connectivity circuit. -/
theorem isLinearCircuit_transpileLinear {N : ℕ} {C : Circuit N}
    (hC : Cslib.Circuits.Frontier.TwoLocal C) :
    IsLinearCircuit (transpileLinear C) := by
  intro x hx
  simp only [transpileLinear, List.mem_flatMap] at hx
  rcases hx with ⟨g, hgC, hgx⟩
  exact isLinearCircuit_transpileGate (hC g hgC) x hgx

/-- Exact semantic preservation of `transpileGate`: decomposing a long-range 2-qubit gate into
adjacent SWAPs and a nearest-neighbor gate preserves its exact unitary matrix. -/
theorem matrix_transpileGate {N : ℕ} (g : PlacedGate N) :
    (transpileGate g).matrix = g.matrix := by
  unfold transpileGate
  by_cases h2 : g.arity = 2
  · cases g with
    | mk arity gate wires =>
      dsimp only at h2 ⊢
      subst h2
      by_cases hlt : (wires 0).val < (wires 1).val
      · simp only [↓reduceDIte, Fin.cast_refl, id_eq, hlt]
        let w0 := wires 0
        let w1 := wires 1
        have hw1 : w1.val < N := w1.isLt
        let d := w1.val - w0.val - 1
        let π := staircasePerm (N := N) w0.val d (by omega)
        let gAdj : PlacedGate N := ⟨2, gate, pairEmb
          (a := ⟨w1.val - 1, by omega⟩) (b := w1) (by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
        change Circuit.matrix (swapStaircase w0.val d (by omega) ++ [gAdj] ++
          (swapStaircase w0.val d (by omega)).reverse) = (PlacedGate.mk 2 gate wires).matrix
        rw [Circuit.matrix_append, Circuit.matrix_append, Circuit.matrix_cons,
          Circuit.matrix_nil, one_mul, matrix_swapStaircase_reverse, matrix_swapStaircase,
          ← permOp_inv, ← mul_assoc]
        have hconj : (permOp π⁻¹) * gAdj.matrix * permOp π =
            (reindexGate π⁻¹ gAdj).matrix := by
          rw [matrix_reindexGate, ← permOp_inv, inv_inv]
        rw [hconj]
        congr 1
        change PlacedGate.mk 2 gate (gAdj.wires.trans π⁻¹.toEmbedding) = PlacedGate.mk 2 gate wires
        congr 1
        apply Function.Embedding.ext
        intro k
        fin_cases k
        · change π.symm ⟨w1.val - 1, by omega⟩ = w0
          rw [Equiv.symm_apply_eq]
          have heq := staircasePerm_apply_eq (N := N) w0.val d (by omega)
          exact (Fin.ext (by dsimp; omega)).trans heq.symm
        · change π.symm w1 = w1
          rw [Equiv.symm_apply_eq]
          exact (staircasePerm_apply_gt (N := N) w0.val d (by omega) w1 (by omega)).symm
      · simp only [↓reduceDIte, Fin.cast_refl, id_eq, hlt]
        let w0 := wires 0
        let w1 := wires 1
        have hw0 : w0.val < N := w0.isLt
        have hgt : w1.val < w0.val := by
          have hne : w0 ≠ w1 := fun heq ↦ (by decide : (0 : Fin 2) ≠ 1) (wires.injective heq)
          have hv : w0.val ≠ w1.val := fun h ↦ hne (Fin.ext h)
          omega
        let d := w0.val - w1.val - 1
        let π := staircasePerm (N := N) w1.val d (by omega)
        let gAdj : PlacedGate N := ⟨2, gate, pairEmb
          (a := w0) (b := ⟨w0.val - 1, by omega⟩) (by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
        change Circuit.matrix (swapStaircase w1.val d (by omega) ++ [gAdj] ++
          (swapStaircase w1.val d (by omega)).reverse) = (PlacedGate.mk 2 gate wires).matrix
        rw [Circuit.matrix_append, Circuit.matrix_append, Circuit.matrix_cons,
          Circuit.matrix_nil, one_mul, matrix_swapStaircase_reverse, matrix_swapStaircase,
          ← permOp_inv, ← mul_assoc]
        have hconj : (permOp π⁻¹) * gAdj.matrix * permOp π =
            (reindexGate π⁻¹ gAdj).matrix := by
          rw [matrix_reindexGate, ← permOp_inv, inv_inv]
        rw [hconj]
        congr 1
        change PlacedGate.mk 2 gate (gAdj.wires.trans π⁻¹.toEmbedding) = PlacedGate.mk 2 gate wires
        congr 1
        apply Function.Embedding.ext
        intro k
        fin_cases k
        · change π.symm w0 = w0
          rw [Equiv.symm_apply_eq]
          exact (staircasePerm_apply_gt (N := N) w1.val d (by omega) w0 (by omega)).symm
        · change π.symm ⟨w0.val - 1, by omega⟩ = w1
          rw [Equiv.symm_apply_eq]
          have heq := staircasePerm_apply_eq (N := N) w1.val d (by omega)
          exact (Fin.ext (by dsimp; omega)).trans heq.symm
  · simp [h2, Circuit.matrix_cons, Circuit.matrix_nil]

/-- Exact semantic preservation of `transpileLinear`: linear-connectivity transpilation preserves
the full circuit unitary identically (Section 2.1, Algorithm 1 line 120). -/
theorem matrix_transpileLinear {N : ℕ} (C : Circuit N) :
    (transpileLinear C).matrix = C.matrix := by
  induction C with
  | nil =>
    simp [transpileLinear, Circuit.matrix_nil]
  | cons g C ih =>
    change Circuit.matrix (transpileGate g ++ transpileLinear C) = Circuit.matrix (g :: C)
    rw [Circuit.matrix_append, Circuit.matrix_cons, ih, matrix_transpileGate]

end Papers.arxiv_2604_21908
