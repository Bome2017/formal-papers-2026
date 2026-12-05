module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Beckey, Fernando Granha Jeronimo, Pei
   Wu, "An Optimal Analysis of the Product Test", arXiv:2607.21477,
   https://arxiv.org/abs/2607.21477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Computability.Circuit.Quantum.AcceptOperator
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import CslibFrontier.Computability.Complexity.Classes.QMA
public import CslibFrontier.Foundations.Data.BitString.Block
public import Papers.arxiv_2607_21477.HarrowMontanaro

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harrow–Montanaro Two-Merlin Verifier Circuit Definitions and Uniformity

Definitions of `QMA_m(k)_{σ,c}` (`PromiseQMAk`), qubit block reshaping (`merlinProdState`,
`unblockState`, `unblockTwoState`, `verifierAcceptMatrix`), Hadamard and controlled-SWAP gate
primitives, and the polynomial-time uniform two-Merlin simulator circuit family
`hmSimulatorFamily` for Section 7 (`prop:hm-improved-parameter`, `eq:hm-improved-inclusion`) of
*An Optimal Analysis of the Product Test* (`arXiv:2607.21477`).

## Main definitions

* `Papers.arxiv_2607_21477.merlinProdState`: tensor product of `k` unentangled `p`-qubit Merlin
  witness states inside `Qubits (k * p)`.
* `Papers.arxiv_2607_21477.IsQMAkVerifier`, `Papers.arxiv_2607_21477.PromiseQMAk`: the
  `k`-Merlin quantum complexity class `QMA_m(k)_{σ,c}` over polynomial-time uniform verifier
  families.
* `Papers.arxiv_2607_21477.hmSimulatorFamily`: polynomial-time uniform two-Merlin quantum
  verifier family implementing the Harrow–Montanaro simulation on any `k`-Merlin verifier family.

## Main results

* `Papers.arxiv_2607_21477.re_trace_verifierAcceptMatrix_pureState`,
  `Papers.arxiv_2607_21477.posSemidef_verifierAcceptMatrix`,
  `Papers.arxiv_2607_21477.posSemidef_one_sub_verifierAcceptMatrix`: operator representation of a
  `k`-Merlin verifier family on `k`-blocked states.
-/

public section

namespace Papers.arxiv_2607_21477

open Finset Matrix Cslib Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM
open scoped ComplexOrder

/-! ### Qubit block reshaping and `QMA_m(k)_{σ,c}` -/

/-- Reindex a `Qubits a` state along an equality `a = b`. -/
noncomputable def castQubits {a b : ℕ} (h : a = b) (ψ : Qubits a) : Qubits b :=
  WithLp.toLp 2 fun z => ψ.ofLp (z ∘ Fin.cast h)

theorem castQubits_apply {a b : ℕ} (h : a = b) (ψ : Qubits a) (z : Fin b → Bool) :
    (castQubits h ψ).ofLp z = ψ.ofLp (z ∘ Fin.cast h) := by
  rfl

theorem castQubits_rfl {a : ℕ} (ψ : Qubits a) : castQubits rfl ψ = ψ := by
  ext z; rfl

theorem norm_castQubits {a b : ℕ} (h : a = b) (ψ : Qubits a) : ‖castQubits h ψ‖ = ‖ψ‖ := by
  subst h
  rw [castQubits_rfl]

theorem castQubits_ket {a b : ℕ} (h : a = b) (z : Fin a → Bool) :
    castQubits h (ket z) = ket (z ∘ Fin.cast h.symm) := by
  subst h
  ext w; simp [castQubits_rfl]

/-- Tensor product of `k` unentangled `p`-qubit Merlin witness states inside `Qubits (k * p)`. -/
noncomputable def merlinProdState {k p : ℕ} (v : Fin k → Qubits p) : Qubits (k * p) :=
  WithLp.toLp 2 fun z => ∏ i : Fin k, (v i).ofLp (BitString.block z i)

theorem merlinProdState_apply {k p : ℕ} (v : Fin k → Qubits p) (z : Fin (k * p) → Bool) :
    (merlinProdState v).ofLp z = ∏ i : Fin k, (v i).ofLp (BitString.block z i) := by
  rfl

/-- Reshape a `k * p`-qubit state into a `k`-partite state on `Fin k → (Fin p → Bool)`. -/
noncomputable def unblockState {k p : ℕ} (ψ : Qubits (k * p)) :
    EuclideanSpace ℂ (Fin k → Fin p → Bool) :=
  WithLp.toLp 2 fun x => ψ.ofLp (BitString.blocksEquiv.symm x)

theorem unblockState_apply {k p : ℕ} (ψ : Qubits (k * p)) (x : Fin k → Fin p → Bool) :
    (unblockState ψ).ofLp x = ψ.ofLp (BitString.blocksEquiv.symm x) := by
  rfl

theorem norm_unblockState {k p : ℕ} (ψ : Qubits (k * p)) : ‖unblockState ψ‖ = ‖ψ‖ := by
  have hsq : ‖unblockState ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv (BitString.blocksEquiv (m := k) (k := p)).symm _ _ fun _ => rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

theorem unblockState_merlinProdState {k p : ℕ} (v : Fin k → Qubits p) :
    unblockState (merlinProdState v) = multiProdState v := by
  ext x
  simp [unblockState_apply, merlinProdState_apply, multiProdState_apply]

theorem norm_merlinProdState_of_unit {k p : ℕ} {v : Fin k → Qubits p} (hv : ∀ i, ‖v i‖ = 1) :
    ‖merlinProdState v‖ = 1 := by
  rw [← norm_unblockState, unblockState_merlinProdState]
  exact norm_multiProdState_of_unit hv

/-- Equivalence between `2 * (k * p)`-bit strings and pairs of `k`-blocked `p`-bit strings. -/
def twoMerlinEquiv (k p : ℕ) :
    (Fin (2 * (k * p)) → Bool) ≃ ((Fin k → Fin p → Bool) × (Fin k → Fin p → Bool)) where
  toFun z :=
    (BitString.block (BitString.block z 0), BitString.block (BitString.block z 1))
  invFun ab :=
    BitString.blocksEquiv.symm
      (fun r : Fin 2 =>
        if r = 0 then BitString.blocksEquiv.symm ab.1 else BitString.blocksEquiv.symm ab.2)
  left_inv z := by
    apply (BitString.blocksEquiv (m := 2) (k := k * p)).injective
    ext r i
    simp only [BitString.blocksEquiv_apply, BitString.block_blocksEquiv_symm]
    fin_cases r
    · simp only [BitString.blocksEquiv_symm_block]; rfl
    · simp only [BitString.blocksEquiv_symm_block]; rfl
  right_inv ab := by
    ext j t <;> simp

theorem twoMerlinEquiv_apply {k p : ℕ} (z : Fin (2 * (k * p)) → Bool) :
    twoMerlinEquiv k p z =
      (BitString.block (BitString.block z 0), BitString.block (BitString.block z 1)) := by
  rfl

theorem twoMerlinEquiv_symm_apply {k p : ℕ}
    (ab : (Fin k → Fin p → Bool) × (Fin k → Fin p → Bool)) :
    (twoMerlinEquiv k p).symm ab =
      BitString.blocksEquiv.symm
        (fun r : Fin 2 =>
          if r = 0 then BitString.blocksEquiv.symm ab.1 else BitString.blocksEquiv.symm ab.2) := by
  rfl

/-- Reshape a `2 * (k * p)`-qubit two-Merlin state into a bipartite `k`-partite state. -/
noncomputable def unblockTwoState {k p : ℕ} (Ψ : Qubits (2 * (k * p))) :
    EuclideanSpace ℂ ((Fin k → Fin p → Bool) × (Fin k → Fin p → Bool)) :=
  WithLp.toLp 2 fun ab => Ψ.ofLp ((twoMerlinEquiv k p).symm ab)

theorem unblockTwoState_apply {k p : ℕ} (Ψ : Qubits (2 * (k * p)))
    (ab : (Fin k → Fin p → Bool) × (Fin k → Fin p → Bool)) :
    (unblockTwoState Ψ).ofLp ab = Ψ.ofLp ((twoMerlinEquiv k p).symm ab) := by
  rfl

theorem unblockTwoState_merlinProdState {k p : ℕ} (φ₁ φ₂ : Qubits (k * p)) :
    unblockTwoState (merlinProdState ![φ₁, φ₂]) =
      prodState (unblockState φ₁) (unblockState φ₂) := by
  ext ⟨a, b⟩
  simp [unblockTwoState_apply, merlinProdState_apply, prodState_apply, unblockState_apply,
    twoMerlinEquiv, Fin.prod_univ_two]

/-- The matrix of a `k`-Merlin verifier's acceptance operator `V.acceptOp x` expressed on the
`k`-partite computational basis `Fin k → Fin (m |x|) → Bool`. -/
noncomputable def verifierAcceptMatrix (V : UniformVerifierFamily) {m : ℕ → ℕ} {k : ℕ}
    (hw : V.witnessLength = fun n => k * m n) (x : List Bool) :
    Matrix (Fin k → Fin (m x.length) → Bool) (Fin k → Fin (m x.length) → Bool) ℂ :=
  fun u v =>
    inner ℂ
      (castQubits (congrFun hw x.length).symm (ket (BitString.blocksEquiv.symm u)))
      (V.acceptOp x
        (castQubits (congrFun hw x.length).symm (ket (BitString.blocksEquiv.symm v))))

theorem re_trace_verifierAcceptMatrix_pureState (V : UniformVerifierFamily) {m : ℕ → ℕ} {k : ℕ}
    (hw : V.witnessLength = fun n => k * m n) (x : List Bool) (φ : Qubits (k * m x.length)) :
    (verifierAcceptMatrix V hw x * pureState (unblockState φ)).trace.re =
      V.acceptProb x (castQubits (congrFun hw x.length).symm φ) := by
  have hcast :
      castQubits (congrFun hw x.length).symm φ =
        ∑ u : Fin k → Fin (m x.length) → Bool,
          (unblockState φ).ofLp u •
            castQubits (congrFun hw x.length).symm (ket (BitString.blocksEquiv.symm u)) := by
    have heq := congrFun hw x.length
    ext z
    rw [castQubits_apply, WithLp.ofLp_sum, Finset.sum_apply]
    have hsingle (u : Fin k → Fin (m x.length) → Bool) :
        ((unblockState φ).ofLp u •
          castQubits heq.symm (ket (BitString.blocksEquiv.symm u))).ofLp z =
          if u = BitString.block (z ∘ Fin.cast heq.symm) then
            φ.ofLp (z ∘ Fin.cast heq.symm) else 0 := by
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, castQubits_apply, ket_apply,
        unblockState_apply]
      by_cases hu : u = BitString.block (z ∘ Fin.cast heq.symm)
      · subst hu; simp
      · have hne : z ∘ Fin.cast heq.symm ≠ BitString.blocksEquiv.symm u := fun h =>
          hu (by rw [h]; simp)
        simp [hu, hne]
    simp_rw [hsingle]
    simp
  rw [← V.re_inner_acceptOp x, re_trace_mul_pureState]
  congr 1
  conv_rhs => rw [hcast]
  rw [map_sum, sum_inner]
  simp only [inner_sum, map_smul, inner_smul_left, inner_smul_right, dotProduct, mulVec,
    Pi.star_apply, mul_sum, verifierAcceptMatrix, starRingEnd_apply]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

/-- Imaginary part of the quadratic form `v† A v` of a Hermitian complex matrix vanishes. -/
theorem isHermitian_im_star_dotProduct_mulVec_eq_zero {α : Type*} [Fintype α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (v : α → ℂ) :
    (star v ⬝ᵥ A *ᵥ v).im = 0 := by
  have hconj : star (star v ⬝ᵥ A *ᵥ v) = star v ⬝ᵥ A *ᵥ v := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hij : star (A j i) = A i j := by
      simpa [conjTranspose_apply] using congrFun (congrFun hA.eq i) j
    rw [hij]; ring
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

theorem posSemidef_verifierAcceptMatrix (V : UniformVerifierFamily) {m : ℕ → ℕ} {k : ℕ}
    (hw : V.witnessLength = fun n => k * m n) (x : List Bool) :
    (verifierAcceptMatrix V hw x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext u w
    simp only [conjTranspose_apply, verifierAcceptMatrix]
    have hsym := (V.isPositive_acceptOp x).isSymmetric
    rw [← hsym _ _, ← starRingEnd_apply, inner_conj_symm]
  · let φ : Qubits (k * m x.length) := WithLp.toLp 2 fun z => v (BitString.block z)
    have hunb : unblockState φ = WithLp.toLp 2 v := by
      ext u; simp [unblockState_apply, φ]
    have hre : (star v ⬝ᵥ verifierAcceptMatrix V hw x *ᵥ v).re =
        V.acceptProb x (castQubits (congrFun hw x.length).symm φ) := by
      have h := re_trace_verifierAcceptMatrix_pureState V hw x φ
      rwa [re_trace_mul_pureState, hunb] at h
    have hH : (verifierAcceptMatrix V hw x).IsHermitian := by
      ext u w
      simp only [conjTranspose_apply, verifierAcceptMatrix]
      rw [← (V.isPositive_acceptOp x).isSymmetric _ _, ← starRingEnd_apply, inner_conj_symm]
    have him := isHermitian_im_star_dotProduct_mulVec_eq_zero hH v
    exact Complex.nonneg_iff.mpr ⟨by rw [hre]; exact V.acceptProb_nonneg _ _, him.symm⟩

theorem posSemidef_one_sub_verifierAcceptMatrix (V : UniformVerifierFamily) {m : ℕ → ℕ} {k : ℕ}
    (hw : V.witnessLength = fun n => k * m n) (x : List Bool) :
    (1 - verifierAcceptMatrix V hw x).PosSemidef := by
  have hH : (verifierAcceptMatrix V hw x).IsHermitian :=
    (posSemidef_verifierAcceptMatrix V hw x).isHermitian
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one.sub hH, fun v => ?_⟩
  let φ : Qubits (k * m x.length) := WithLp.toLp 2 fun z => v (BitString.block z)
  have hunb : unblockState φ = WithLp.toLp 2 v := by
    ext u; simp [unblockState_apply, φ]
  have hre_M : (star v ⬝ᵥ verifierAcceptMatrix V hw x *ᵥ v).re =
      V.acceptProb x (castQubits (congrFun hw x.length).symm φ) := by
    have h := re_trace_verifierAcceptMatrix_pureState V hw x φ
    rwa [re_trace_mul_pureState, hunb] at h
  have hdot1 : star v ⬝ᵥ (1 : Matrix _ _ ℂ) *ᵥ v = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.one_mulVec, ← norm_unblockState φ, hunb, EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    refine sum_congr rfl fun u _ => ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  have hre : (star v ⬝ᵥ (1 - verifierAcceptMatrix V hw x) *ᵥ v).re =
      ‖φ‖ ^ 2 - V.acceptProb x (castQubits (congrFun hw x.length).symm φ) := by
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, hdot1, Complex.ofReal_re, hre_M]
  have hHsub : (1 - verifierAcceptMatrix V hw x).IsHermitian := Matrix.isHermitian_one.sub hH
  have him := isHermitian_im_star_dotProduct_mulVec_eq_zero hHsub v
  have hle : V.acceptProb x (castQubits (congrFun hw x.length).symm φ) ≤ ‖φ‖ ^ 2 := by
    have h := V.acceptProb_le x (castQubits (congrFun hw x.length).symm φ)
    rwa [norm_castQubits] at h
  exact Complex.nonneg_iff.mpr ⟨by rw [hre]; linarith, him.symm⟩

/-- A `k`-Merlin quantum verifier for a promise problem `Q` with `m`-qubit messages per Merlin,
soundness `σ`, and completeness `c` (Section 7, `QMA_m(k)_{σ,c}`). -/
@[expose] def IsQMAkVerifier {α : Type} (enc : α ↪ List Bool)
    (m : ℕ → ℕ) (k : ℕ) (σ c : ℕ → ℝ) (V : UniformVerifierFamily)
    (Q : PromiseProblem α) : Prop :=
  ∃ hw : V.witnessLength = fun n => k * m n,
    ∀ a,
      (a ∈ Q.yes →
        ∃ v : Fin k → Qubits (m (enc a).length),
          (∀ i, ‖v i‖ = 1) ∧
          c (enc a).length ≤
            V.acceptProb (enc a) (castQubits (congrFun hw (enc a).length).symm (merlinProdState v)))
      ∧
      (a ∈ Q.no →
        ∀ v : Fin k → Qubits (m (enc a).length),
          (∀ i, ‖v i‖ = 1) →
          V.acceptProb (enc a) (castQubits (congrFun hw (enc a).length).symm (merlinProdState v)) ≤
            σ (enc a).length)

/-- The `k`-Merlin quantum complexity class **`QMA_m(k)_{σ,c}`** (Section 7,
`eq:hm-improved-inclusion`): promise problems decided by a polynomial-time uniform verifier family
receiving `k` unentangled `m(n)`-qubit messages with soundness `σ(n)` and completeness `c(n)`. -/
@[expose] def PromiseQMAk {α : Type} (m : ℕ → ℕ) (k : ℕ) (σ c : ℕ → ℝ) (enc : α ↪ List Bool) :
    Set (PromiseProblem α) :=
  { Q | ∃ V : UniformVerifierFamily, IsQMAkVerifier enc m k σ c V Q }

/-! ### General Hadamard layer and controlled-SWAP primitives -/

/-- General action of `hadamardCodes o p` on an arbitrary computational basis state `|X⟩`:
each bit `i` picks up the phase `(-1)^{X_{o+i} s_i}`. -/
theorem eval_hadamardCodes_ket_any {N o p : ℕ} (h : o + p ≤ N) (X : Fin N → Bool) :
    Circuit.eval (Circuit.ofCodes N (hadamardCodes o p)) (ket X) =
      ∑ s : Fin p → Bool,
        ((∏ i : Fin p, if X (blockEmb o h i) && s i then (-1 : ℂ) else 1) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p) • ket (glue (blockEmb o h) s X) := by
  induction p with
  | zero =>
    have hg (s : Fin 0 → Bool) : glue (blockEmb o h) s X = X := by
      funext i
      rw [glue_blockEmb_apply]
      exact dite_eq_right_iff.mpr fun h' => by omega
    simp [hadamardCodes, hg]
  | succ p ih =>
    have h' : o + p ≤ N := by omega
    have ht : o + p < N := by omega
    rw [hadamardCodes, List.range_succ, List.map_append, Circuit.ofCodes_append,
      Circuit.eval_append]
    rw [show (List.range p).map (fun j => ((true, o + j, []) : GateCode)) = hadamardCodes o p
      from rfl, ih h']
    obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? N (true, o + p, []) = some g :=
      Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨ht, rfl⟩)
    have hC : Circuit.ofCodes N [(true, o + p, [])] = [g] := by simp [Circuit.ofCodes, hg]
    simp only [List.map_cons, List.map_nil, hC, map_sum, map_smul, Circuit.eval_cons,
      Circuit.eval_nil, GateCode.eval_toPlacedGate_hadamard_ket hg ht]
    have hlast (r : Fin p → Bool) :
        glue (blockEmb o h') r X ⟨o + p, ht⟩ = X (blockEmb o h (Fin.last p)) := by
      rw [glue_blockEmb_apply, dite_eq_right (by simp)]
      congr 1
      exact Fin.ext (by simp; omega)
    have hupd (r : Fin p → Bool) (c : Bool) :
        Function.update (glue (blockEmb o h') r X) ⟨o + p, ht⟩ c =
          glue (blockEmb o h) (Fin.snoc r c) X := by
      funext i
      by_cases hi : (i : ℕ) = o + p
      · rw [show i = ⟨o + p, ht⟩ from Fin.ext hi, Function.update_self, glue_blockEmb_apply,
          dite_eq_left (by simp)]
        simp [Fin.snoc]
      · rw [Function.update_of_ne (fun hne => hi (congrArg Fin.val hne)), glue_blockEmb_apply,
          glue_blockEmb_apply]
        by_cases hi' : o ≤ (i : ℕ) ∧ (i : ℕ) < o + p
        · rw [dite_eq_left hi', dite_eq_left ⟨hi'.1, by omega⟩]
          rw [show (⟨i - o, by omega⟩ : Fin (p + 1)) = Fin.castSucc ⟨i - o, by omega⟩ from rfl,
            Fin.snoc_castSucc]
        · rw [dite_eq_right hi', dite_eq_right (by omega)]
    simp only [hlast, hupd, smul_sum, smul_smul]
    rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun r _ => ?_
    congr 1
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last]
    have hcast :
        (∏ i : Fin p, if X (blockEmb o h i.castSucc) && r i then (-1 : ℂ) else 1) =
          ∏ i : Fin p, if X (blockEmb o h' i) && r i then (-1 : ℂ) else 1 := by
      refine prod_congr rfl fun i _ => ?_
      rfl
    rw [hcast, pow_succ]
    ring

theorem sum_hadamard_phase {p : ℕ} (s : Fin p → Bool) :
    ∑ r : Fin p → Bool, (∏ i : Fin p, if r i && s i then (-1 : ℂ) else 1) =
      if s = fun _ => false then (2 : ℂ) ^ p else 0 := by
  rw [← Fintype.prod_sum fun (i : Fin p) (b : Bool) => if b && s i then (-1 : ℂ) else 1]
  by_cases hs : s = fun _ => false
  · subst hs
    simp
  · rw [ite_eq_right hs]
    have hex : ∃ i : Fin p, s i = true := by
      by_contra h
      push Not at h
      exact hs (funext fun i => Bool.eq_false_iff.mpr (h i))
    obtain ⟨i₀, hi₀⟩ := hex
    refine prod_eq_zero (mem_univ i₀) ?_
    simp [hi₀]

/-- Three classical gates (CNOT, Toffoli, CNOT) implementing controlled-SWAP of wires `a` and `b`
controlled on `ctrl`. -/
@[expose] def cswapWireCodes (ctrl a b : ℕ) : List GateCode :=
  [(false, b, [a]), (false, a, [ctrl, b]), (false, b, [a])]

theorem isClassical_cswapWireCodes {N ctrl a b : ℕ}
    (hca : ctrl ≠ a) (hcb : ctrl ≠ b) (hab : a ≠ b)
    (hctrl : ctrl < N) (ha : a < N) (hb : b < N) :
    GateCode.IsClassical N (cswapWireCodes ctrl a b) := by
  intro g hg
  simp only [cswapWireCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ⟨rfl, by simp [GateCode.WellFormed, hab.symm, ha, hb]⟩
  · exact ⟨rfl, by simp [GateCode.WellFormed, hca.symm, hab, hcb, hctrl, ha, hb]⟩
  · exact ⟨rfl, by simp [GateCode.WellFormed, hab.symm, ha, hb]⟩

theorem readBit_classicalRun_cswapWireCodes_a {N ctrl a b : ℕ}
    (hcb : ctrl ≠ b) (hab : a ≠ b)
    (ha : a < N) (hb : b < N) (X : Fin N → Bool) :
    readBit (GateCode.classicalRun (cswapWireCodes ctrl a b) X) a =
      if readBit X ctrl then readBit X b else readBit X a := by
  simp only [cswapWireCodes, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
    GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
    List.all_cons, List.all_nil, Bool.and_true, ha, hb, and_true, hcb, hab,
    decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.xor_false]
  cases readBit X ctrl <;> cases readBit X a <;> cases readBit X b <;> rfl

theorem readBit_classicalRun_cswapWireCodes_b {N ctrl a b : ℕ}
    (hcb : ctrl ≠ b) (hab : a ≠ b)
    (ha : a < N) (hb : b < N) (X : Fin N → Bool) :
    readBit (GateCode.classicalRun (cswapWireCodes ctrl a b) X) b =
      if readBit X ctrl then readBit X a else readBit X b := by
  simp only [cswapWireCodes, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
    GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
    List.all_cons, List.all_nil, Bool.and_true, ha, hb, and_true, hcb, hab, hab.symm,
    decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.xor_false]
  cases readBit X ctrl <;> cases readBit X a <;> cases readBit X b <;> rfl

theorem readBit_classicalRun_cswapWireCodes_of_ne {N ctrl a b q : ℕ}
    (hqa : q ≠ a) (hqb : q ≠ b) (X : Fin N → Bool) :
    readBit (GateCode.classicalRun (cswapWireCodes ctrl a b) X) q = readBit X q := by
  refine GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_) X
  simp only [cswapWireCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp [hqa.symm, hqb.symm]

theorem readBit_classicalRun_swapWireCodes_right {left right width : ℕ}
    (hne : left ≠ right) (hleft : left < width) (hright : right < width)
    (x : Fin width → Bool) :
    readBit (GateCode.classicalRun (GateCode.swapWireCodes left right) x) right =
      readBit x left := by
  simp only [GateCode.swapWireCodes, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
    GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
    List.all_cons, List.all_nil, Bool.and_true, hleft, hright, and_true, hne.symm,
    decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.xor_false]
  cases readBit x left <;> cases readBit x right <;> rfl

/-! ### Harrow–Montanaro simulator circuit layout and gate codes -/

/-- Total register width of the Harrow–Montanaro two-Merlin simulator circuit. -/
def hmWidth (n p k W : ℕ) : ℕ :=
  n + 2 * (k * p) + W + 2 * k + 8

/-- Register-width lower bound used for wire index bounds across simulator stages. -/
theorem hmWidth_ge (n p k W : ℕ) :
    n + 2 * (k * p) + W + 2 * k + 8 ≤ hmWidth n p k W :=
  le_rfl

/-- Stage 2: controlled on `!coin && q_j`, swap block `j` of Merlin 1 and Merlin 2. -/
def hmBlockCSwapStep (n p k B j : ℕ) : List GateCode :=
  [(false, B, []), (false, B + 2, [B, B + 7 + j]), (false, B, [])] ++
  ((List.range p).flatMap fun t =>
    cswapWireCodes (B + 2) (n + j * p + t) (n + k * p + j * p + t)) ++
  [(false, B, []), (false, B + 2, [B, B + 7 + j]), (false, B, [])]

/-- Stage 2: controlled block-wise SWAP across all `k` blocks, conditioned on `!coin && q_j`. -/
def hmBlockCSwapCodes (n p k B : ℕ) : List GateCode :=
  (List.range k).flatMap (hmBlockCSwapStep n p k B)

/-- Stage 4: copy input `x` to `O`, compute `sel := coin && coin2`, swap `M₁ ↔ M₂` on `sel`,
and swap `M₁` into `O + n`. -/
def hmRouteCodes (n M O B : ℕ) : List GateCode :=
  ((List.range n).map fun i => (false, O + i, [i])) ++
  [(false, B + 3, [B, B + 1])] ++
  ((List.range M).flatMap fun t => cswapWireCodes (B + 3) (n + t) (n + M + t)) ++
  ((List.range M).flatMap fun t => GateCode.swapWireCodes (n + t) (O + n + t))

/-- Stage 6: compute `acc_k = ∀ j < k, q_j = false`, `b0 = !coin && acc_k`, `b1 = coin && O`,
`ans = b0 ^^ b1`, and swap `ans` to qubit `0`. -/
def hmFinalCoreCodes (k O B : ℕ) : List GateCode :=
  [(false, B + 7 + k, [])] ++
  ((List.range k).flatMap fun j =>
    [(false, B + 7 + j, []),
     (false, B + 7 + k + j + 1, [B + 7 + k + j, B + 7 + j]),
     (false, B + 7 + j, [])]) ++
  [(false, B, []),
   (false, B + 4, [B, B + 7 + 2 * k]),
   (false, B, []),
   (false, B + 5, [B, O]),
   (false, B + 6, [B + 4]),
   (false, B + 6, [B + 5])]

/-- Stage 6 complete gate list: compute the multiplexed acceptance bit and swap it to qubit `0`. -/
def hmFinalCodes (k O B : ℕ) : List GateCode :=
  hmFinalCoreCodes k O B ++ GateCode.swapCodes (B + 6)

/-- Complete gate list of the Harrow–Montanaro two-Merlin simulator circuit. -/
def hmCodes (n p k W : ℕ) (gs : List GateCode) : List GateCode :=
  let O := n + 2 * (k * p)
  let B := O + W
  hadamardCodes B 2 ++
  hadamardCodes (B + 7) k ++
  hmBlockCSwapCodes n p k B ++
  hadamardCodes (B + 7) k ++
  hmRouteCodes n (k * p) O B ++
  gs.map (GateCode.shift O) ++
  hmFinalCodes k O B

theorem classicalRun_hmBlockCSwapStep {N : ℕ} (n p k B j : ℕ) (x : Fin N → Bool) :
    GateCode.classicalRun (hmBlockCSwapStep n p k B j) x =
      GateCode.classicalRun
        [(false, B, []), (false, B + 2, [B, B + 7 + j]), (false, B, [])]
        (GateCode.classicalRun
          ((List.range p).flatMap fun t =>
            cswapWireCodes (B + 2) (n + j * p + t) (n + k * p + j * p + t))
          (GateCode.classicalRun
            [(false, B, []), (false, B + 2, [B, B + 7 + j]), (false, B, [])] x)) := by
  unfold hmBlockCSwapStep
  rw [GateCode.classicalRun_append, GateCode.classicalRun_append]

theorem classicalRun_hmBlockCSwapCodes_eq_flatMap {N : ℕ} (n p k B : ℕ) (x : Fin N → Bool) :
    GateCode.classicalRun (hmBlockCSwapCodes n p k B) x =
      GateCode.classicalRun ((List.range k).flatMap (hmBlockCSwapStep n p k B)) x := by
  rfl

theorem classicalRun_hmRouteCodes_split {N : ℕ} (n M O B : ℕ) (x : Fin N → Bool) :
    GateCode.classicalRun (hmRouteCodes n M O B) x =
      GateCode.classicalRun
        ((List.range M).flatMap fun t => GateCode.swapWireCodes (n + t) (O + n + t))
        (GateCode.classicalRun
          ((List.range M).flatMap fun t => cswapWireCodes (B + 3) (n + t) (n + M + t))
          (GateCode.classicalRun [(false, B + 3, [B, B + 1])]
            (GateCode.classicalRun ((List.range n).map fun i => (false, O + i, [i])) x))) := by
  unfold hmRouteCodes
  rw [GateCode.classicalRun_append, GateCode.classicalRun_append, GateCode.classicalRun_append]

theorem classicalRun_hmFinalCoreCodes_split {N : ℕ} (k O B : ℕ) (x : Fin N → Bool) :
    GateCode.classicalRun (hmFinalCoreCodes k O B) x =
      GateCode.classicalRun
        [(false, B, []),
         (false, B + 4, [B, B + 7 + 2 * k]),
         (false, B, []),
         (false, B + 5, [B, O]),
         (false, B + 6, [B + 4]),
         (false, B + 6, [B + 5])]
        (GateCode.classicalRun
          ((List.range k).flatMap fun j =>
            [(false, B + 7 + j, []),
             (false, B + 7 + k + j + 1, [B + 7 + k + j, B + 7 + j]),
             (false, B + 7 + j, [])])
          (GateCode.classicalRun [(false, B + 7 + k, [])] x)) := by
  unfold hmFinalCoreCodes
  rw [GateCode.classicalRun_append, GateCode.classicalRun_append]

theorem classicalRun_hmFinalCodes_split {N : ℕ} (k O B : ℕ) (x : Fin N → Bool) :
    GateCode.classicalRun (hmFinalCodes k O B) x =
      GateCode.classicalRun (GateCode.swapCodes (B + 6))
        (GateCode.classicalRun (hmFinalCoreCodes k O B) x) := by
  unfold hmFinalCodes
  rw [GateCode.classicalRun_append]

theorem hmCodes_split_final (n p k W : ℕ) (gs : List GateCode) :
    let O := n + 2 * (k * p)
    let B := O + W
    hmCodes n p k W gs =
      (hadamardCodes B 2 ++ hadamardCodes (B + 7) k ++ hmBlockCSwapCodes n p k B ++
        hadamardCodes (B + 7) k ++ hmRouteCodes n (k * p) O B ++ gs.map (GateCode.shift O)) ++
        hmFinalCodes k O B := by
  rfl

/-! ### Well-formedness and classicality of simulator stages -/

theorem isClassical_hmBlockCSwapCodes {n p k W : ℕ} (hW : n + k * p ≤ W) :
    GateCode.IsClassical (hmWidth n p k W)
      (hmBlockCSwapCodes n p k (n + 2 * (k * p) + W)) := by
  let B := n + 2 * (k * p) + W
  have hB_lt : B + 2 * k + 8 = hmWidth n p k W := rfl
  refine GateCode.IsClassical.flatMap fun j hj => ?_
  have hj' : j < k := List.mem_range.mp hj
  unfold hmBlockCSwapStep
  refine GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr ⟨?_, ?_⟩, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  · refine GateCode.IsClassical.flatMap fun t ht => ?_
    have ht' : t < p := List.mem_range.mp ht
    have hjp : j * p + t < k * p := by
      have hmul : j * p + p ≤ k * p := by
        calc
          j * p + p = (j + 1) * p := by ring
          _ ≤ k * p := Nat.mul_le_mul_right p hj'
      omega
    exact isClassical_cswapWireCodes (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩

theorem isClassical_hmRouteCodes {n p k W : ℕ} (hW : n + k * p ≤ W) :
    GateCode.IsClassical (hmWidth n p k W)
      (hmRouteCodes n (k * p) (n + 2 * (k * p)) (n + 2 * (k * p) + W)) := by
  let M := k * p
  let O := n + 2 * M
  let B := O + W
  unfold hmRouteCodes hmWidth
  refine GateCode.IsClassical.append.mpr
    ⟨GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' : i < n := List.mem_range.mp hi
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  · refine GateCode.IsClassical.flatMap fun t ht => ?_
    have ht' : t < M := List.mem_range.mp ht
    exact isClassical_cswapWireCodes (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  · refine GateCode.IsClassical.flatMap fun t ht => ?_
    have ht' : t < M := List.mem_range.mp ht
    exact GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega)

theorem isClassical_hmFinalCoreCodes {n p k W : ℕ} (hW0 : 0 < W) :
    GateCode.IsClassical (hmWidth n p k W)
      (hmFinalCoreCodes k (n + 2 * (k * p)) (n + 2 * (k * p) + W)) := by
  unfold hmFinalCoreCodes hmWidth
  refine GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr ⟨?_, ?_⟩, ?_⟩
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  · refine GateCode.IsClassical.flatMap fun j hj => ?_
    have hj' : j < k := List.mem_range.mp hj
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩

theorem isClassical_hmFinalCodes {n p k W : ℕ} (hW0 : 0 < W) :
    GateCode.IsClassical (hmWidth n p k W)
      (hmFinalCodes k (n + 2 * (k * p)) (n + 2 * (k * p) + W)) := by
  refine GateCode.IsClassical.append.mpr ⟨isClassical_hmFinalCoreCodes hW0, ?_⟩
  exact GateCode.isClassical_swapCodes (by omega) (by unfold hmWidth; omega)

theorem wellFormed_hmCodes {n p k W : ℕ} (hW : n + k * p ≤ W) (hW0 : 0 < W)
    {gs : List GateCode} (hgs : ∀ g ∈ gs, g.WellFormed W) :
    ∀ g ∈ hmCodes n p k W gs, g.WellFormed (hmWidth n p k W) := by
  intro g hg
  unfold hmCodes at hg
  simp only [List.mem_append] at hg
  rcases hg with (((((hg | hg) | hg) | hg) | hg) | hg) | hg
  · exact wellFormed_hadamardCodes (by unfold hmWidth; omega) g hg
  · exact wellFormed_hadamardCodes (by unfold hmWidth; omega) g hg
  · exact (isClassical_hmBlockCSwapCodes hW g hg).2
  · exact wellFormed_hadamardCodes (by unfold hmWidth; omega) g hg
  · exact (isClassical_hmRouteCodes hW g hg).2
  · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact (hgs g₀ hg₀).shift (by unfold hmWidth; omega)
  · exact (isClassical_hmFinalCodes hW0 g hg).2

/-! ### Polynomial-time computability of the simulator family -/

private theorem countP_range_mul_le (k N : ℕ) (hk : 1 ≤ k) :
    (List.range N).countP (fun i => decide (k * (i + 1) ≤ N)) = N / k := by
  have hiff (i : ℕ) : decide (k * (i + 1) ≤ N) = decide (i < N / k) := by
    rw [decide_eq_decide]
    have h1 : k * (i + 1) ≤ N ↔ i + 1 ≤ N / k := by
      rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    omega
  simp_rw [hiff]
  have hcount (m q : ℕ) : (List.range m).countP (fun i => decide (i < q)) = min m q := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.countP_append, ih, List.countP_singleton]
      by_cases hm : m < q <;> simp [hm] <;> omega
  rw [hcount, Nat.min_eq_right (Nat.div_le_self N k)]

private theorem computableInPolyTime_div_const {f : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime (fun n => f n / k) encUnary encUnary := by
  have h : ComputableInPolyTime
      (fun n => (List.range (f n)).countP (fun i => decide (k * (i + 1) ≤ f n)))
      encUnary encUnary := by
    refine ComputableInPolyTime.countPWithInput (by fun_prop) ?_
    have : ComputableInPolyTime (fun p : ℕ × ℕ => decide (k * (p.2 + 1) ≤ f p.1))
        (encPair encUnary encUnary) encBool := by
      have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => k * (p.2 + 1))
          (encPair encUnary encUnary) encUnary := by fun_prop
      have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => f p.1)
          (encPair encUnary encUnary) encUnary := by fun_prop
      exact ComputableInPolyTime.unary_le' h1 h2
    exact this
  exact h.of_enc_eq fun n => congrArg encUnary (countP_range_mul_le k (f n) hk).symm

private theorem computableInPolyTime_cswapWireCodes {γ : Type} {enc : γ ↪ List Bool}
    {ctrl a b : γ → ℕ}
    (hctrl : ComputableInPolyTime ctrl enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun c => cswapWireCodes (ctrl c) (a c) (b c))
      enc (encList encGateCode) := by
  unfold cswapWireCodes
  fun_prop

private theorem computableInPolyTime_swapWireCodes {γ : Type} {enc : γ ↪ List Bool}
    {a b : γ → ℕ}
    (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun c => GateCode.swapWireCodes (a c) (b c))
      enc (encList encGateCode) := by
  unfold GateCode.swapWireCodes
  fun_prop

private theorem computableInPolyTime_gateCode_shift {γ : Type} {enc : γ ↪ List Bool}
    {o : γ → ℕ} {gs : γ → List GateCode}
    (ho : ComputableInPolyTime o enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encGateCode)) :
    ComputableInPolyTime (fun c => (gs c).map (GateCode.shift (o c)))
      enc (encList encGateCode) := by
  have hshift : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.shift p.1)
      (encPair encUnary encGateCode) encGateCode := by
    unfold GateCode.shift
    have h1 : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.1)
        (encPair encUnary encGateCode) encBool := by fun_prop
    have h2 : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.2.1 + p.1)
        (encPair encUnary encGateCode) encUnary := by fun_prop
    have h3 : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.2.2.map (· + p.1))
        (encPair encUnary encGateCode) (encList encUnary) := by
      refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
      fun_prop
    exact h1.prod (h2.prod h3)
  exact ComputableInPolyTime.mapWith hshift ho hgs

private theorem computableInPolyTime_hmCodes {n p W : ℕ → ℕ} {gs : ℕ → List GateCode} (k : ℕ)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hp : ComputableInPolyTime p encUnary encUnary)
    (hW : ComputableInPolyTime W encUnary encUnary)
    (hgs : ComputableInPolyTime gs encUnary (encList encGateCode)) :
    ComputableInPolyTime (fun x => hmCodes (n x) (p x) k (W x) (gs x))
      encUnary (encList encGateCode) := by
  have hO : ComputableInPolyTime (fun x => n x + 2 * (k * p x)) encUnary encUnary := by fun_prop
  have hB : ComputableInPolyTime (fun x => n x + 2 * (k * p x) + W x)
      encUnary encUnary := by fun_prop
  have hH1 : ComputableInPolyTime (fun x => hadamardCodes (n x + 2 * (k * p x) + W x) 2)
      encUnary (encList encGateCode) :=
    computableInPolyTime_hadamardCodes hB (ComputableInPolyTime.const 2)
  have hH2 : ComputableInPolyTime (fun x => hadamardCodes (n x + 2 * (k * p x) + W x + 7) k)
      encUnary (encList encGateCode) :=
    computableInPolyTime_hadamardCodes (by fun_prop) (ComputableInPolyTime.const k)
  have hCSwapStep : ComputableInPolyTime
      (fun q : ℕ × ℕ => hmBlockCSwapStep (n q.1) (p q.1) k (n q.1 + 2 * (k * p q.1) + W q.1) q.2)
      (encPair encUnary encUnary) (encList encGateCode) := by
    have hprep : ComputableInPolyTime
        (fun q : ℕ × ℕ =>
          [(false, n q.1 + 2 * (k * p q.1) + W q.1, []),
           (false, n q.1 + 2 * (k * p q.1) + W q.1 + 2,
            [n q.1 + 2 * (k * p q.1) + W q.1, n q.1 + 2 * (k * p q.1) + W q.1 + 7 + q.2]),
           (false, n q.1 + 2 * (k * p q.1) + W q.1, [])])
        (encPair encUnary encUnary) (encList encGateCode) := by fun_prop
    have hloop : ComputableInPolyTime
        (fun q : ℕ × ℕ => (List.range (p q.1)).flatMap fun t =>
          cswapWireCodes (n q.1 + 2 * (k * p q.1) + W q.1 + 2)
            (n q.1 + q.2 * p q.1 + t) (n q.1 + k * p q.1 + q.2 * p q.1 + t))
        (encPair encUnary encUnary) (encList encGateCode) := by
      refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
      exact computableInPolyTime_cswapWireCodes (by fun_prop) (by fun_prop) (by fun_prop)
    unfold hmBlockCSwapStep
    exact (ComputableInPolyTime.listAppend encGateCode).comp
      (((ComputableInPolyTime.listAppend encGateCode).comp (hprep.prod hloop)).prod hprep)
  have hCSwap : ComputableInPolyTime
      (fun x => hmBlockCSwapCodes (n x) (p x) k (n x + 2 * (k * p x) + W x))
      encUnary (encList encGateCode) := by
    unfold hmBlockCSwapCodes
    exact ComputableInPolyTime.flatMapWithInput (by fun_prop) hCSwapStep
  have hRoute : ComputableInPolyTime
      (fun x => hmRouteCodes (n x) (k * p x) (n x + 2 * (k * p x)) (n x + 2 * (k * p x) + W x))
      encUnary (encList encGateCode) := by
    have hr1 : ComputableInPolyTime
        (fun x => (List.range (n x)).map fun i => (false, n x + 2 * (k * p x) + i, [i]))
        encUnary (encList encGateCode) := by fun_prop
    have hr2 : ComputableInPolyTime
        (fun x => [(false, n x + 2 * (k * p x) + W x + 3,
          [n x + 2 * (k * p x) + W x, n x + 2 * (k * p x) + W x + 1])])
        encUnary (encList encGateCode) := by fun_prop
    have hr3 : ComputableInPolyTime
        (fun x => (List.range (k * p x)).flatMap fun t =>
          cswapWireCodes (n x + 2 * (k * p x) + W x + 3) (n x + t) (n x + k * p x + t))
        encUnary (encList encGateCode) := by
      refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
      exact computableInPolyTime_cswapWireCodes (by fun_prop) (by fun_prop) (by fun_prop)
    have hr4 : ComputableInPolyTime
        (fun x => (List.range (k * p x)).flatMap fun t =>
          GateCode.swapWireCodes (n x + t) (n x + 2 * (k * p x) + n x + t))
        encUnary (encList encGateCode) := by
      refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
      exact computableInPolyTime_swapWireCodes (by fun_prop) (by fun_prop)
    unfold hmRouteCodes
    have ha := (ComputableInPolyTime.listAppend encGateCode).comp (hr1.prod hr2)
    have hb := (ComputableInPolyTime.listAppend encGateCode).comp (ha.prod hr3)
    exact (ComputableInPolyTime.listAppend encGateCode).comp (hb.prod hr4)
  have hShift : ComputableInPolyTime
      (fun x => (gs x).map (GateCode.shift (n x + 2 * (k * p x))))
      encUnary (encList encGateCode) :=
    computableInPolyTime_gateCode_shift hO hgs
  have hFinal : ComputableInPolyTime
      (fun x => hmFinalCodes k (n x + 2 * (k * p x)) (n x + 2 * (k * p x) + W x))
      encUnary (encList encGateCode) := by
    have hf1 : ComputableInPolyTime
        (fun x => [(false, n x + 2 * (k * p x) + W x + 7 + k, [])])
        encUnary (encList encGateCode) := by fun_prop
    have hf2 : ComputableInPolyTime
        (fun x => (List.range k).flatMap fun j =>
          [(false, n x + 2 * (k * p x) + W x + 7 + j, []),
           (false, n x + 2 * (k * p x) + W x + 7 + k + j + 1,
            [n x + 2 * (k * p x) + W x + 7 + k + j, n x + 2 * (k * p x) + W x + 7 + j]),
           (false, n x + 2 * (k * p x) + W x + 7 + j, [])])
        encUnary (encList encGateCode) := by
      refine ComputableInPolyTime.flatMapWithInput (encA := encUnary) (by fun_prop) ?_
      fun_prop
    have hf3 : ComputableInPolyTime
        (fun x =>
          [(false, n x + 2 * (k * p x) + W x, []),
           (false, n x + 2 * (k * p x) + W x + 4,
            [n x + 2 * (k * p x) + W x, n x + 2 * (k * p x) + W x + 7 + 2 * k]),
           (false, n x + 2 * (k * p x) + W x, []),
           (false, n x + 2 * (k * p x) + W x + 5,
            [n x + 2 * (k * p x) + W x, n x + 2 * (k * p x)]),
           (false, n x + 2 * (k * p x) + W x + 6, [n x + 2 * (k * p x) + W x + 4]),
           (false, n x + 2 * (k * p x) + W x + 6, [n x + 2 * (k * p x) + W x + 5])])
        encUnary (encList encGateCode) := by fun_prop
    have hf4 : ComputableInPolyTime
        (fun x => GateCode.swapCodes (n x + 2 * (k * p x) + W x + 6))
        encUnary (encList encGateCode) := by
      unfold GateCode.swapCodes
      exact computableInPolyTime_swapWireCodes (ComputableInPolyTime.const 0) (by fun_prop)
    unfold hmFinalCodes hmFinalCoreCodes
    have ha := (ComputableInPolyTime.listAppend encGateCode).comp (hf1.prod hf2)
    have hb := (ComputableInPolyTime.listAppend encGateCode).comp (ha.prod hf3)
    exact (ComputableInPolyTime.listAppend encGateCode).comp (hb.prod hf4)
  unfold hmCodes
  have ha := (ComputableInPolyTime.listAppend encGateCode).comp (hH1.prod hH2)
  have hb := (ComputableInPolyTime.listAppend encGateCode).comp (ha.prod hCSwap)
  have hc := (ComputableInPolyTime.listAppend encGateCode).comp (hb.prod hH2)
  have hd := (ComputableInPolyTime.listAppend encGateCode).comp (hc.prod hRoute)
  have he := (ComputableInPolyTime.listAppend encGateCode).comp (hd.prod hShift)
  exact (ComputableInPolyTime.listAppend encGateCode).comp (he.prod hFinal)

/-- **The Harrow–Montanaro two-Merlin uniform verifier family** (`prop:hm-improved-parameter`):
given a `k`-Merlin verifier family `V` with `V.witnessLength n = k * m n`, builds a
polynomial-time uniform verifier family receiving `2 * (k * m n)` witness qubits (two Merlins,
each sending `k` blocks of `m n` qubits) that runs the product test with probability `1 / 2` and
applies `V` to a uniformly chosen Merlin's `k`-block message with probability `1 / 2`. -/
def hmSimulatorFamily (V : UniformVerifierFamily) {m : ℕ → ℕ} {k : ℕ}
    (hw : V.witnessLength = fun n => k * m n) (hk : 1 ≤ k) : UniformVerifierFamily where
  width n := hmWidth n (m n) k (V.width n)
  gates n := hmCodes n (m n) k (V.width n) (V.gates n)
  witnessLength n := 2 * (k * m n)
  computableInPolyTime_width := by
    have hm : ComputableInPolyTime m encUnary encUnary := by
      have hdiv := computableInPolyTime_div_const hk V.computableInPolyTime_witnessLength
      exact hdiv.of_enc_eq fun n => by rw [congrFun hw n, Nat.mul_div_right _ (by omega)]
    have hW := V.computableInPolyTime_width
    unfold hmWidth
    fun_prop
  computableInPolyTime_gates := by
    have hm : ComputableInPolyTime m encUnary encUnary := by
      have hdiv := computableInPolyTime_div_const hk V.computableInPolyTime_witnessLength
      exact hdiv.of_enc_eq fun n => by rw [congrFun hw n, Nat.mul_div_right _ (by omega)]
    exact computableInPolyTime_hmCodes k ComputableInPolyTime.id' hm
      V.computableInPolyTime_width V.computableInPolyTime_gates
  computableInPolyTime_witnessLength := by
    have h := V.computableInPolyTime_witnessLength
    rw [hw] at h
    fun_prop
  le_width n := by unfold hmWidth; omega
  width_pos n := by unfold hmWidth; omega
  wellFormed n := wellFormed_hmCodes (by rw [← congrFun hw n]; exact V.add_witnessLength_le n)
    (V.width_pos n) (V.wellFormed n)
  add_witnessLength_le n := by unfold hmWidth; omega

theorem hmSimulatorFamily_width (V : UniformVerifierFamily) {m : ℕ → ℕ} {k : ℕ}
    (hw : V.witnessLength = fun n => k * m n) (hk : 1 ≤ k) (n : ℕ) :
    (hmSimulatorFamily V hw hk).width n = hmWidth n (m n) k (V.width n) := by rfl

theorem hmSimulatorFamily_gates (V : UniformVerifierFamily) {m : ℕ → ℕ} {k : ℕ}
    (hw : V.witnessLength = fun n => k * m n) (hk : 1 ≤ k) (n : ℕ) :
    (hmSimulatorFamily V hw hk).gates n = hmCodes n (m n) k (V.width n) (V.gates n) := by rfl

theorem hmSimulatorFamily_witnessLength (V : UniformVerifierFamily) {m : ℕ → ℕ} {k : ℕ}
    (hw : V.witnessLength = fun n => k * m n) (hk : 1 ≤ k) :
    (hmSimulatorFamily V hw hk).witnessLength = fun n => 2 * (k * m n) := by rfl

theorem hmSimulatorFamily_acceptProb_eq_measureProb (V : UniformVerifierFamily) {m : ℕ → ℕ}
    {k : ℕ} (hw : V.witnessLength = fun n => k * m n) (hk : 1 ≤ k) (x : List Bool)
    (Ψ : Qubits (2 * (k * m x.length)))
    (hfit : x.length + 2 * (k * m x.length) ≤
      hmWidth x.length (m x.length) k (V.width x.length)) :
    (hmSimulatorFamily V hw hk).acceptProb x
      (castQubits (congrFun (hmSimulatorFamily_witnessLength V hw hk) x.length).symm Ψ) =
    measureProb
      (Circuit.eval
        (Circuit.ofCodes (hmWidth x.length (m x.length) k (V.width x.length))
          (hmCodes x.length (m x.length) k (V.width x.length) (V.gates x.length)))
        (embedState (blockEmb x.length hfit)
          (inputState (hmWidth x.length (m x.length) k (V.width x.length)) x) Ψ))
      (accepting (hmWidth x.length (m x.length) k (V.width x.length))) := by
  change measureProb
    (Circuit.eval
      (Circuit.ofCodes (hmWidth x.length (m x.length) k (V.width x.length))
        (hmCodes x.length (m x.length) k (V.width x.length) (V.gates x.length)))
      (embedState (blockEmb x.length hfit)
        (inputState (hmWidth x.length (m x.length) k (V.width x.length)) x)
        (castQubits (rfl : 2 * (k * m x.length) = 2 * (k * m x.length)) Ψ)))
    (accepting (hmWidth x.length (m x.length) k (V.width x.length))) = _
  rw [castQubits_rfl]


end Papers.arxiv_2607_21477

end
