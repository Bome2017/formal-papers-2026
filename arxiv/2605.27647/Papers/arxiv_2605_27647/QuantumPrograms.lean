module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Eli Goldin, "A Note on
   Boosting Uncloneable Encryption in Microcrypt", arXiv:2605.27647,
   https://arxiv.org/abs/2605.27647. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Papers.arxiv_2605_27647.QuantumChannels
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gate-Level Quantum Programs (`QProg`), Concrete Circuits, and Averaging Helpers

Concrete gate-level quantum programs `QProg m n` acting on qubit registers `Fin m → Bool` and
`Fin n → Bool`, built from elementary `≤ 3`-qubit gates (`Cslib.Quantum.PlacedGate`), wire
reindexing, `|0⟩`-ancilla preparation, partial trace, computational-basis dephasing, sequential
composition, and parallel tensor product.

## Main definitions

* `QProg`: concrete quantum circuits with ancillas, traces, wire permutations, and dephasing,
  equipped with `QProg.cost` and CPTP semantics `QProg.eval`.
* `joinState`, `appendBits`, `bitEquiv`: register-level state and bitstring combinators.
* `classicalOracleStep`: CPTP semantics of measuring a classical query register and preparing an
  oracle-chosen quantum reply alongside the untouched adversary state.
* `ElemGate`, `GateList`: concrete universal gate-list circuits over
  `{I, X, H, T, T†, CNOT, Toffoli}` with unitary and `QProg` semantics.
* Elementary `QProg` gadgets (`prepareBits`, `prepareMaxMixed`, `copyBits`, `selectBits`,
  `checkAllEq`, `padCost`, `foldTensor`).

## Main results

* `QProg.eval_dephase_comp_onLeft_eq_classicalOracleStep`: exact matrix-level identity showing
  that a dephased `QProg` simulation of a classical-input quantum oracle equals
  `classicalOracleStep`.
* `QProg.eval_padCost`: ancilla-gate padding preserves channel semantics while matching arbitrary
  circuit cost.
* `exists_mem_support_le_abs`: averaging lemma over finite `PMF`s for hybrid reductions.
-/

public section

namespace Papers.arxiv_2605_27647

open Matrix ComplexOrder
open scoped BigOperators Kronecker NNReal ENNReal
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability

/-! ### Averaging and Asymptotic Helpers -/

/-- Averaging over a finite `PMF`: some element in the support achieves at least the absolute
value of the expectation. -/
theorem exists_mem_support_abs_sum_le {α : Type*} [Fintype α]
    (p : PMF α) (f : α → ℝ) :
    ∃ a ∈ p.support, |∑ x : α, (p x).toReal * f x| ≤ |f a| := by
  classical
  let s : Finset α := Finset.univ.filter (fun x => x ∈ p.support)
  have hs_ne : s.Nonempty := by
    rcases p.support_nonempty with ⟨a, ha⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  rcases Finset.exists_max_image s (fun x => |f x|) hs_ne with ⟨a, ha_s, ha_max⟩
  have ha_supp : a ∈ p.support := (Finset.mem_filter.mp ha_s).2
  refine ⟨a, ha_supp, ?_⟩
  calc |∑ x : α, (p x).toReal * f x|
      ≤ ∑ x : α, |(p x).toReal * f x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : α, (p x).toReal * |f x| := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ x : α, (p x).toReal * |f a| := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : x ∈ p.support
        · exact mul_le_mul_of_nonneg_left
            (ha_max x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)) ENNReal.toReal_nonneg
        · have hp0 : p x = 0 := by simpa [PMF.mem_support_iff] using hx
          simp [hp0]
    _ = (∑ x : α, (p x).toReal) * |f a| := (Finset.sum_mul _ _ _).symm
    _ = |f a| := by rw [sum_pmf_toReal, one_mul]

/-- Converting a real absolute-value bound into a `Negligible` bound on `Real.toNNReal`. -/
theorem negligible_toNNReal_of_le {f : ℕ → ℝ} {ε : ℕ → ℝ≥0}
    (hε : Negligible ε) (hle : ∀ n, |f n| ≤ (ε n : ℝ)) :
    Negligible (fun n => Real.toNNReal |f n|) := by
  refine negligible_of_le hε fun n => ?_
  exact Real.toNNReal_le_iff_le_coe.mpr (hle n)

/-- Product of a `PolynomiallyBounded` natural factor and a `Negligible` sequence. -/
theorem negligible_poly_mul {p : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    (hp : PolynomiallyBounded p) (hε : Negligible ε) :
    Negligible (fun n => (p n : ℝ≥0) * ε n) :=
  hε.polynomiallyBounded_mul hp

/-! ### Bitstring Register Combinators -/

/-- Alias for `QuantumCircuit.splitBitsEquiv`. -/
abbrev splitBitsEquiv (a b : ℕ) : (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) :=
  QuantumCircuit.splitBitsEquiv a b

/-- Left-component evaluation of `splitBitsEquiv`. -/
theorem splitBitsEquiv_fst (a b : ℕ) (x : Fin (a + b) → Bool) (i : Fin a) :
    (splitBitsEquiv a b x).1 i = x (Fin.castAdd b i) :=
  QuantumCircuit.splitBitsEquiv_fst a b x i

/-- Right-component evaluation of `splitBitsEquiv`. -/
theorem splitBitsEquiv_snd (a b : ℕ) (x : Fin (a + b) → Bool) (j : Fin b) :
    (splitBitsEquiv a b x).2 j = x (Fin.natAdd a j) :=
  QuantumCircuit.splitBitsEquiv_snd a b x j

/-- Concatenate two bitstrings `x : Fin m → Bool` and `y : Fin n → Bool` into
`Fin (m + n) → Bool`. -/
def appendBits {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) : Fin (m + n) → Bool :=
  (splitBitsEquiv m n).symm (x, y)

theorem splitBitsEquiv_symm_apply {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) :
    (splitBitsEquiv m n).symm (x, y) = appendBits x y := by
  rfl

@[simp]
theorem splitBitsEquiv_appendBits {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) :
    splitBitsEquiv m n (appendBits x y) = (x, y) := by
  simp [appendBits]

@[simp]
theorem appendBits_fst {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) (i : Fin m) :
    appendBits x y (Fin.castAdd n i) = x i := by
  have h := congrFun (congrArg Prod.fst (splitBitsEquiv_appendBits x y)) i
  simpa only [splitBitsEquiv, QuantumCircuit.splitBitsEquiv_fst] using h

@[simp]
theorem appendBits_snd {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) (j : Fin n) :
    appendBits x y (Fin.natAdd m j) = y j := by
  have h := congrFun (congrArg Prod.snd (splitBitsEquiv_appendBits x y)) j
  simpa only [splitBitsEquiv, QuantumCircuit.splitBitsEquiv_snd] using h

/-- Pointwise evaluation of `appendBits x y` at any index `k : Fin (m + n)`. -/
theorem appendBits_apply {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) (k : Fin (m + n)) :
    appendBits x y k = if h : k.val < m then x ⟨k.val, h⟩ else y ⟨k.val - m, by omega⟩ := by
  by_cases h : k.val < m
  · have hk : k = Fin.castAdd n ⟨k.val, h⟩ := Fin.ext rfl
    rw [hk, appendBits_fst]
    simp [h]
  · have hk : k = Fin.natAdd m ⟨k.val - m, by omega⟩ := Fin.ext (by simp; omega)
    rw [hk, appendBits_snd]
    simp

/-- Equivalence `(Fin m → Bool) ≃ (Fin n → Bool)` induced by a wire bijection `Fin m ≃ Fin n`. -/
def bitEquiv {m n : ℕ} (e : Fin m ≃ Fin n) : (Fin m → Bool) ≃ (Fin n → Bool) where
  toFun x j := x (e.symm j)
  invFun y i := y (e i)
  left_inv x := funext fun i => by simp
  right_inv y := funext fun j => by simp

@[simp]
theorem bitEquiv_apply {m n : ℕ} (e : Fin m ≃ Fin n) (x : Fin m → Bool) (j : Fin n) :
    bitEquiv e x j = x (e.symm j) := by
  rfl

@[simp]
theorem bitEquiv_symm_apply {m n : ℕ} (e : Fin m ≃ Fin n) (y : Fin n → Bool) (i : Fin m) :
    (bitEquiv e).symm y i = y (e i) := by
  rfl

theorem bitEquiv_finCongr_refl (m : ℕ) :
    bitEquiv (finCongr (rfl : m = m)) = Equiv.refl (Fin m → Bool) := by
  ext x i
  simp [bitEquiv_apply]

/-- Product state `ρ ⊗ σ` reindexed directly onto `Fin (m + n) → Bool`. -/
noncomputable def joinState {m n : ℕ} (ρ : QubitState m) (σ : QubitState n) :
    QubitState (m + n) :=
  reindexState (splitBitsEquiv m n).symm (tensorState ρ σ)

theorem joinState_mat {m n : ℕ} (ρ : QubitState m) (σ : QubitState n) :
    (joinState ρ σ).mat =
      (ρ.mat ⊗ₖ σ.mat).submatrix (splitBitsEquiv m n) (splitBitsEquiv m n) := by
  simp [joinState]

@[simp]
theorem joinState_basisState {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) :
    joinState (basisState x) (basisState y) = basisState (appendBits x y) := by
  apply DensityState.ext
  ext a b
  simp only [joinState_mat, submatrix_apply, kroneckerMap_apply, basisState_mat_apply, appendBits]
  have ha : splitBitsEquiv m n a = (x, y) ↔ a = (splitBitsEquiv m n).symm (x, y) :=
    (splitBitsEquiv m n).eq_symm_apply.symm
  have hb : splitBitsEquiv m n b = (x, y) ↔ b = (splitBitsEquiv m n).symm (x, y) :=
    (splitBitsEquiv m n).eq_symm_apply.symm
  by_cases h1 : a = (splitBitsEquiv m n).symm (x, y) <;>
    by_cases h2 : b = (splitBitsEquiv m n).symm (x, y)
  · subst h1; subst h2; simp
  · subst h1
    have hne : splitBitsEquiv m n b ≠ (x, y) := fun h => h2 (hb.mp h)
    have hdisj : (splitBitsEquiv m n b).1 ≠ x ∨ (splitBitsEquiv m n b).2 ≠ y := by
      by_contra hall; push Not at hall; exact hne (Prod.ext hall.1 hall.2)
    rcases hdisj with h | h <;> simp [h, h2]
  · subst h2
    have hne : splitBitsEquiv m n a ≠ (x, y) := fun h => h1 (ha.mp h)
    have hdisj : (splitBitsEquiv m n a).1 ≠ x ∨ (splitBitsEquiv m n a).2 ≠ y := by
      by_contra hall; push Not at hall; exact hne (Prod.ext hall.1 hall.2)
    rcases hdisj with h | h <;> simp [h, h1]
  · have hne : splitBitsEquiv m n a ≠ (x, y) := fun h => h1 (ha.mp h)
    have hdisj : (splitBitsEquiv m n a).1 ≠ x ∨ (splitBitsEquiv m n a).2 ≠ y := by
      by_contra hall; push Not at hall; exact hne (Prod.ext hall.1 hall.2)
    rcases hdisj with h | h <;> simp [h, h1, h2]

/-- Convexity of trace distance on `mixState`. -/
theorem dist_mixState_le {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (p : PMF α) (f g : α → DensityState ι) :
    (mixState p f).dist (mixState p g) ≤ ∑ a : α, (p a).toReal * (f a).dist (g a) := by
  have hdiff : (mixState p f).mat - (mixState p g).mat =
      ∑ a : α, ((p a).toReal : ℂ) • ((f a).mat - (g a).mat) := by
    rw [mixState_mat, mixState_mat, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ext i j
    simp [Complex.real_smul, mul_sub]
  rw [DensityState.dist_eq, traceDistance, hdiff]
  have htri : (∑ a : α, ((p a).toReal : ℂ) • ((f a).mat - (g a).mat)).traceNorm ≤
      ∑ a : α, (((p a).toReal : ℂ) • ((f a).mat - (g a).mat)).traceNorm := by
    classical
    have hgen : ∀ s : Finset α,
        (∑ a ∈ s, ((p a).toReal : ℂ) • ((f a).mat - (g a).mat)).traceNorm ≤
        ∑ a ∈ s, (((p a).toReal : ℂ) • ((f a).mat - (g a).mat)).traceNorm := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [Matrix.traceNorm_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (Matrix.traceNorm_add_le _ _).trans (add_le_add le_rfl ih)
    exact hgen Finset.univ
  have hsmul : ∀ a : α,
      (((p a).toReal : ℂ) • ((f a).mat - (g a).mat)).traceNorm =
      (p a).toReal * ((f a).mat - (g a).mat).traceNorm := by
    intro a
    rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  calc (∑ a : α, ((p a).toReal : ℂ) • ((f a).mat - (g a).mat)).traceNorm / 2
      ≤ (∑ a : α, (((p a).toReal : ℂ) • ((f a).mat - (g a).mat)).traceNorm) / 2 := by
        linarith
    _ = ∑ a : α, (p a).toReal * (((f a).mat - (g a).mat).traceNorm / 2) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => by rw [hsmul a]; ring
    _ = ∑ a : α, (p a).toReal * (f a).dist (g a) := by
        refine Finset.sum_congr rfl fun a _ => by rw [DensityState.dist_eq, traceDistance]

/-- Uniform bound on `dist (mixState p f) (mixState p g)` when every branch is within `ε`. -/
theorem dist_mixState_le_const {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (p : PMF α) (f g : α → DensityState ι) {ε : ℝ}
    (hε : ∀ a ∈ p.support, (f a).dist (g a) ≤ ε) :
    (mixState p f).dist (mixState p g) ≤ ε := by
  have h1 := dist_mixState_le p f g
  have h2 : ∑ a : α, (p a).toReal * (f a).dist (g a) ≤ ∑ a : α, (p a).toReal * ε := by
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : a ∈ p.support
    · exact mul_le_mul_of_nonneg_left (hε a ha) ENNReal.toReal_nonneg
    · have hp0 : p a = 0 := by simpa [PMF.mem_support_iff] using ha
      simp [hp0]
  calc (mixState p f).dist (mixState p g)
      ≤ ∑ a : α, (p a).toReal * ε := h1.trans h2
    _ = (∑ a : α, (p a).toReal) * ε := (Finset.sum_mul _ _ _).symm
    _ = ε := by rw [sum_pmf_toReal, one_mul]

/-- Tensoring a state with a fixed state on the right preserves trace distance. -/
theorem dist_joinState_left {m n : ℕ} (ρ₁ ρ₂ : QubitState m) (σ : QubitState n) :
    (joinState ρ₁ σ).dist (joinState ρ₂ σ) = ρ₁.dist ρ₂ := by
  have hle1 : (joinState ρ₁ σ).dist (joinState ρ₂ σ) ≤ ρ₁.dist ρ₂ := by
    have hch := ((CPTPChannel.reindex (splitBitsEquiv m n).symm).comp
      (CPTPChannel.appendAncilla σ)).traceDistance_le ρ₁ ρ₂
    simpa [joinState, CPTPChannel.comp_applyState] using hch
  have hle2 : ρ₁.dist ρ₂ ≤ (joinState ρ₁ σ).dist (joinState ρ₂ σ) := by
    have hch := (CPTPChannel.partialTraceRight.comp
      (CPTPChannel.reindex (splitBitsEquiv m n))).traceDistance_le
      (joinState ρ₁ σ) (joinState ρ₂ σ)
    have hl : ∀ ρ : QubitState m,
        (CPTPChannel.partialTraceRight.comp (CPTPChannel.reindex (splitBitsEquiv m n))).applyState
          (joinState ρ σ) = ρ := by
      intro ρ
      apply DensityState.ext
      simp only [CPTPChannel.comp_applyState, CPTPChannel.partialTraceRight_applyState_mat,
        CPTPChannel.reindex_applyState, reindexState_mat, joinState_mat]
      have hsub : ((ρ.mat ⊗ₖ σ.mat).submatrix (splitBitsEquiv m n) (splitBitsEquiv m n)).submatrix
          (splitBitsEquiv m n).symm (splitBitsEquiv m n).symm = ρ.mat ⊗ₖ σ.mat := by
        ext p q; simp
      rw [hsub, partialTraceRight_kronecker, σ.trace_eq_one, one_smul]
    simpa [hl] using hch
  exact le_antisymm hle1 hle2

/-! ### Classical-Query Quantum Oracle Channel -/

/-- CPTP channel representing a classical-input quantum oracle
`O : (Fin ℓ_m → Bool) → QubitState ℓ_ct` acting on the first `ℓ_m` qubits of a
`(ℓ_m + stateQ)`-qubit register while leaving the `stateQ` adversary workspace qubits intact. -/
noncomputable def classicalOracleStep {ℓ_m ℓ_ct stateQ : ℕ}
    (O : (Fin ℓ_m → Bool) → QubitState ℓ_ct) :
    CPTPChannel (Fin (ℓ_m + stateQ) → Bool) (Fin (ℓ_ct + stateQ) → Bool) :=
  (CPTPChannel.reindex (splitBitsEquiv ℓ_ct stateQ).symm).comp
    ((CPTPChannel.measureAndApply Prod.fst fun m =>
        (CPTPChannel.discardAndPrepare (O m)).onLeft (Fin stateQ → Bool)).comp
      (CPTPChannel.reindex (splitBitsEquiv ℓ_m stateQ)))

/-- Entrywise formula for `classicalOracleStep` on any matrix. -/
theorem classicalOracleStep_toLinearMap_apply {ℓ_m ℓ_ct stateQ : ℕ}
    (O : (Fin ℓ_m → Bool) → QubitState ℓ_ct)
    (M : Matrix (Fin (ℓ_m + stateQ) → Bool) (Fin (ℓ_m + stateQ) → Bool) ℂ)
    (p q : Fin (ℓ_ct + stateQ) → Bool) :
    (classicalOracleStep O).toLinearMap M p q =
      ∑ m : Fin ℓ_m → Bool,
        (O m).mat (splitBitsEquiv ℓ_ct stateQ p).1 (splitBitsEquiv ℓ_ct stateQ q).1 *
          M (appendBits m (splitBitsEquiv ℓ_ct stateQ p).2)
            (appendBits m (splitBitsEquiv ℓ_ct stateQ q).2) := by
  simp only [classicalOracleStep, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.reindex_toLinearMap_apply, Equiv.symm_symm,
    CPTPChannel.measureAndApply_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
    CPTPChannel.discardAndPrepare_toLinearMap_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, classicalDensityBranch_apply,
    CPTPChannel.reindex_toLinearMap_apply]
  rw [Finset.sum_eq_single m]
  · simp [appendBits]
  · intro x _ hx
    simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- If two classical-query quantum oracles are within trace distance `ε` on every input, then
their `classicalOracleStep` channels are within trace distance `ε` on every joint state. -/
theorem classicalOracleStep_dist_le {ℓ_m ℓ_ct stateQ : ℕ}
    (O₁ O₂ : (Fin ℓ_m → Bool) → QubitState ℓ_ct) {ε : ℝ}
    (hε : ∀ m, (O₁ m).dist (O₂ m) ≤ ε)
    (ρ : QubitState (ℓ_m + stateQ)) :
    ((classicalOracleStep O₁).applyState ρ).dist ((classicalOracleStep O₂).applyState ρ) ≤ ε := by
  have hε0 : 0 ≤ ε := le_trans (DensityState.dist_nonneg _ _) (hε (fun _ => false))
  let ρ' : DensityState ((Fin ℓ_m → Bool) × (Fin stateQ → Bool)) :=
    (CPTPChannel.reindex (splitBitsEquiv ℓ_m stateQ)).applyState ρ
  let p : PMF (Fin ℓ_m → Bool) := measureMap Prod.fst ρ'
  let subMat : (Fin ℓ_m → Bool) → Matrix (Fin stateQ → Bool) (Fin stateQ → Bool) ℂ :=
    fun m => Matrix.of fun s s' => ρ'.mat (m, s) (m, s')
  have hsub_psd : ∀ m, (subMat m).PosSemidef := by
    intro m
    let V : Matrix ((Fin ℓ_m → Bool) × (Fin stateQ → Bool)) (Fin stateQ → Bool) ℂ :=
      Matrix.of fun p s => if p = (m, s) then 1 else 0
    have hV : subMat m = Vᴴ * ρ'.mat * V := by
      ext s s'
      simp only [subMat, V, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single m]
      · rw [Finset.sum_eq_single s']
        · simp only [ite_true, mul_one]
          rw [Finset.sum_eq_single m]
          · rw [Finset.sum_eq_single s]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a _ ha
            refine Finset.sum_eq_zero fun b _ => by simp [ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => by simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hV]
    exact ρ'.posSemidef.conjTranspose_mul_mul_same V
  have hp_val : ∀ m, (p m).toReal = (subMat m).trace.re := by
    intro m
    simp only [p, measureMap_apply]
    rw [ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp)]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single m]
    · simp only [ite_true, subMat, Matrix.trace, Matrix.diag_apply, Matrix.of_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      exact ENNReal.toReal_ofReal (by
        simpa [POVM.densityProb_basis] using POVM.basis.densityProb_nonneg ρ'.posSemidef (m, s))
    · intro x _ hx
      refine Finset.sum_eq_zero fun s _ => by simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsub_tr : ∀ m, (subMat m).trace = ((p m).toReal : ℂ) := by
    intro m
    have him : (subMat m).trace.im = 0 := by
      have hH := (hsub_psd m).isHermitian
      have hdiag : ∀ s, ((subMat m) s s).im = 0 := fun s => by
        have := congrFun (congrFun hH s) s
        simp only [conjTranspose_apply, Complex.star_def] at this
        exact Complex.conj_eq_iff_im.mp this
      simp [Matrix.trace, Matrix.diag_apply, Complex.im_sum, hdiag]
    rw [hp_val m]
    exact Complex.ext rfl (by simpa using him)
  have hsub_zero : ∀ m, (p m).toReal = 0 → subMat m = 0 := by
    intro m hm
    have htr0 : (subMat m).trace = 0 := by rw [hsub_tr m, hm, Complex.ofReal_zero]
    have hH := (hsub_psd m).isHermitian
    have heig0 : ∀ i, hH.eigenvalues i = 0 := by
      intro i
      have hsum0 : ∑ j, hH.eigenvalues j = 0 := by
        have htr := hH.trace_eq_sum_eigenvalues
        rw [htr0] at htr
        have := congrArg Complex.re htr.symm
        simpa [Complex.re_sum] using this
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (hsub_psd m).eigenvalues_nonneg j)).mp
        hsum0 i (Finset.mem_univ i)
    rw [hH.spectral_theorem]
    have hdiag0 : diagonal (Complex.ofReal ∘ hH.eigenvalues) = 0 := by
      ext i j; by_cases hij : i = j <;> simp [hij, heig0]
    simp [hdiag0]
  let σ : (Fin ℓ_m → Bool) → QubitState stateQ := fun m =>
    if h : 0 < (p m).toReal then
      { mat := ((p m).toReal⁻¹ : ℝ) • subMat m
        isDensity := ⟨(hsub_psd m).smul (inv_nonneg.mpr h.le), by
          rw [trace_smul, hsub_tr m, Complex.real_smul, ← Complex.ofReal_mul,
            inv_mul_cancel₀ h.ne', Complex.ofReal_one]⟩ }
    else zeroState stateQ
  have hmix : ∀ O : (Fin ℓ_m → Bool) → QubitState ℓ_ct,
      (classicalOracleStep O).applyState ρ = mixState p (fun m => joinState (O m) (σ m)) := by
    intro O
    apply DensityState.ext
    ext a b
    rw [CPTPChannel.applyState_mat, classicalOracleStep_toLinearMap_apply, mixState_mat,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Matrix.smul_apply, joinState_mat, submatrix_apply, kroneckerMap_apply,
      Complex.real_smul]
    by_cases hpos : 0 < (p m).toReal
    · simp only [σ, hpos, ↓reduceDIte, Matrix.smul_apply, Complex.real_smul, subMat,
        Matrix.of_apply, ρ', CPTPChannel.reindex_applyState, reindexState_mat, submatrix_apply]
      have hne : ((p m).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have hmul : ((p m).toReal : ℂ) * (((O m).mat (splitBitsEquiv ℓ_ct stateQ a).1
          (splitBitsEquiv ℓ_ct stateQ b).1) * (((p m).toReal⁻¹ : ℝ) *
          ρ.mat (appendBits m (splitBitsEquiv ℓ_ct stateQ a).2)
            (appendBits m (splitBitsEquiv ℓ_ct stateQ b).2))) =
        (O m).mat (splitBitsEquiv ℓ_ct stateQ a).1 (splitBitsEquiv ℓ_ct stateQ b).1 *
          ρ.mat (appendBits m (splitBitsEquiv ℓ_ct stateQ a).2)
            (appendBits m (splitBitsEquiv ℓ_ct stateQ b).2) := by
        rw [Complex.ofReal_inv]
        field_simp [hne]
      simpa [appendBits] using hmul.symm
    · have hp0 : (p m).toReal = 0 := le_antisymm (le_of_not_gt hpos) ENNReal.toReal_nonneg
      have h0 : subMat m = 0 := hsub_zero m hp0
      have hentry : ρ.mat (appendBits m (splitBitsEquiv ℓ_ct stateQ a).2)
          (appendBits m (splitBitsEquiv ℓ_ct stateQ b).2) = 0 := by
        have := congrFun (congrFun h0 (splitBitsEquiv ℓ_ct stateQ a).2)
          (splitBitsEquiv ℓ_ct stateQ b).2
        simpa [subMat, ρ', CPTPChannel.reindex_applyState, reindexState_mat, appendBits] using this
      simp [hp0, hentry]
  rw [hmix O₁, hmix O₂]
  refine dist_mixState_le_const p _ _ fun m _ => ?_
  rw [dist_joinState_left]
  exact hε m

/-! ### Concrete Gate-Level Quantum Programs (`QProg`) -/

/-- Controlled 2-qubit gate `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ G` for a single-qubit gate `G`. -/
noncomputable def ctrlGate (G : Gate 1) : Gate 2 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then
        if x 0 then (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y 1) (fun _ => x 1)
        else if y 1 = x 1 then 1 else 0
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext x y
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun v => (v 0, v 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun v => by ext i; fin_cases i <;> rfl
        right_inv := fun p => by cases p; rfl }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    by_cases h0 : x 0 = y 0
    · rw [Finset.sum_eq_single (x 0)]
      · simp only [e, Equiv.coe_fn_symm_mk, Matrix.cons_val_zero, Matrix.cons_val_one, h0, ite_true]
        by_cases hy0 : y 0 = true
        · simp only [hy0, ite_true]
          have hG := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp G.2)
            (fun _ => x 1)) (fun _ => y 1)
          simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
            Matrix.one_apply] at hG
          let e1 : (Fin 1 → Bool) ≃ Bool :=
            { toFun := fun u => u 0, invFun := fun b _ => b
              left_inv := fun u => by ext i; rw [Subsingleton.elim i 0]
              right_inv := fun _ => rfl }
          rw [← e1.symm.sum_comp] at hG
          simp only [e1, Equiv.coe_fn_symm_mk] at hG
          rw [hG]
          by_cases h1 : x 1 = y 1
          · have hxy : x = y := by ext i; fin_cases i <;> assumption
            have hf : (fun _ : Fin 1 => x 1) = (fun _ : Fin 1 => y 1) := by ext; exact h1
            simp [hxy]
          · have hxy : x ≠ y := fun h => h1 (by rw [h])
            have hf : (fun _ : Fin 1 => x 1) ≠ (fun _ : Fin 1 => y 1) :=
              fun h => h1 (congrFun h 0)
            simp [hf, hxy]
        · simp only [hy0, Bool.false_eq_true, ↓reduceIte]
          rw [Finset.sum_eq_single (x 1)]
          · by_cases h1 : x 1 = y 1
            · have hxy : x = y := by ext i; fin_cases i <;> assumption
              simp [hxy]
            · have hxy : x ≠ y := fun h => h1 (by rw [h])
              simp [h1, hxy]
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        simp only [e, Equiv.coe_fn_symm_mk, Matrix.cons_val_zero, ha, ite_false, star_zero,
          zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hxy : x ≠ y := fun h => h0 (by rw [h])
      simp only [hxy, ite_false]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      simp only [e, Equiv.coe_fn_symm_mk, Matrix.cons_val_zero]
      by_cases hax : a = x 0
      · have hay : a ≠ y 0 := fun h => h0 (hax.symm.trans h)
        simp [hay]
      · simp [hax]⟩

/-- Fixed finite universal quantum gate set (Clifford + T + Toffoli + 1-controlled single-qubit
gates) for discrete polynomial-size quantum programs. -/
inductive StdGate : ℕ → Type
  | not : StdGate 1
  | hadamard : StdGate 1
  | phaseT : StdGate 1
  | phaseTdg : StdGate 1
  | cnot : StdGate 2
  | cHadamard : StdGate 2
  | cPhaseT : StdGate 2
  | cPhaseTdg : StdGate 2
  | toffoli : StdGate 3

/-- Exact unitary gate matrix denoted by a `StdGate`. -/
noncomputable def StdGate.toGate : {k : ℕ} → StdGate k → Gate k
  | _, .not => Gate.not
  | _, .hadamard => Gate.hadamard
  | _, .phaseT => Gate.phaseT
  | _, .phaseTdg => Gate.phaseT⁻¹
  | _, .cnot => Gate.cnot
  | _, .cHadamard => ctrlGate Gate.hadamard
  | _, .cPhaseT => ctrlGate Gate.phaseT
  | _, .cPhaseTdg => ctrlGate Gate.phaseT⁻¹
  | _, .toffoli => Gate.toffoli

@[simp] theorem StdGate.toGate_not : StdGate.not.toGate = Gate.not := by rfl
@[simp] theorem StdGate.toGate_hadamard : StdGate.hadamard.toGate = Gate.hadamard := by rfl
@[simp] theorem StdGate.toGate_phaseT : StdGate.phaseT.toGate = Gate.phaseT := by rfl
@[simp] theorem StdGate.toGate_phaseTdg : StdGate.phaseTdg.toGate = Gate.phaseT⁻¹ := by rfl
@[simp] theorem StdGate.toGate_cnot : StdGate.cnot.toGate = Gate.cnot := by rfl
@[simp] theorem StdGate.toGate_toffoli : StdGate.toffoli.toGate = Gate.toffoli := by rfl

/-- A concrete gate-level quantum program mapping `m` input qubits to `n` output qubits over the
fixed finite universal gate set `StdGate`, together with wire reindexing, `|0⟩`-ancilla allocation,
partial trace, computational-basis dephasing, sequential composition, and parallel tensor
product. -/
inductive QProg : ℕ → ℕ → Type
  | id (n : ℕ) : QProg n n
  | gate {n k : ℕ} (g : StdGate k) (wires : Fin k ↪ Fin n) : QProg n n
  | reindex {m n : ℕ} (e : Fin m ≃ Fin n) : QProg m n
  | appendZero (n a : ℕ) : QProg n (n + a)
  | traceRight (n b : ℕ) : QProg (n + b) n
  | comp {m k n : ℕ} (P : QProg m k) (Q : QProg k n) : QProg m n
  | tensor {m₁ n₁ m₂ n₂ : ℕ} (P : QProg m₁ n₁) (Q : QProg m₂ n₂) :
      QProg (m₁ + m₂) (n₁ + n₂)
  | dephase (n : ℕ) : QProg n n

namespace QProg

/-- Elementary gate/operation cost of a `QProg`. -/
def cost : {m n : ℕ} → QProg m n → ℕ
  | _, _, .id _ => 0
  | _, _, .gate _ _ => 1
  | m, _, .reindex _ => m
  | _, _, .appendZero _ a => a
  | _, _, .traceRight _ b => b
  | _, _, .comp P Q => P.cost + Q.cost
  | _, _, .tensor P Q => P.cost + Q.cost
  | _, _, .dephase n => n

/-- Exact CPTP quantum channel semantics of a `QProg`. -/
noncomputable def eval : {m n : ℕ} → QProg m n → CPTPChannel (Fin m → Bool) (Fin n → Bool)
  | _, _, .id _ => CPTPChannel.id
  | _, _, .gate g wires => CPTPChannel.ofUnitary (PlacedGate.matrix ⟨_, g.toGate, wires⟩)
  | _, _, .reindex e => CPTPChannel.reindex (bitEquiv e)
  | _, _, .appendZero n a =>
      (CPTPChannel.reindex (splitBitsEquiv n a).symm).comp
        (CPTPChannel.appendAncilla (zeroState a))
  | _, _, .traceRight n b =>
      CPTPChannel.partialTraceRight.comp (CPTPChannel.reindex (splitBitsEquiv n b))
  | _, _, .comp P Q => Q.eval.comp P.eval
  | _, _, .tensor P Q =>
      (CPTPChannel.reindex (splitBitsEquiv _ _).symm).comp
        ((P.eval.tensor Q.eval).comp (CPTPChannel.reindex (splitBitsEquiv _ _)))
  | _, _, .dephase _ => CPTPChannel.measureAndApply _root_.id (fun _ => CPTPChannel.id)

@[simp]
theorem cost_id (n : ℕ) : (QProg.id n).cost = 0 := by rfl

@[simp]
theorem cost_gate {n k : ℕ} (g : StdGate k) (wires : Fin k ↪ Fin n) :
    (QProg.gate g wires).cost = 1 := by rfl

@[simp]
theorem cost_reindex {m n : ℕ} (e : Fin m ≃ Fin n) :
    (QProg.reindex e).cost = m := by rfl

@[simp]
theorem cost_appendZero (n a : ℕ) : (QProg.appendZero n a).cost = a := by rfl

@[simp]
theorem cost_traceRight (n b : ℕ) : (QProg.traceRight n b).cost = b := by rfl

@[simp]
theorem cost_dephase (n : ℕ) : (QProg.dephase n).cost = n := by rfl

@[simp]
theorem cost_comp {m k n : ℕ} (P : QProg m k) (Q : QProg k n) :
    (P.comp Q).cost = P.cost + Q.cost := by rfl

@[simp]
theorem cost_tensor {m₁ n₁ m₂ n₂ : ℕ} (P : QProg m₁ n₁) (Q : QProg m₂ n₂) :
    (P.tensor Q).cost = P.cost + Q.cost := by rfl

@[simp]
theorem eval_id (n : ℕ) : (QProg.id n).eval = CPTPChannel.id := by
  rfl

@[simp]
theorem eval_gate {n k : ℕ} (g : StdGate k) (wires : Fin k ↪ Fin n) :
    (QProg.gate g wires).eval = CPTPChannel.ofUnitary (PlacedGate.matrix ⟨k, g.toGate, wires⟩) := by
  rfl

@[simp]
theorem eval_dephase (n : ℕ) :
    (QProg.dephase n).eval = CPTPChannel.measureAndApply _root_.id (fun _ => CPTPChannel.id) := by
  rfl

@[simp]
theorem eval_comp {m k n : ℕ} (P : QProg m k) (Q : QProg k n) :
    (P.comp Q).eval = Q.eval.comp P.eval := by
  rfl

theorem eval_reindex {m n : ℕ} (e : Fin m ≃ Fin n) :
    (QProg.reindex e).eval = CPTPChannel.reindex (bitEquiv e) := by
  rfl

theorem eval_appendZero (n a : ℕ) :
    (QProg.appendZero n a).eval =
      (CPTPChannel.reindex (splitBitsEquiv n a).symm).comp
        (CPTPChannel.appendAncilla (zeroState a)) := by
  rfl

theorem eval_traceRight (n b : ℕ) :
    (QProg.traceRight n b).eval =
      CPTPChannel.partialTraceRight.comp (CPTPChannel.reindex (splitBitsEquiv n b)) := by
  rfl

theorem eval_tensor {m₁ n₁ m₂ n₂ : ℕ} (P : QProg m₁ n₁) (Q : QProg m₂ n₂) :
    (P.tensor Q).eval =
      (CPTPChannel.reindex (splitBitsEquiv n₁ n₂).symm).comp
        ((P.eval.tensor Q.eval).comp (CPTPChannel.reindex (splitBitsEquiv m₁ m₂))) := by
  rfl

@[simp]
theorem eval_reindex_basisState {m n : ℕ} (e : Fin m ≃ Fin n) (x : Fin m → Bool) :
    (QProg.reindex e).eval.applyState (basisState x) = basisState (bitEquiv e x) := by
  apply DensityState.ext
  ext a b
  simp only [eval, CPTPChannel.reindex_applyState, reindexState_mat, submatrix_apply,
    basisState_mat_apply]
  have ha : (bitEquiv e).symm a = x ↔ a = bitEquiv e x :=
    (bitEquiv e).symm_apply_eq
  have hb : (bitEquiv e).symm b = x ↔ b = bitEquiv e x :=
    (bitEquiv e).symm_apply_eq
  by_cases h1 : a = bitEquiv e x <;> by_cases h2 : b = bitEquiv e x <;>
    simp [ha, hb, h1, h2]

@[simp]
theorem eval_appendZero_applyState (n a : ℕ) (ρ : QubitState n) :
    (QProg.appendZero n a).eval.applyState ρ = joinState ρ (zeroState a) := by
  apply DensityState.ext
  simp [eval, joinState, CPTPChannel.comp_applyState]

@[simp]
theorem eval_traceRight_joinState (n b : ℕ) (ρ : QubitState n) (σ : QubitState b) :
    (QProg.traceRight n b).eval.applyState (joinState ρ σ) = ρ := by
  apply DensityState.ext
  simp only [eval, CPTPChannel.comp_applyState, CPTPChannel.partialTraceRight_applyState_mat,
    CPTPChannel.reindex_applyState, reindexState_mat, joinState_mat]
  have hsub : ((ρ.mat ⊗ₖ σ.mat).submatrix (splitBitsEquiv n b) (splitBitsEquiv n b)).submatrix
      (splitBitsEquiv n b).symm (splitBitsEquiv n b).symm = ρ.mat ⊗ₖ σ.mat := by
    ext p q; simp
  rw [hsub, partialTraceRight_kronecker, σ.trace_eq_one, one_smul]

@[simp]
theorem eval_tensor_joinState {m₁ n₁ m₂ n₂ : ℕ} (P : QProg m₁ n₁) (Q : QProg m₂ n₂)
    (ρ : QubitState m₁) (σ : QubitState m₂) :
    (P.tensor Q).eval.applyState (joinState ρ σ) =
      joinState (P.eval.applyState ρ) (Q.eval.applyState σ) := by
  apply DensityState.ext
  simp only [eval, CPTPChannel.comp_applyState, joinState]
  have h1 : (CPTPChannel.reindex (splitBitsEquiv m₁ m₂)).applyState
      (reindexState (splitBitsEquiv m₁ m₂).symm (tensorState ρ σ)) = tensorState ρ σ := by
    apply DensityState.ext
    ext p q
    simp [CPTPChannel.reindex_applyState]
  rw [h1, CPTPChannel.tensor_tensorState, CPTPChannel.reindex_applyState]

/-- Run `P` on the left `m` qubits, leaving `k` right qubits untouched. -/
def onLeft {m n : ℕ} (k : ℕ) (P : QProg m n) : QProg (m + k) (n + k) :=
  P.tensor (QProg.id k)

/-- Run `P` on the right `m` qubits, leaving `k` left qubits untouched. -/
def onRight {m n : ℕ} (k : ℕ) (P : QProg m n) : QProg (k + m) (k + n) :=
  (QProg.id k).tensor P

@[simp]
theorem cost_onLeft {m n : ℕ} (k : ℕ) (P : QProg m n) : (P.onLeft k).cost = P.cost := by
  simp [onLeft]

@[simp]
theorem cost_onRight {m n : ℕ} (k : ℕ) (P : QProg m n) : (P.onRight k).cost = P.cost := by
  simp [onRight]

theorem eval_onLeft {m n : ℕ} (k : ℕ) (P : QProg m n) :
    (P.onLeft k).eval =
      (CPTPChannel.reindex (splitBitsEquiv n k).symm).comp
        ((P.eval.onLeft (Fin k → Bool)).comp (CPTPChannel.reindex (splitBitsEquiv m k))) := by
  simp only [onLeft, eval_tensor, eval_id, CPTPChannel.tensor_id_right]

theorem eval_onRight {m n : ℕ} (k : ℕ) (P : QProg m n) :
    (P.onRight k).eval =
      (CPTPChannel.reindex (splitBitsEquiv k n).symm).comp
        ((CPTPChannel.onRight (Fin k → Bool) P.eval).comp
          (CPTPChannel.reindex (splitBitsEquiv k m))) := by
  simp only [onRight, eval_tensor, eval_id, CPTPChannel.tensor_id_left]

@[simp]
theorem eval_onLeft_joinState {m n : ℕ} (k : ℕ) (P : QProg m n)
    (ρ : QubitState m) (σ : QubitState k) :
    (P.onLeft k).eval.applyState (joinState ρ σ) = joinState (P.eval.applyState ρ) σ := by
  simp [onLeft]

@[simp]
theorem eval_onRight_joinState {m n : ℕ} (k : ℕ) (P : QProg m n)
    (ρ : QubitState k) (σ : QubitState m) :
    (P.onRight k).eval.applyState (joinState ρ σ) = joinState ρ (P.eval.applyState σ) := by
  simp [onRight]

/-- Golden oracle-simulation identity: dephasing the `ℓ_m`-qubit query register and running a
`QProg` `P` that agrees with oracle `O` on all computational basis states implements
`classicalOracleStep O` identically on all entangled joint states. -/
theorem eval_dephase_comp_onLeft_eq_classicalOracleStep {ℓ_m ℓ_ct stateQ : ℕ}
    (P : QProg ℓ_m ℓ_ct) (O : (Fin ℓ_m → Bool) → QubitState ℓ_ct)
    (hP : ∀ m, P.eval.applyState (basisState m) = O m) :
    (((QProg.dephase ℓ_m).comp P).onLeft stateQ).eval = classicalOracleStep O := by
  apply CPTPChannel.ext
  ext M p q
  rw [classicalOracleStep_toLinearMap_apply]
  simp only [onLeft, eval, CPTPChannel.tensor_id_right, CPTPChannel.comp_toLinearMap,
    LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply, Equiv.symm_symm,
    CPTPChannel.onLeft_toLinearMap_apply]
  let N : Matrix (Fin ℓ_m → Bool) (Fin ℓ_m → Bool) ℂ :=
    Matrix.of fun i i' =>
      M (appendBits i (splitBitsEquiv ℓ_ct stateQ p).2)
        (appendBits i' (splitBitsEquiv ℓ_ct stateQ q).2)
  have hdeph : (CPTPChannel.measureAndApply _root_.id (fun _ => CPTPChannel.id)).toLinearMap N =
      ∑ m : Fin ℓ_m → Bool, N m m • (basisState m).mat := by
    ext i j
    simp only [CPTPChannel.measureAndApply_toLinearMap_apply, CPTPChannel.id_toLinearMap,
      LinearMap.id_apply, classicalDensityBranch_apply, id_eq, Matrix.sum_apply,
      Matrix.smul_apply, basisState_mat_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        rw [Finset.sum_eq_zero (fun m _ => by
          by_cases hm : i = m
          · subst hm; simp [hji]
          · simp [hm])]
        simp [hji]
    · intro m _ hm
      have hne : i ≠ m := Ne.symm hm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  change P.eval.toLinearMap
      ((CPTPChannel.measureAndApply _root_.id (fun _ => CPTPChannel.id)).toLinearMap N)
      (splitBitsEquiv ℓ_ct stateQ p).1 (splitBitsEquiv ℓ_ct stateQ q).1 = _
  rw [hdeph, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  simpa [CPTPChannel.applyState_mat] using
    congrFun (congrFun (congrArg DensityState.mat (hP m))
      (splitBitsEquiv ℓ_ct stateQ p).1) (splitBitsEquiv ℓ_ct stateQ q).1

/-! ### Elementary `QProg` Gadgets and Semantics -/

/-- Discard all `n` input qubits, outputting the trivial 0-qubit state. -/
def discard (n : ℕ) : QProg n 0 :=
  (QProg.reindex (finCongr (Nat.zero_add n).symm)).comp (QProg.traceRight 0 n)

@[simp]
theorem cost_discard (n : ℕ) : (discard n).cost = 2 * n := by
  simp [discard, cost]; ring

@[simp]
theorem eval_discard_applyState (n : ℕ) (ρ : QubitState n) :
    (discard n).eval.applyState ρ = zeroState 0 := by
  apply DensityState.ext
  ext a b
  have ha : a = (fun _ => false) := Subsingleton.elim _ _
  have hb : b = (fun _ => false) := Subsingleton.elim _ _
  subst ha; subst hb
  have htr : ((discard n).eval.applyState ρ).mat.trace = 1 :=
    ((discard n).eval.applyState ρ).trace_eq_one
  have htr0 : (zeroState 0).mat.trace = 1 := (zeroState 0).trace_eq_one
  have hcard : ∀ M : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ,
      M.trace = M (fun _ => false) (fun _ => false) := fun M => by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_eq_single (fun _ => false)
      (fun x _ hx => absurd (Subsingleton.elim x _) hx)
      (fun h => absurd (Finset.mem_univ _) h)
  rw [← hcard ((discard n).eval.applyState ρ).mat, ← hcard (zeroState 0).mat, htr, htr0]

/-- Swap two adjacent qubit registers of sizes `a` and `b`. -/
def swap (a b : ℕ) : QProg (a + b) (b + a) :=
  QProg.reindex ((finSumFinEquiv.symm.trans (Equiv.sumComm (Fin a) (Fin b))).trans finSumFinEquiv)

@[simp]
theorem cost_swap (a b : ℕ) : (swap a b).cost = a + b := by rfl

/-- Exact channel semantics of `QProg.swap a b`. -/
theorem eval_swap (a b : ℕ) :
    (swap a b).eval =
      CPTPChannel.reindex
        (bitEquiv ((finSumFinEquiv.symm.trans (Equiv.sumComm (Fin a) (Fin b))).trans
          finSumFinEquiv)) := by
  rw [swap, eval_reindex]

@[simp]
theorem eval_swap_basisState {a b : ℕ} (x : Fin a → Bool) (y : Fin b → Bool) :
    (swap a b).eval.applyState (basisState (appendBits x y)) = basisState (appendBits y x) := by
  rw [swap, eval_reindex_basisState]
  congr 1
  ext j
  simp only [bitEquiv_apply, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.sumComm_symm,
    Equiv.sumComm_apply]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_right, appendBits_snd]
  · simp [finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left, appendBits_fst]

@[simp]
theorem eval_swap_joinState {a b : ℕ} (ρ : QubitState a) (σ : QubitState b) :
    (swap a b).eval.applyState (joinState ρ σ) = joinState σ ρ := by
  apply DensityState.ext; ext p q
  simp only [swap, eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
    submatrix_apply, joinState_mat, kroneckerMap_apply]
  have hsplit : ∀ z : Fin (b + a) → Bool,
      let u := (bitEquiv ((finSumFinEquiv.symm.trans
        (Equiv.sumComm (Fin a) (Fin b))).trans finSumFinEquiv)).symm z
      (splitBitsEquiv a b u).1 = (splitBitsEquiv b a z).2 ∧
      (splitBitsEquiv a b u).2 = (splitBitsEquiv b a z).1 := by
    intro z
    refine ⟨?_, ?_⟩ <;> ext i
    · simp [bitEquiv_symm_apply, splitBitsEquiv, QuantumCircuit.splitBitsEquiv_fst,
        QuantumCircuit.splitBitsEquiv_snd, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_apply_right]
    · simp [bitEquiv_symm_apply, splitBitsEquiv, QuantumCircuit.splitBitsEquiv_fst,
        QuantumCircuit.splitBitsEquiv_snd, finSumFinEquiv_symm_apply_natAdd,
        finSumFinEquiv_apply_left]
  rcases hsplit p with ⟨hp1, hp2⟩
  rcases hsplit q with ⟨hq1, hq2⟩
  rw [hp1, hp2, hq1, hq2]; ring

theorem eval_dephase_basisState {n : ℕ} (x : Fin n → Bool) :
    (QProg.dephase n).eval.applyState (basisState x) = basisState x := by
  apply DensityState.ext; ext a b
  simp only [eval_dephase, CPTPChannel.applyState_mat,
    CPTPChannel.measureAndApply_toLinearMap_apply, CPTPChannel.id_toLinearMap,
    LinearMap.id_apply, classicalDensityBranch_apply, id_eq, basisState_mat_apply]
  by_cases h : a = x ∧ b = x
  · rw [Finset.sum_eq_single x]
    · simp [h.1, h.2]
    · intro c _ hc; simp [h.1, Ne.symm hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun c _ => ?_
    rcases eq_or_ne a c with rfl | ha
    · rcases eq_or_ne b a with rfl | hb
      · simp
      · simp [hb]
    · simp [ha]

/-- Reassociate `(a + b) + c` to `a + (b + c)`. -/
def assocLR (a b c : ℕ) : QProg (a + b + c) (a + (b + c)) :=
  QProg.reindex (finCongr (Nat.add_assoc a b c))

@[simp]
theorem cost_assocLR (a b c : ℕ) : (assocLR a b c).cost = a + b + c := by rfl

/-- Exact channel semantics of `QProg.assocLR a b c`. -/
theorem eval_assocLR (a b c : ℕ) :
    (assocLR a b c).eval = CPTPChannel.reindex (bitEquiv (finCongr (Nat.add_assoc a b c))) := by
  rw [assocLR, eval_reindex]

@[simp]
theorem eval_assocLR_joinState {a b c : ℕ}
    (ρ : QubitState a) (σ : QubitState b) (τ : QubitState c) :
    (assocLR a b c).eval.applyState (joinState (joinState ρ σ) τ) =
      joinState ρ (joinState σ τ) := by
  apply DensityState.ext; ext p q
  simp only [assocLR, eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
    submatrix_apply, joinState_mat, kroneckerMap_apply]
  have hs : ∀ z : Fin (a + (b + c)) → Bool,
      let u := (bitEquiv (finCongr (Nat.add_assoc a b c))).symm z
      (splitBitsEquiv a b (splitBitsEquiv (a + b) c u).1).1 = (splitBitsEquiv a (b + c) z).1 ∧
      (splitBitsEquiv a b (splitBitsEquiv (a + b) c u).1).2 =
        (splitBitsEquiv b c (splitBitsEquiv a (b + c) z).2).1 ∧
      (splitBitsEquiv (a + b) c u).2 =
        (splitBitsEquiv b c (splitBitsEquiv a (b + c) z).2).2 := by
    intro z
    refine ⟨?_, ?_, ?_⟩ <;> ext i <;>
      simp only [bitEquiv_symm_apply, splitBitsEquiv, QuantumCircuit.splitBitsEquiv_fst,
        QuantumCircuit.splitBitsEquiv_snd, finCongr_apply, Fin.castAdd, Fin.natAdd] <;>
      exact congrArg z (Fin.ext (by simp [Nat.add_assoc]))
  rcases hs p with ⟨hp1, hp2, hp3⟩
  rcases hs q with ⟨hq1, hq2, hq3⟩
  rw [hp1, hp2, hp3, hq1, hq2, hq3]; ring

/-- Reassociate `a + (b + c)` to `(a + b) + c`. -/
def assocRL (a b c : ℕ) : QProg (a + (b + c)) (a + b + c) :=
  QProg.reindex (finCongr (Nat.add_assoc a b c).symm)

@[simp]
theorem cost_assocRL (a b c : ℕ) : (assocRL a b c).cost = a + (b + c) := by rfl

/-- Exact channel semantics of `QProg.assocRL a b c`. -/
theorem eval_assocRL (a b c : ℕ) :
    (assocRL a b c).eval =
      CPTPChannel.reindex (bitEquiv (finCongr (Nat.add_assoc a b c).symm)) := by
  rw [assocRL, eval_reindex]

@[simp]
theorem eval_assocRL_joinState {a b c : ℕ}
    (ρ : QubitState a) (σ : QubitState b) (τ : QubitState c) :
    (assocRL a b c).eval.applyState (joinState ρ (joinState σ τ)) =
      joinState (joinState ρ σ) τ := by
  apply DensityState.ext; ext p q
  simp only [assocRL, eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
    submatrix_apply, joinState_mat, kroneckerMap_apply]
  have hs : ∀ z : Fin (a + b + c) → Bool,
      let u := (bitEquiv (finCongr (Nat.add_assoc a b c).symm)).symm z
      (splitBitsEquiv a (b + c) u).1 = (splitBitsEquiv a b (splitBitsEquiv (a + b) c z).1).1 ∧
      (splitBitsEquiv b c (splitBitsEquiv a (b + c) u).2).1 =
        (splitBitsEquiv a b (splitBitsEquiv (a + b) c z).1).2 ∧
      (splitBitsEquiv b c (splitBitsEquiv a (b + c) u).2).2 =
        (splitBitsEquiv (a + b) c z).2 := by
    intro z
    refine ⟨?_, ?_, ?_⟩ <;> ext i <;>
      simp only [bitEquiv_symm_apply, splitBitsEquiv, QuantumCircuit.splitBitsEquiv_fst,
        QuantumCircuit.splitBitsEquiv_snd, finCongr_apply, Fin.castAdd, Fin.natAdd] <;>
      exact congrArg z (Fin.ext (by simp [Nat.add_assoc]))
  rcases hs p with ⟨hp1, hp2, hp3⟩
  rcases hs q with ⟨hq1, hq2, hq3⟩
  rw [hp1, hp2, hp3, hq1, hq2, hq3]; ring

/-- Placed single-qubit standard gate on wire `t`. -/
def singleGate {n : ℕ} (G : StdGate 1) (t : Fin n) : QProg n n :=
  QProg.gate G ⟨![t], fun i j _ => Subsingleton.elim i j⟩

@[simp]
theorem cost_singleGate {n : ℕ} (G : StdGate 1) (t : Fin n) : (singleGate G t).cost = 1 := by rfl

theorem eval_singleGate {n : ℕ} (G : StdGate 1) (t : Fin n) :
    (singleGate G t).eval =
      CPTPChannel.ofUnitary
        (PlacedGate.matrix ⟨1, G.toGate, ⟨![t], fun i j _ => Subsingleton.elim i j⟩⟩) := by
  rfl

/-- Placed `CNOT` gate with control `c` and target `t`. -/
def cnotGate {n : ℕ} (c t : Fin n) (hct : c ≠ t) : QProg n n :=
  QProg.gate StdGate.cnot ⟨![c, t], fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp]
theorem cost_cnotGate {n : ℕ} (c t : Fin n) (hct : c ≠ t) : (cnotGate c t hct).cost = 1 := by rfl

/-- Placed `Toffoli` gate with controls `c₁, c₂` and target `t`. -/
def toffoliGate {n : ℕ} (c₁ c₂ t : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) : QProg n n :=
  QProg.gate StdGate.toffoli ⟨![c₁, c₂, t], fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp]
theorem cost_toffoliGate {n : ℕ} (c₁ c₂ t : Fin n) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    (toffoliGate c₁ c₂ t h12 h1t h2t).cost = 1 := by rfl

/-- Action of any permutation gate `Gate.ofPerm σ` placed on wires `A` on a computational basis
state `basisState x`. -/
theorem eval_ofUnitary_ofPerm_basisState {n k : ℕ}
    (σ : Equiv.Perm (Fin k → Bool)) (A : Fin k ↪ Fin n) (x : Fin n → Bool) :
    (CPTPChannel.ofUnitary (PlacedGate.matrix ⟨k, Gate.ofPerm σ, A⟩)).applyState (basisState x) =
      basisState ((splitEquiv A).symm (σ (x ∘ A), (splitEquiv A x).2)) := by
  let g : PlacedGate n := ⟨k, Gate.ofPerm σ, A⟩
  let y : Fin n → Bool := (splitEquiv A).symm (σ (x ∘ A), (splitEquiv A x).2)
  have hket : g.eval (ket x) = ket y := PlacedGate.eval_ofPerm_ket σ A x
  have hcol : ∀ z : Fin n → Bool, (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z x =
      if z = y then 1 else 0 := by
    intro z
    rw [← PlacedGate.eval_ket_apply, hket, ket_apply]
  apply DensityState.ext
  ext a b
  simp only [CPTPChannel.ofUnitary_applyState_mat, basisState_mat, pureState_apply,
    Matrix.mul_apply, conjTranspose_apply, ket_apply]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp only [ite_true, star_one, mul_one]
      change (g.matrix : Matrix _ _ ℂ) a x * star ((g.matrix : Matrix _ _ ℂ) b x) = _
      rw [hcol a, hcol b]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro d _ hd; simp [hd]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `singleGate StdGate.not t` on `basisState x`. -/
@[simp]
theorem eval_not_basisState {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    (singleGate StdGate.not t).eval.applyState (basisState x) =
      basisState (Function.update x t (!x t)) := by
  let emb : Fin 1 ↪ Fin n := ⟨![t], fun i j _ => Subsingleton.elim i j⟩
  let σ : Equiv.Perm (Fin 1 → Bool) :=
    Function.Involutive.toPerm (fun u : Fin 1 → Bool => fun _ => !u 0)
      (fun u => by funext i; fin_cases i; simp)
  have h := eval_ofUnitary_ofPerm_basisState σ emb x
  refine h.trans (congrArg basisState (funext fun j => ?_))
  by_cases hj : j = t
  · subst hj
    have h0 := splitEquiv_symm_apply_wire emb (σ (x ∘ emb)) (splitEquiv emb x).2 0
    have he0 : emb 0 = j := rfl
    rw [he0] at h0
    rw [h0]
    simp [σ, Function.Involutive.toPerm, he0, Function.update]
  · have hnot : ¬∃ i : Fin 1, emb i = j := by
      rintro ⟨i, hi⟩; rw [Subsingleton.elim i 0] at hi; exact hj hi.symm
    have h1 := splitEquiv_symm_apply_of_not emb (σ (x ∘ emb)) (splitEquiv emb x).2 j hnot
    rw [h1]
    simp [Function.update, hj, splitEquiv_apply_snd]

/-- Action of `cnotGate c t hct` on `basisState x`. -/
@[simp]
theorem eval_cnot_basisState {n : ℕ} (c t : Fin n) (hct : c ≠ t) (x : Fin n → Bool) :
    (cnotGate c t hct).eval.applyState (basisState x) =
      basisState (Function.update x t (xor (x t) (x c))) := by
  let emb : Fin 2 ↪ Fin n := ⟨![c, t], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all⟩
  let σ : Equiv.Perm (Fin 2 → Bool) :=
    Function.Involutive.toPerm (fun u : Fin 2 → Bool => Function.update u 1 (u 1 ^^ u 0))
      (fun u => by funext i; fin_cases i <;> simp [Function.update])
  have h := eval_ofUnitary_ofPerm_basisState σ emb x
  refine h.trans (congrArg basisState (funext fun j => ?_))
  have he0 : emb 0 = c := rfl
  have he1 : emb 1 = t := rfl
  by_cases hjt : j = t
  · subst hjt
    have h1 := splitEquiv_symm_apply_wire emb (σ (x ∘ emb)) (splitEquiv emb x).2 1
    rw [he1] at h1
    rw [h1]
    simp [σ, Function.Involutive.toPerm, he0, he1, Function.update]
  · by_cases hjc : j = c
    · subst hjc
      have h0 := splitEquiv_symm_apply_wire emb (σ (x ∘ emb)) (splitEquiv emb x).2 0
      rw [he0] at h0
      rw [h0]
      simp [σ, Function.Involutive.toPerm, he0, hjt, Function.update]
    · have hnot : ¬∃ i : Fin 2, emb i = j := by
        rintro ⟨i, hi⟩; fin_cases i
        · exact hjc hi.symm
        · exact hjt hi.symm
      have h2 := splitEquiv_symm_apply_of_not emb (σ (x ∘ emb)) (splitEquiv emb x).2 j hnot
      rw [h2]
      simp [Function.update, hjt, splitEquiv_apply_snd]

/-- Exact channel identity: `cnotGate c t` equals computational-basis reindexing by the CNOT
involution `z ↦ Function.update z t (z t ^^ z c)`. -/
theorem eval_cnotGate_eq_reindex {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    (cnotGate c t hct).eval = CPTPChannel.reindex
      { toFun := fun z => Function.update z t (z t ^^ z c)
        invFun := fun z => Function.update z t (z t ^^ z c)
        left_inv := fun z => by
          ext j; by_cases hj : j = t
          · subst hj; simp [Function.update_of_ne hct]
          · simp [Function.update_of_ne hj]
        right_inv := fun z => by
          ext j; by_cases hj : j = t
          · subst hj; simp [Function.update_of_ne hct]
          · simp [Function.update_of_ne hj] } := by
  let emb : Fin 2 ↪ Fin n := ⟨![c, t], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all⟩
  let σ : Equiv.Perm (Fin 2 → Bool) :=
    Function.Involutive.toPerm (fun u : Fin 2 → Bool => Function.update u 1 (u 1 ^^ u 0))
      (fun u => by funext i; fin_cases i <;> simp [Function.update])
  let e : Equiv.Perm (Fin n → Bool) :=
    { toFun := fun z => Function.update z t (z t ^^ z c)
      invFun := fun z => Function.update z t (z t ^^ z c)
      left_inv := fun z => by
        ext j; by_cases hj : j = t
        · subst hj; simp [Function.update_of_ne hct]
        · simp [Function.update_of_ne hj]
      right_inv := fun z => by
        ext j; by_cases hj : j = t
        · subst hj; simp [Function.update_of_ne hct]
        · simp [Function.update_of_ne hj] }
  let g : PlacedGate n := ⟨2, Gate.ofPerm σ, emb⟩
  have hcol : ∀ (x z : Fin n → Bool),
      (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z x = if z = e x then 1 else 0 := by
    intro x z
    have hket : g.eval (ket x) = ket (e x) := by
      refine (PlacedGate.eval_ofPerm_ket σ emb x).trans (congrArg ket (funext fun j => ?_))
      have he0 : emb 0 = c := rfl
      have he1 : emb 1 = t := rfl
      by_cases hjt : j = t
      · subst hjt
        have h1 := splitEquiv_symm_apply_wire emb (σ (x ∘ emb)) (splitEquiv emb x).2 1
        rw [he1] at h1; rw [h1]
        simp [σ, Function.Involutive.toPerm, he0, he1, e, Function.update]
      · by_cases hjc : j = c
        · subst hjc
          have h0 := splitEquiv_symm_apply_wire emb (σ (x ∘ emb)) (splitEquiv emb x).2 0
          rw [he0] at h0; rw [h0]
          simp [σ, Function.Involutive.toPerm, he0, hjt, e, Function.update]
        · have hnot : ¬∃ i : Fin 2, emb i = j := by
            rintro ⟨i, hi⟩; fin_cases i
            · exact hjc hi.symm
            · exact hjt hi.symm
          rw [splitEquiv_symm_apply_of_not emb (σ (x ∘ emb)) (splitEquiv emb x).2 j hnot]
          simp [e, Function.update, hjt, splitEquiv_apply_snd]
    rw [← PlacedGate.eval_ket_apply, hket, ket_apply]
  apply CPTPChannel.ext; ext M a b
  change (CPTPChannel.ofUnitary g.matrix).toLinearMap M a b =
    (CPTPChannel.reindex e).toLinearMap M a b
  simp only [CPTPChannel.ofUnitary_toLinearMap, CPTPChannel.reindex_toLinearMap_apply,
    Matrix.mul_apply, conjTranspose_apply]
  rw [Finset.sum_eq_single (e.symm b)]
  · rw [Finset.sum_eq_single (e.symm a)]
    · rw [hcol, hcol]; simp
    · intro x _ hx
      change (g.matrix : Matrix _ _ ℂ) a x * M x (e.symm b) = 0
      have hne : a ≠ e x := fun h => hx (by rw [h, e.symm_apply_apply])
      rw [hcol]; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    have hne : b ≠ e y := fun h => hy (by rw [h, e.symm_apply_apply])
    change (∑ x, (g.matrix : Matrix _ _ ℂ) a x * M x y) *
      star ((g.matrix : Matrix _ _ ℂ) b y) = 0
    rw [hcol]; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `toffoliGate c₁ c₂ t` on `basisState x`. -/
@[simp]
theorem eval_toffoli_basisState {n : ℕ} (c₁ c₂ t : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (x : Fin n → Bool) :
    (toffoliGate c₁ c₂ t h12 h1t h2t).eval.applyState (basisState x) =
      basisState (Function.update x t (xor (x t) (x c₁ && x c₂))) := by
  let emb : Fin 3 ↪ Fin n :=
    ⟨![c₁, c₂, t], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all⟩
  let σ : Equiv.Perm (Fin 3 → Bool) :=
    Function.Involutive.toPerm (fun u : Fin 3 → Bool => Function.update u 2 (u 2 ^^ (u 0 && u 1)))
      (fun u => by funext i; fin_cases i <;> simp [Function.update])
  have h := eval_ofUnitary_ofPerm_basisState σ emb x
  refine h.trans (congrArg basisState (funext fun j => ?_))
  have he0 : emb 0 = c₁ := rfl
  have he1 : emb 1 = c₂ := rfl
  have he2 : emb 2 = t := rfl
  by_cases hjt : j = t
  · subst hjt
    have h2 := splitEquiv_symm_apply_wire emb (σ (x ∘ emb)) (splitEquiv emb x).2 2
    rw [he2] at h2
    rw [h2]
    simp [σ, Function.Involutive.toPerm, he0, he1, he2, Function.update]
  · by_cases hj1 : j = c₁
    · subst hj1
      have h0 := splitEquiv_symm_apply_wire emb (σ (x ∘ emb)) (splitEquiv emb x).2 0
      rw [he0] at h0
      rw [h0]
      simp [σ, Function.Involutive.toPerm, he0, hjt, Function.update]
    · by_cases hj2 : j = c₂
      · subst hj2
        have h1 := splitEquiv_symm_apply_wire emb (σ (x ∘ emb)) (splitEquiv emb x).2 1
        rw [he1] at h1
        rw [h1]
        simp [σ, Function.Involutive.toPerm, he1, hjt, Function.update]
      · have hnot : ¬∃ i : Fin 3, emb i = j := by
          rintro ⟨i, hi⟩; fin_cases i
          · exact hj1 hi.symm
          · exact hj2 hi.symm
          · exact hjt hi.symm
        have h3 := splitEquiv_symm_apply_of_not emb (σ (x ∘ emb)) (splitEquiv emb x).2 j hnot
        rw [h3]
        simp [Function.update, hjt, splitEquiv_apply_snd]

/-- Exact channel identity: `toffoliGate c₁ c₂ t` equals computational-basis reindexing by the
Toffoli involution `z ↦ Function.update z t (z t ^^ (z c₁ && z c₂))`. -/
theorem eval_toffoliGate_eq_reindex {n : ℕ} (c₁ c₂ t : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    (toffoliGate c₁ c₂ t h12 h1t h2t).eval = CPTPChannel.reindex
      (Function.Involutive.toPerm
        (fun z : Fin n → Bool => Function.update z t (z t ^^ (z c₁ && z c₂)))
        (fun z => by
          ext j; by_cases hj : j = t
          · subst hj; simp [Function.update_of_ne h1t, Function.update_of_ne h2t]
          · simp [Function.update_of_ne hj])) := by
  let emb : Fin 3 ↪ Fin n :=
    ⟨![c₁, c₂, t], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all⟩
  let σ : Equiv.Perm (Fin 3 → Bool) :=
    Function.Involutive.toPerm (fun u : Fin 3 → Bool => Function.update u 2 (u 2 ^^ (u 0 && u 1)))
      (fun u => by funext i; fin_cases i <;> simp [Function.update])
  let e : Equiv.Perm (Fin n → Bool) :=
    Function.Involutive.toPerm
      (fun z : Fin n → Bool => Function.update z t (z t ^^ (z c₁ && z c₂)))
      (fun z => by
        ext j; by_cases hj : j = t
        · subst hj; simp [Function.update_of_ne h1t, Function.update_of_ne h2t]
        · simp [Function.update_of_ne hj])
  let g : PlacedGate n := ⟨3, Gate.ofPerm σ, emb⟩
  have hcol : ∀ (x z : Fin n → Bool),
      (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z x = if z = e x then 1 else 0 := by
    intro x z
    have hket : g.eval (ket x) = ket (e x) := by
      refine (PlacedGate.eval_ofPerm_ket σ emb x).trans (congrArg ket (funext fun j => ?_))
      have he0 : emb 0 = c₁ := rfl
      have he1 : emb 1 = c₂ := rfl
      have he2 : emb 2 = t := rfl
      by_cases hjt : j = t
      · subst hjt
        have h2 := splitEquiv_symm_apply_wire emb (σ (x ∘ emb)) (splitEquiv emb x).2 2
        rw [he2] at h2; rw [h2]
        simp [σ, Function.Involutive.toPerm, he0, he1, he2, e, Function.update]
      · by_cases hj1 : j = c₁
        · subst hj1
          have h0 := splitEquiv_symm_apply_wire emb (σ (x ∘ emb)) (splitEquiv emb x).2 0
          rw [he0] at h0; rw [h0]
          simp [σ, Function.Involutive.toPerm, he0, hjt, e, Function.update]
        · by_cases hj2 : j = c₂
          · subst hj2
            have h1 := splitEquiv_symm_apply_wire emb (σ (x ∘ emb)) (splitEquiv emb x).2 1
            rw [he1] at h1; rw [h1]
            simp [σ, Function.Involutive.toPerm, he1, hjt, e, Function.update]
          · have hnot : ¬∃ i : Fin 3, emb i = j := by
              rintro ⟨i, hi⟩; fin_cases i
              · exact hj1 hi.symm
              · exact hj2 hi.symm
              · exact hjt hi.symm
            rw [splitEquiv_symm_apply_of_not emb (σ (x ∘ emb)) (splitEquiv emb x).2 j hnot]
            simp [e, Function.Involutive.toPerm, Function.update, hjt, splitEquiv_apply_snd]
    rw [← PlacedGate.eval_ket_apply, hket, ket_apply]
  apply CPTPChannel.ext; ext M a b
  rw [toffoliGate, eval_gate, StdGate.toGate_toffoli]
  change (CPTPChannel.ofUnitary g.matrix).toLinearMap M a b =
    (CPTPChannel.reindex e).toLinearMap M a b
  simp only [CPTPChannel.ofUnitary_toLinearMap, CPTPChannel.reindex_toLinearMap_apply,
    Matrix.mul_apply, conjTranspose_apply]
  rw [Finset.sum_eq_single (e.symm b)]
  · rw [Finset.sum_eq_single (e.symm a)]
    · rw [hcol, hcol]; simp
    · intro x _ hx
      have hne : a ≠ e x := fun h => hx (by rw [h, e.symm_apply_apply])
      rw [hcol]; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    have hne : b ≠ e y := fun h => hy (by rw [h, e.symm_apply_apply])
    rw [hcol]; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Apply a list of `QProg n n` operations in sequence. -/
def seq {n : ℕ} : List (QProg n n) → QProg n n
  | [] => QProg.id n
  | P :: Ps => P.comp (seq Ps)

theorem cost_seq {n : ℕ} (Ps : List (QProg n n)) :
    (seq Ps).cost = (Ps.map QProg.cost).sum := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih => simp [seq, ih]

@[simp]
theorem eval_seq_nil (n : ℕ) : (seq ([] : List (QProg n n))).eval = CPTPChannel.id := by
  rfl

@[simp]
theorem eval_seq_cons {n : ℕ} (P : QProg n n) (Ps : List (QProg n n)) :
    (seq (P :: Ps)).eval = (seq Ps).eval.comp P.eval := by
  rfl

theorem eval_seq_append {n : ℕ} (l₁ l₂ : List (QProg n n)) :
    (seq (l₁ ++ l₂)).eval = (seq l₂).eval.comp (seq l₁).eval := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    simp only [List.cons_append, eval_seq_cons, ih, CPTPChannel.comp_assoc]

/-- Pad a `QProg` with `d` dummy `NOT` gates on a fresh traced-out ancilla qubit, preserving its
CPTP channel semantics exactly while increasing `cost` by `d + 2`. -/
def padCost {m n : ℕ} (P : QProg m n) (d : ℕ) : QProg m n :=
  let flipLast : QProg (n + 1) (n + 1) :=
    singleGate StdGate.not ⟨n, Nat.lt_succ_self n⟩
  (P.comp (QProg.appendZero n 1)).comp
    ((seq (List.replicate d flipLast)).comp (QProg.traceRight n 1))

theorem cost_padCost {m n : ℕ} (P : QProg m n) (d : ℕ) :
    (P.padCost d).cost = P.cost + d + 2 := by
  simp only [padCost, cost, cost_seq, List.map_replicate, List.sum_replicate, smul_eq_mul]
  change P.cost + 1 + (d * 1 + 1) = P.cost + d + 2
  ring

/-- Ancilla-gate padding preserves the exact CPTP channel semantics of `P`. -/
theorem eval_padCost {m n : ℕ} (P : QProg m n) (d : ℕ) :
    (P.padCost d).eval = P.eval := by
  let flipLast : QProg (n + 1) (n + 1) :=
    singleGate StdGate.not ⟨n, Nat.lt_succ_self n⟩
  have htr_flip : (QProg.traceRight n 1).eval.comp flipLast.eval = (QProg.traceRight n 1).eval := by
    let emb : Fin 1 ↪ Fin (n + 1) :=
      ⟨![⟨n, Nat.lt_succ_self n⟩], fun i j _ => Subsingleton.elim i j⟩
    let U : unitaryGroup (Fin (n + 1) → Bool) ℂ := PlacedGate.matrix ⟨1, Gate.not, emb⟩
    have hflip_eq : flipLast.eval =
        (CPTPChannel.reindex (splitBitsEquiv n 1).symm).comp
          ((CPTPChannel.onRight (Fin n → Bool) (CPTPChannel.ofUnitary Gate.not)).comp
            (CPTPChannel.reindex (splitBitsEquiv n 1))) := by
      apply CPTPChannel.ext
      ext M p q
      simp only [flipLast, eval_singleGate, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
        CPTPChannel.reindex_toLinearMap_apply, Equiv.symm_symm,
        CPTPChannel.onRight_toLinearMap_apply, CPTPChannel.ofUnitary_toLinearMap,
        Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
      have hU_apply : ∀ y x : Fin (n + 1) → Bool,
          (U : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) y x =
          if (splitBitsEquiv n 1 y).1 = (splitBitsEquiv n 1 x).1 then
            (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (splitBitsEquiv n 1 y).2 (splitBitsEquiv n 1 x).2
          else 0 := by
        intro y x
        rw [PlacedGate.matrix_apply]
        have hcond : (∀ j : Fin (n + 1), (¬∃ i : Fin 1, emb i = j) → y j = x j) ↔
            (splitBitsEquiv n 1 y).1 = (splitBitsEquiv n 1 x).1 := by
          constructor
          · intro h
            ext k
            have hnot : ¬∃ i : Fin 1, emb i = Fin.castAdd 1 k := by
              rintro ⟨i, hi⟩
              rw [Subsingleton.elim i 0] at hi
              have he0 : emb 0 = ⟨n, Nat.lt_succ_self n⟩ := rfl
              rw [he0] at hi
              have hval : n = k.val := congrArg Fin.val hi
              omega
            simpa only [splitBitsEquiv, QuantumCircuit.splitBitsEquiv_fst] using
              h (Fin.castAdd 1 k) hnot
          · intro h j hj
            by_cases hjn : j.val = n
            · exfalso
              have he0 : emb 0 = j := by apply Fin.ext; exact hjn.symm
              exact hj ⟨0, he0⟩
            · have hk := congrFun h ⟨j.val, by omega⟩
              have hjcast : Fin.castAdd 1 ⟨j.val, by omega⟩ = j := Fin.ext rfl
              simpa only [splitBitsEquiv, QuantumCircuit.splitBitsEquiv_fst, hjcast] using hk
        have hcomp : ∀ z : Fin (n + 1) → Bool, z ∘ emb = (splitBitsEquiv n 1 z).2 := by
          intro z; ext i; rw [Subsingleton.elim i 0]
          rw [splitBitsEquiv, QuantumCircuit.splitBitsEquiv_snd]
          change z ⟨n, Nat.lt_succ_self n⟩ = z (Fin.natAdd n 0)
          rfl
        rw [hcomp y, hcomp x]
        exact if_congr hcond rfl rfl
      change (∑ b, (∑ a, (U : Matrix _ _ ℂ) p a * M a b) *
          star ((U : Matrix _ _ ℂ) q b)) = _
      simp_rw [hU_apply]
      let e := splitBitsEquiv n 1
      rw [Fintype.sum_equiv e
        (fun x => (∑ a, (if (e p).1 = (e a).1 then
            (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (e p).2 (e a).2 else 0) * M a x) *
          star (if (e q).1 = (e x).1 then
            (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (e q).2 (e x).2 else 0))
        (fun bx => (∑ a, (if (e p).1 = (e a).1 then
            (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (e p).2 (e a).2 else 0) *
              M a (e.symm bx)) *
          star (if (e q).1 = bx.1 then
            (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (e q).2 bx.2 else 0))
        (fun x => by simp)]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (e q).1]
      · simp only [ite_true]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        congr 1
        rw [Fintype.sum_equiv e
          (fun a => (if (e p).1 = (e a).1 then
              (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (e p).2 (e a).2 else 0) *
              M a (e.symm ((e q).1, b₂)))
          (fun ax => (if (e p).1 = ax.1 then
              (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (e p).2 ax.2 else 0) *
              M (e.symm ax) (e.symm ((e q).1, b₂)))
          (fun a => by simp)]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (e p).1]
        · simp only [ite_true]
          rfl
        · intro a₁ _ ha₁
          refine Finset.sum_eq_zero fun a₂ _ => by simp [Ne.symm ha₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b₁ _ hb₁
        refine Finset.sum_eq_zero fun b₂ _ => by simp [Ne.symm hb₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    apply CPTPChannel.ext
    ext M i j
    rw [CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, hflip_eq]
    simp only [eval, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
      CPTPChannel.partialTraceRight_toLinearMap]
    have hre : ∀ K : Matrix ((Fin n → Bool) × (Fin 1 → Bool))
        ((Fin n → Bool) × (Fin 1 → Bool)) ℂ,
        (CPTPChannel.reindex (splitBitsEquiv n 1)).toLinearMap
          ((CPTPChannel.reindex (splitBitsEquiv n 1).symm).toLinearMap K) = K := fun K => by
      ext a b
      simp [CPTPChannel.reindex_toLinearMap_apply]
    rw [hre]
    have hunit : (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᴴ *
        (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp Gate.not.2
    let N : Matrix ((Fin n → Bool) × (Fin 1 → Bool)) ((Fin n → Bool) × (Fin 1 → Bool)) ℂ :=
      (CPTPChannel.reindex (splitBitsEquiv n 1)).toLinearMap M
    have honRight : (CPTPChannel.onRight (Fin n → Bool)
        (CPTPChannel.ofUnitary Gate.not)).toLinearMap N =
        ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ
          (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) * N *
        ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ
          (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))ᴴ := by
      ext a b
      simp only [CPTPChannel.onRight_toLinearMap_apply, CPTPChannel.ofUnitary_toLinearMap,
        Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
        Matrix.of_apply, Fintype.sum_prod_type]
      symm
      rw [Finset.sum_eq_single b.1]
      · simp only [ite_true, one_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [Finset.sum_eq_single a.1]
        · simp
        · intro x _ hx; refine Finset.sum_eq_zero fun z _ => by simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    change partialTraceRight
        ((CPTPChannel.onRight (Fin n → Bool) (CPTPChannel.ofUnitary Gate.not)).toLinearMap N)
        i j = partialTraceRight N i j
    rw [honRight]
    have hpt := partialTraceRight_kraus {()} (fun _ => (Gate.not : Matrix _ _ ℂ))
      (by simpa using hunit) N
    simpa [Finset.sum_singleton] using congrFun (congrFun hpt i) j
  have htr_rep : (QProg.traceRight n 1).eval.comp (seq (List.replicate d flipLast)).eval =
      (QProg.traceRight n 1).eval := by
    induction d with
    | zero =>
      simp only [List.replicate_zero, seq, eval_id, CPTPChannel.comp_id]
    | succ k ih =>
      simp only [List.replicate_succ, seq, eval_comp]
      rw [← CPTPChannel.comp_assoc, ih, htr_flip]
  have htr_app : (QProg.traceRight n 1).eval.comp (QProg.appendZero n 1).eval =
      CPTPChannel.id := by
    apply CPTPChannel.ext
    ext M i j
    simp only [eval, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
      CPTPChannel.partialTraceRight_toLinearMap, CPTPChannel.appendAncilla_toLinearMap,
      CPTPChannel.reindex_toLinearMap_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      partialTraceRight_apply, kroneckerMap_apply, CPTPChannel.id_toLinearMap, LinearMap.id_apply]
    rw [← Finset.mul_sum]
    have htr1 : ∑ k : Fin 1 → Bool, (zeroState 1).mat k k = 1 := (zeroState 1).trace_eq_one
    rw [htr1, mul_one]
  simp only [padCost, eval_comp]
  rw [CPTPChannel.comp_assoc, ← CPTPChannel.comp_assoc (QProg.traceRight n 1).eval, htr_rep,
    ← CPTPChannel.comp_assoc (QProg.traceRight n 1).eval, htr_app, CPTPChannel.id_comp]


end QProg

end Papers.arxiv_2605_27647
