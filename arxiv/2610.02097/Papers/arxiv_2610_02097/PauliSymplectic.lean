module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunta Takahashi, Zhi Li, Beni Yoshida, "A
   No-Go Theorem for Order-Two Clifford Electric-Magnetic Duality", arXiv:2610.02097 (v2),
   https://arxiv.org/abs/2610.02097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.InformationTheory.QuantumCode.PauliStabilizer
import Mathlib.Tactic.Ring

/-! # Multi-Qudit Pauli Symplectic Formalism, Clifford Group, CSS Permutations, and Bowtie Gates
Multi-qudit `ZMod N` Pauli symplectic algebra, Clifford unitary action, CSS basis-change
permutation unitaries, and generalized Clifford bowtie gates `U_{\bowtie}(P)`. -/

public section
namespace Papers.arxiv_2610_02097
open Matrix WeylHeisenberg

private lemma norm_rootOfUnity {N : ℕ} (a : ZMod N) : ‖rootOfUnity a‖ = 1 := by
  rw [rootOfUnity_def, show 2 * Real.pi * Complex.I * (a.val : ℂ) / (N : ℂ) =
    ((2 * Real.pi * (a.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
private lemma rootOfUnity_ne_zero {N : ℕ} (a : ZMod N) : rootOfUnity a ≠ 0 :=
  rootOfUnity_def _ ▸ Complex.exp_ne_zero _

/-! ### 1. Multi-qudit `ZMod N` Pauli operators and symplectic algebra -/
section MultiQuditPauliZX
variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- Standard `ZMod N`-valued symplectic form `z₁ ⬝ᵥ x₂ - x₁ ⬝ᵥ z₂`. -/
def symplecticForm (z₁ x₁ z₂ x₂ : ι → ZMod N) : ZMod N := z₁ ⬝ᵥ x₂ - x₁ ⬝ᵥ z₂
/-- Definitional expansion of `symplecticForm`. -/
theorem symplecticForm_def (z₁ x₁ z₂ x₂ : ι → ZMod N) :
    symplecticForm z₁ x₁ z₂ x₂ = z₁ ⬝ᵥ x₂ - x₁ ⬝ᵥ z₂ := by rfl
/-- Left zero identity for `symplecticForm`. -/
@[simp] theorem symplecticForm_zero_left (z₂ x₂ : ι → ZMod N) :
    symplecticForm 0 0 z₂ x₂ = 0 := by simp [symplecticForm_def]
/-- Right zero identity for `symplecticForm`. -/
@[simp] theorem symplecticForm_zero_right (z₁ x₁ : ι → ZMod N) :
    symplecticForm z₁ x₁ 0 0 = 0 := by simp [symplecticForm_def]
/-- Self-pairing vanishes for `symplecticForm`. -/
@[simp] theorem symplecticForm_self (z x : ι → ZMod N) :
    symplecticForm z x z x = 0 := by rw [symplecticForm_def, dotProduct_comm x z, sub_self]
/-- Antisymmetry of `symplecticForm`. -/
theorem symplecticForm_comm (z₁ x₁ z₂ x₂ : ι → ZMod N) : symplecticForm z₁ x₁ z₂ x₂ =
    -symplecticForm z₂ x₂ z₁ x₁ := by
  simp only [symplecticForm_def, dotProduct_comm z₁ x₂, dotProduct_comm x₁ z₂]; ring
/-- Left additivity of `symplecticForm`. -/
theorem symplecticForm_add_left (z₁ x₁ z₁' x₁' z₂ x₂ : ι → ZMod N) :
    symplecticForm (z₁ + z₁') (x₁ + x₁') z₂ x₂ = symplecticForm z₁ x₁ z₂ x₂ +
      symplecticForm z₁' x₁' z₂ x₂ := by simp only [symplecticForm_def, add_dotProduct]; ring
/-- Right additivity of `symplecticForm`. -/
theorem symplecticForm_add_right (z₁ x₁ z₂ x₂ z₂' x₂' : ι → ZMod N) :
    symplecticForm z₁ x₁ (z₂ + z₂') (x₂ + x₂') = symplecticForm z₁ x₁ z₂ x₂ +
      symplecticForm z₁ x₁ z₂' x₂' := by simp only [symplecticForm_def, dotProduct_add]; ring
/-- Left scalar linearity of `symplecticForm`. -/
theorem symplecticForm_smul_left (r : ZMod N) (z₁ x₁ z₂ x₂ : ι → ZMod N) :
    symplecticForm (r • z₁) (r • x₁) z₂ x₂ = r * symplecticForm z₁ x₁ z₂ x₂ := by
  simp only [symplecticForm_def, smul_dotProduct, smul_eq_mul]; ring
/-- Right scalar linearity of `symplecticForm`. -/
theorem symplecticForm_smul_right (r : ZMod N) (z₁ x₁ z₂ x₂ : ι → ZMod N) :
    symplecticForm z₁ x₁ (r • z₂) (r • x₂) = r * symplecticForm z₁ x₁ z₂ x₂ := by
  simp only [symplecticForm_def, dotProduct_smul, smul_eq_mul]; ring
/-- Left negation of `symplecticForm`. -/
theorem symplecticForm_neg_left (z₁ x₁ z₂ x₂ : ι → ZMod N) : symplecticForm (-z₁) (-x₁) z₂ x₂ =
    -symplecticForm z₁ x₁ z₂ x₂ := by simp only [symplecticForm_def, neg_dotProduct]; ring
/-- Right negation of `symplecticForm`. -/
theorem symplecticForm_neg_right (z₁ x₁ z₂ x₂ : ι → ZMod N) : symplecticForm z₁ x₁ (-z₂) (-x₂) =
    -symplecticForm z₁ x₁ z₂ x₂ := by simp only [symplecticForm_def, dotProduct_neg]; ring
/-- Nondegeneracy of `symplecticForm` over `ZMod N`. -/
theorem symplecticForm_nondegenerate {z₁ x₁ : ι → ZMod N}
    (h : ∀ z₂ x₂ : ι → ZMod N, symplecticForm z₁ x₁ z₂ x₂ = 0) : z₁ = 0 ∧ x₁ = 0 := by
  classical
  exact ⟨funext fun e ↦ by simpa [symplecticForm_def] using h 0 (Pi.single e 1),
    funext fun e ↦ by simpa [symplecticForm_def] using h (Pi.single e 1) 0⟩

section NonzeroModulus
variable [NeZero N]

/-- Multi-qudit `Z`-type Pauli operator `Z(z) = ⨂ e, Z_e^{z e}` on `ι → ZMod N`. -/
noncomputable def quditZ (z : ι → ZMod N) : Matrix (ι → ZMod N) (ι → ZMod N) ℂ :=
  Matrix.piKronecker fun e ↦ Matrix.quditPhase N ^ (z e).val
/-- Definitional expansion of `quditZ`. -/
theorem quditZ_def (z : ι → ZMod N) :
    quditZ z = Matrix.piKronecker fun e ↦ Matrix.quditPhase N ^ (z e).val := by rfl
/-- Multi-qudit `X`-type Pauli operator `X(x) = ⨂ e, X_e^{x e}` on `ι → ZMod N`. -/
noncomputable def quditX (x : ι → ZMod N) : Matrix (ι → ZMod N) (ι → ZMod N) ℂ :=
  Matrix.piKronecker fun e ↦ Matrix.quditShift N ^ (x e).val
/-- Definitional expansion of `quditX`. -/
theorem quditX_def (x : ι → ZMod N) :
    quditX x = Matrix.piKronecker fun e ↦ Matrix.quditShift N ^ (x e).val := by rfl
/-- Multi-qudit Pauli operator `P(z, x) = Z(z) * X(x)` on `ι → ZMod N`. -/
noncomputable def pauliZX [DecidableEq ι] (z x : ι → ZMod N) :
    Matrix (ι → ZMod N) (ι → ZMod N) ℂ := quditZ z * quditX x
/-- Definitional expansion of `pauliZX`. -/
theorem pauliZX_def [DecidableEq ι] (z x : ι → ZMod N) :
    pauliZX z x = quditZ z * quditX x := by rfl
/-- Entrywise evaluation of `quditZ`. -/
@[simp, grind =] theorem quditZ_apply (z q' q : ι → ZMod N) :
    quditZ z q' q = if q' = q then WeylHeisenberg.rootOfUnity (∑ e, z e * q e) else 0 := by
  classical
  rw [quditZ_def, piKronecker_apply]; by_cases hq : q' = q
  · subst hq; simp [quditPhase_pow_apply, rootOfUnity_prod]
  · obtain ⟨e, he⟩ := Function.ne_iff.mp hq
    simp only [hq, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [quditPhase_pow_apply, he])
/-- Entrywise evaluation of `quditX`. -/
@[simp, grind =] theorem quditX_apply (x q' q : ι → ZMod N) :
    quditX x q' q = if q' = q + x then 1 else 0 := by
  classical
  rw [quditX_def, piKronecker_apply]; by_cases hq : q' = q + x
  · subst hq; simp [quditShift_pow_apply]
  · obtain ⟨e, he⟩ := Function.ne_iff.mp hq
    simp only [hq, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ e)
      (by simp [quditShift_pow_apply, show q' e ≠ q e + x e from he])
/-- Identity law for `quditZ`. -/
@[simp] theorem quditZ_zero : quditZ (0 : ι → ZMod N) = 1 := by ext q' q; simp [Matrix.one_apply]
/-- Identity law for `quditX`. -/
@[simp] theorem quditX_zero : quditX (0 : ι → ZMod N) = 1 := by ext q' q; simp [Matrix.one_apply]
/-- Multiplication law for `quditZ`. -/
theorem quditZ_mul [DecidableEq ι] (z₁ z₂ : ι → ZMod N) :
    quditZ z₁ * quditZ z₂ = quditZ (z₁ + z₂) := by
  ext q' q; rw [Matrix.mul_apply, Finset.sum_eq_single q (fun r _ hr ↦ by simp [hr]) (by simp)]
  by_cases h : q' = q
  · subst h; simp [← rootOfUnity_add, add_mul, Finset.sum_add_distrib]
  · simp [h]
/-- Multiplication law for `quditX`. -/
theorem quditX_mul [DecidableEq ι] (x₁ x₂ : ι → ZMod N) :
    quditX x₁ * quditX x₂ = quditX (x₁ + x₂) := by
  ext q' q; rw [Matrix.mul_apply, Finset.sum_eq_single (q + x₂)
    (fun r _ hr ↦ by simp [hr]) (by simp)]; simp [add_assoc, add_comm x₁ x₂]
/-- Conjugate transpose of `quditZ`. -/
@[simp] theorem quditZ_conjTranspose (z : ι → ZMod N) : (quditZ z)ᴴ = quditZ (-z) := by
  ext q' q; rw [Matrix.conjTranspose_apply, quditZ_apply, quditZ_apply]; by_cases h : q = q'
  · subst h; simp [rootOfUnity_star, neg_mul, Finset.sum_neg_distrib]
  · simp [h, Ne.symm h]
/-- Conjugate transpose of `quditX`. -/
@[simp] theorem quditX_conjTranspose (x : ι → ZMod N) : (quditX x)ᴴ = quditX (-x) := by
  ext q' q; rw [Matrix.conjTranspose_apply, quditX_apply, quditX_apply]
  have hiff : q = q' + x ↔ q' = q + -x :=
    ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · simp
/-- Commutation relation between `quditX` and `quditZ`. -/
theorem quditX_mul_quditZ [DecidableEq ι] (x z : ι → ZMod N) :
    quditX x * quditZ z = WeylHeisenberg.rootOfUnity (-(x ⬝ᵥ z)) • (quditZ z * quditX x) := by
  ext q' q; rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single q (fun r _ hr ↦ by simp [hr]) (by simp),
    Finset.sum_eq_single q' (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp)]
  simp only [quditX_apply, quditZ_apply, ↓reduceIte, smul_eq_mul]; split_ifs with h
  · subst h; simp only [one_mul, mul_one, ← rootOfUnity_add]; congr 1
    simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun e _ ↦ mul_comm (z e) (x e)]; ring
  · simp
/-- Expresses `pauliZX z x` via `Matrix.piKronecker` of `Matrix.weylHeisenberg (x e) (z e)`. -/
theorem pauliZX_eq_smul_piKronecker_weylHeisenberg [DecidableEq ι] (z x : ι → ZMod N) :
    pauliZX z x = WeylHeisenberg.rootOfUnity (∑ e, z e * x e) •
      Matrix.piKronecker fun e ↦ Matrix.weylHeisenberg (x e) (z e) := by
  rw [pauliZX_def, quditZ_def, quditX_def, piKronecker_mul]
  simp_rw [show ∀ e : ι, quditPhase N ^ (z e).val * quditShift N ^ (x e).val =
      rootOfUnity (z e * x e) • weylHeisenberg (x e) (z e) from fun e ↦ by
    rw [show quditPhase N ^ (z e).val = weylHeisenberg 0 (z e) by simp [weylHeisenberg_def],
      show quditShift N ^ (x e).val = weylHeisenberg (x e) 0 by simp [weylHeisenberg_def],
      weylHeisenberg_mul, zero_add, add_zero, mul_comm (x e) (z e)]]
  rw [show (piKronecker fun e ↦ rootOfUnity (z e * x e) • weylHeisenberg (x e) (z e)) =
      (∏ e, rootOfUnity (z e * x e)) • piKronecker fun e ↦ weylHeisenberg (x e) (z e) by
    ext q' q; simp only [Matrix.piKronecker_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.prod_mul_distrib], rootOfUnity_prod]
/-- Identity law `pauliZX 0 0 = 1`. -/
theorem pauliZX_zero_zero [DecidableEq ι] :
    pauliZX (0 : ι → ZMod N) 0 = 1 := by rw [pauliZX_def, quditZ_zero, quditX_zero, mul_one]
/-- Specialization `pauliZX z 0 = quditZ z`. -/
@[simp] theorem pauliZX_zero_right [DecidableEq ι] (z : ι → ZMod N) :
    pauliZX z 0 = quditZ z := by rw [pauliZX_def, quditX_zero, mul_one]
/-- Specialization `pauliZX 0 x = quditX x`. -/
@[simp] theorem pauliZX_zero_left [DecidableEq ι] (x : ι → ZMod N) :
    pauliZX 0 x = quditX x := by rw [pauliZX_def, quditZ_zero, one_mul]
/-- Entrywise evaluation of `pauliZX z x`. -/
@[simp, grind =] theorem pauliZX_apply [DecidableEq ι] (z x q' q : ι → ZMod N) : pauliZX z x q' q =
    if q' = q + x then WeylHeisenberg.rootOfUnity (∑ e, z e * (q e + x e)) else 0 := by
  rw [pauliZX_def, Matrix.mul_apply, Finset.sum_eq_single q' (fun r _ hr ↦ by simp [Ne.symm hr])
    (by simp)]; simp only [quditZ_apply, quditX_apply, ↓reduceIte]; split_ifs with h <;> simp [h]
/-- Action of `pauliZX z x` on a computational basis vector. -/
theorem pauliZX_mulVec_basis [DecidableEq ι] (z x q : ι → ZMod N) :
    (pauliZX z x) *ᵥ (fun r ↦ if r = q then (1 : ℂ) else 0) = WeylHeisenberg.rootOfUnity
      (∑ e, z e * (q e + x e)) • (fun r ↦ if r = q + x then (1 : ℂ) else 0) := by
  ext r; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single q (fun s _ hs ↦ by simp [hs])
    (by simp)]; simp only [pauliZX_apply, ↓reduceIte, mul_one, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp
/-- Product law for `pauliZX` operators. -/
theorem pauliZX_mul [DecidableEq ι] (z₁ x₁ z₂ x₂ : ι → ZMod N) : pauliZX z₁ x₁ * pauliZX z₂ x₂ =
    WeylHeisenberg.rootOfUnity (-(x₁ ⬝ᵥ z₂)) • pauliZX (z₁ + z₂) (x₁ + x₂) := by
  rw [pauliZX_def, pauliZX_def]
  calc quditZ z₁ * quditX x₁ * (quditZ z₂ * quditX x₂)
      = quditZ z₁ * ((quditX x₁ * quditZ z₂) * quditX x₂) := by simp only [Matrix.mul_assoc]
    _ = rootOfUnity (-(x₁ ⬝ᵥ z₂)) • ((quditZ z₁ * quditZ z₂) * (quditX x₁ * quditX x₂)) := by
        rw [quditX_mul_quditZ, smul_mul_assoc, mul_smul_comm]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [quditZ_mul, quditX_mul, pauliZX_def]
/-- Symplectic commutation relation for `pauliZX` operators. -/
theorem pauliZX_mul_comm [DecidableEq ι] (z₁ x₁ z₂ x₂ : ι → ZMod N) :
    pauliZX z₁ x₁ * pauliZX z₂ x₂ = WeylHeisenberg.rootOfUnity (symplecticForm z₁ x₁ z₂ x₂) •
      (pauliZX z₂ x₂ * pauliZX z₁ x₁) := by
  rw [pauliZX_mul, pauliZX_mul, smul_smul, ← rootOfUnity_add, add_comm z₂ z₁, add_comm x₂ x₁,
    symplecticForm_def, dotProduct_comm x₂ z₁]; congr 2; ring
/-- Conjugate transpose of `pauliZX z x`. -/
theorem pauliZX_conjTranspose [DecidableEq ι] (z x : ι → ZMod N) :
    (pauliZX z x)ᴴ = WeylHeisenberg.rootOfUnity (-(z ⬝ᵥ x)) • pauliZX (-z) (-x) := by
  rw [pauliZX_def, conjTranspose_mul, quditX_conjTranspose, quditZ_conjTranspose,
    quditX_mul_quditZ, pauliZX_def, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm x z]
/-- Left unitary inverse law for `pauliZX`. -/
@[simp] theorem pauliZX_conjTranspose_mul_self [DecidableEq ι] (z x : ι → ZMod N) :
    (pauliZX z x)ᴴ * pauliZX z x = 1 := by
  rw [pauliZX_conjTranspose, smul_mul_assoc, pauliZX_mul, smul_smul, ← rootOfUnity_add,
    neg_dotProduct, neg_add_cancel, neg_add_cancel, pauliZX_zero_zero, dotProduct_comm x z,
    neg_neg, neg_add_cancel, rootOfUnity_zero, one_smul]
/-- Right unitary inverse law for `pauliZX`. -/
@[simp] theorem pauliZX_mul_conjTranspose_self [DecidableEq ι] (z x : ι → ZMod N) :
    pauliZX z x * (pauliZX z x)ᴴ = 1 := by
  rw [pauliZX_conjTranspose, mul_smul_comm, pauliZX_mul, smul_smul, ← rootOfUnity_add,
    dotProduct_neg, add_neg_cancel, add_neg_cancel, pauliZX_zero_zero, neg_neg,
    dotProduct_comm x z, neg_add_cancel, rootOfUnity_zero, one_smul]
/-- Every `pauliZX z x` operator belongs to `Matrix.unitaryGroup (ι → ZMod N) ℂ`. -/
theorem pauliZX_mem_unitaryGroup [DecidableEq ι] (z x : ι → ZMod N) :
    pauliZX z x ∈ Matrix.unitaryGroup (ι → ZMod N) ℂ :=
  mem_unitaryGroup_iff.mpr (pauliZX_mul_conjTranspose_self z x)
/-- Bundled unitary `pauliZX z x` in `Matrix.unitaryGroup (ι → ZMod N) ℂ`. -/
noncomputable def pauliZXUnitary [DecidableEq ι] (z x : ι → ZMod N) :
    Matrix.unitaryGroup (ι → ZMod N) ℂ := ⟨pauliZX z x, pauliZX_mem_unitaryGroup z x⟩
/-- Coercion of `pauliZXUnitary` to `Matrix`. -/
@[simp] theorem pauliZXUnitary_coe [DecidableEq ι] (z x : ι → ZMod N) :
    (pauliZXUnitary z x).1 = pauliZX z x := by rfl
/-- Power formula for `pauliZX z x`. -/
theorem pauliZX_pow_eq_smul [DecidableEq ι] (z x : ι → ZMod N) (k : ℕ) : (pauliZX z x) ^ k =
    WeylHeisenberg.rootOfUnity (-((k * (k - 1) / 2 : ℕ) : ZMod N) * (z ⬝ᵥ x)) •
      pauliZX ((k : ZMod N) • z) ((k : ZMod N) • x) := by
  induction k with | zero => simp | succ k ih =>
    have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      rcases k with _ | k; · simp
      rw [Nat.add_sub_cancel, show (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
        Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    rw [pow_succ, ih, smul_mul_assoc, pauliZX_mul, smul_smul, ← rootOfUnity_add,
      Nat.add_sub_cancel, htri, show ((k : ZMod N) • x) ⬝ᵥ z = (k : ZMod N) * (z ⬝ᵥ x) by
        rw [smul_dotProduct, smul_eq_mul, dotProduct_comm],
      show (k : ZMod N) • z + z = ((k + 1 : ℕ) : ZMod N) • z from funext fun _ ↦ by simp [add_mul],
      show (k : ZMod N) • x + x = ((k + 1 : ℕ) : ZMod N) • x from funext fun _ ↦ by simp [add_mul]]
    congr 2; push_cast; ring
/-- The `N`-th power of `pauliZX z x` is a phase multiple of the identity. -/
theorem pauliZX_pow_N_phase [DecidableEq ι] (z x : ι → ZMod N) : (pauliZX z x) ^ N =
    WeylHeisenberg.rootOfUnity (-((N * (N - 1) / 2 : ℕ) : ZMod N) * (z ⬝ᵥ x)) • 1 := by
  simp only [pauliZX_pow_eq_smul, ZMod.natCast_self, zero_smul, pauliZX_zero_zero]
/-- For odd `N`, every `pauliZX z x` satisfies `(pauliZX z x) ^ N = 1`. -/
theorem pauliZX_pow_N_eq_one_of_odd [DecidableEq ι] (hN : Odd N) (z x : ι → ZMod N) :
    (pauliZX z x) ^ N = 1 := by
  obtain ⟨s, rfl⟩ := hN
  rw [pauliZX_pow_N_phase, show (2 * s + 1) * (2 * s + 1 - 1) / 2 = (2 * s + 1) * s by
      rw [Nat.add_sub_cancel, show (2 * s + 1) * (2 * s) = 2 * ((2 * s + 1) * s) by ring,
        Nat.mul_div_right _ (by omega : 0 < 2)],
    Nat.cast_mul, ZMod.natCast_self, zero_mul, neg_zero, zero_mul, rootOfUnity_zero, one_smul]
/-- For even `N`, `(pauliZX z x) ^ N = (-1 : ℂ) ^ (z ⬝ᵥ x).val • 1`. -/
theorem pauliZX_pow_N_of_even [DecidableEq ι] (hN : Even N) (z x : ι → ZMod N) :
    (pauliZX z x) ^ N = (-1 : ℂ) ^ (z ⬝ᵥ x).val • 1 := by
  obtain ⟨s, rfl⟩ := hN; rcases s with _ | s; · exact absurd rfl (NeZero.ne 0)
  have hsC : ((s + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [pauliZX_pow_N_phase, show (s + 1 + (s + 1)) * (s + 1 + (s + 1) - 1) / 2 =
      (s + 1) * (2 * s + 1) by rw [show s + 1 + (s + 1) - 1 = 2 * s + 1 by omega,
        show (s + 1 + (s + 1)) * (2 * s + 1) = 2 * ((s + 1) * (2 * s + 1)) by ring,
        Nat.mul_div_right _ (by omega : 0 < 2)],
    show -(((s + 1) * (2 * s + 1) : ℕ) : ZMod (s + 1 + (s + 1))) = ((s + 1 : ℕ) : ZMod _) from
      neg_eq_iff_add_eq_zero.mpr <| by rw [← Nat.cast_add, show (s + 1) * (2 * s + 1) + (s + 1) =
        (s + 1 + (s + 1)) * (s + 1) by ring, Nat.cast_mul, ZMod.natCast_self, zero_mul],
    show ((s + 1 : ℕ) : ZMod _) * (z ⬝ᵥ x) = ((z ⬝ᵥ x).val : ZMod _) * ((s + 1 : ℕ) : ZMod _) by
      rw [ZMod.natCast_zmod_val, mul_comm], ← rootOfUnity_pow,
    show rootOfUnity ((s + 1 : ℕ) : ZMod (s + 1 + (s + 1))) = -1 by
      rw [rootOfUnity_def, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : s + 1 < s + 1 + (s + 1)),
        show 2 * Real.pi * Complex.I * ((s + 1 : ℕ) : ℂ) / ((s + 1 + (s + 1) : ℕ) : ℂ) =
          Real.pi * Complex.I by push_cast; field_simp [hsC]; ring, Complex.exp_pi_mul_I]]
/-- Matrix trace of `pauliZX z x`. -/
theorem trace_pauliZX [DecidableEq ι] (z x : ι → ZMod N) :
    (pauliZX z x).trace = if z = 0 ∧ x = 0 then ((N ^ Fintype.card ι : ℕ) : ℂ) else 0 := by
  rw [pauliZX_eq_smul_piKronecker_weylHeisenberg, trace_smul, trace_piKronecker]
  simp_rw [trace_weylHeisenberg, smul_eq_mul]; by_cases hzx : z = 0 ∧ x = 0
  · rcases hzx with ⟨rfl, rfl⟩; simp [Finset.prod_const]
  · obtain ⟨e, he⟩ := not_forall.mp fun (hall : ∀ e, x e = 0 ∧ z e = 0) ↦
      hzx ⟨funext fun e ↦ (hall e).2, funext fun e ↦ (hall e).1⟩
    simp only [hzx, ↓reduceIte]
    rw [Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he]), mul_zero]
/-- Hilbert-Schmidt trace orthogonality of `pauliZX` operators. -/
theorem trace_conjTranspose_pauliZX_mul [DecidableEq ι] (z₁ x₁ z₂ x₂ : ι → ZMod N) :
    ((pauliZX z₁ x₁)ᴴ * pauliZX z₂ x₂).trace =
      if z₁ = z₂ ∧ x₁ = x₂ then ((N ^ Fintype.card ι : ℕ) : ℂ) else 0 := by
  rw [pauliZX_conjTranspose, smul_mul_assoc, pauliZX_mul, smul_smul, ← rootOfUnity_add,
    trace_smul, trace_pauliZX, smul_eq_mul]
  have hiff : (-z₁ + z₂ = 0 ∧ -x₁ + x₂ = 0) ↔ (z₁ = z₂ ∧ x₁ = x₂) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination -h1, by linear_combination -h2⟩,
     fun ⟨h1, h2⟩ ↦ ⟨by subst h1; simp, by subst h2; simp⟩⟩
  by_cases h : z₁ = z₂ ∧ x₁ = x₂
  · rcases h with ⟨rfl, rfl⟩; simp [dotProduct_comm x₁ z₁]
  · simp [mt hiff.mp h, h]
/-- Uniqueness of phase and symplectic label `(z, x)` for nonzero multiples of `pauliZX z x`. -/
theorem pauliZX_injective_up_to_phase [DecidableEq ι] (z₁ x₁ z₂ x₂ : ι → ZMod N) {c₁ c₂ : ℂ}
    (h : c₁ • pauliZX z₁ x₁ = c₂ • pauliZX z₂ x₂) (hc₁ : c₁ ≠ 0) :
    c₁ = c₂ ∧ z₁ = z₂ ∧ x₁ = x₂ := by
  have htr := congrArg (fun M ↦ ((pauliZX z₁ x₁)ᴴ * M).trace) h
  simp only [mul_smul_comm, trace_smul, pauliZX_conjTranspose_mul_self, trace_one, Fintype.card_fun,
    ZMod.card, trace_conjTranspose_pauliZX_mul, smul_eq_mul] at htr
  have hdim : ((N ^ Fintype.card ι : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne N))
  have hzx : z₁ = z₂ ∧ x₁ = x₂ := by
    by_contra hne; simp only [hne, ↓reduceIte, mul_zero] at htr; exact mul_ne_zero hc₁ hdim htr
  rcases hzx with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte] at htr
  exact ⟨mul_right_cancel₀ hdim htr, rfl, rfl⟩
/-- If two unitaries on a nonempty finite index type differ by `c : ℂ`, then `‖c‖ = 1`. -/
theorem norm_eq_one_of_unitary_smul {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {U V : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ)
    (hV : V ∈ Matrix.unitaryGroup α ℂ) {c : ℂ} (h : U = c • V) : ‖c‖ = 1 := by
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hVV : V * Vᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV
  have h1 : (c * star c) • (1 : Matrix α α ℂ) = 1 := calc
    (c * star c) • (1 : Matrix α α ℂ) = (c * star c) • (V * Vᴴ) := by rw [hVV]
    _ = (c • V) * (star c • Vᴴ) := (smul_mul_smul_comm c V (star c) Vᴴ).symm
    _ = 1 := by rw [← conjTranspose_smul, ← h, hUU]
  obtain ⟨a⟩ := ‹Nonempty α›; have ha := congr_fun₂ h1 a a
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at ha
  have hnsq : (‖c‖ : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; exact ha
  exact (sq_eq_one_iff.mp (by exact_mod_cast hnsq)).resolve_right (by linarith [norm_nonneg c])
/-- A matrix on `ι → ZMod N` commutes with every single-site `Z_e` and `X_e` iff it is scalar. -/
theorem commute_all_pauliZX_iff_prop_one [DecidableEq ι]
    (M : Matrix (ι → ZMod N) (ι → ZMod N) ℂ) : (∀ e : ι, Commute M (pauliZX (Pi.single e 1) 0) ∧
      Commute M (pauliZX 0 (Pi.single e 1))) ↔ ∃ c : ℂ, M = c • 1 := by
  refine ⟨fun hcomm ↦ ⟨M 0 0, ?_⟩, fun ⟨c, hc⟩ _ ↦ by
    subst hc; exact ⟨(Commute.one_left _).smul_left c, (Commute.one_left _).smul_left c⟩⟩
  have hZ_off {q' q : ι → ZMod N} (hM : M q' q ≠ 0) : q' = q := by
    ext e; have hc := congr_fun₂ (hcomm e).1.eq q' q
    rw [pauliZX_zero_right, Matrix.mul_apply, Finset.sum_eq_single q (fun r _ hr ↦ by simp [hr])
      (by simp), Matrix.mul_apply, Finset.sum_eq_single q' (fun r _ hr ↦ by simp [Ne.symm hr])
      (by simp)] at hc
    simp only [quditZ_apply, ↓reduceIte, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ] at hc
    rw [mul_comm (rootOfUnity (q' e))] at hc
    exact (rootOfUnity_injective (mul_left_cancel₀ hM hc)).symm
  have hX_step (e : ι) (q : ι → ZMod N) : M (q + Pi.single e 1) (q + Pi.single e 1) = M q q := by
    have hc := congr_fun₂ (hcomm e).2.eq (q + Pi.single e 1) q
    rw [pauliZX_zero_left, Matrix.mul_apply, Finset.sum_eq_single (q + Pi.single e 1)
      (fun r _ hr ↦ by simp [hr]) (by simp), Matrix.mul_apply, Finset.sum_eq_single q
      (fun r _ hr ↦ by simp [show q + Pi.single e 1 ≠ r + Pi.single e 1 from
        fun h ↦ hr (add_right_cancel h).symm]) (by simp)] at hc; simpa using hc
  have hcoord (e : ι) (k : ℕ) (q : ι → ZMod N) :
      M (q + Pi.single e (k : ZMod N)) (q + Pi.single e (k : ZMod N)) = M q q := by
    induction k generalizing q with | zero => simp | succ k ih =>
      rw [show q + Pi.single e ((k + 1 : ℕ) : ZMod N) = (q + Pi.single e (k : ZMod N)) +
        Pi.single e 1 from funext fun j ↦ by by_cases hj : j = e <;> simp [hj, add_assoc],
        hX_step, ih]
  have hdiag (q : ι → ZMod N) : M q q = M 0 0 := by
    suffices ∀ s : Finset ι, M (∑ e ∈ s, Pi.single e (q e)) (∑ e ∈ s, Pi.single e (q e)) = M 0 0
      by simpa [Finset.univ_sum_single] using this Finset.univ
    intro s; induction s using Finset.induction_on with | empty => simp | insert e s he ih =>
      rw [Finset.sum_insert he, add_comm, ← ZMod.natCast_zmod_val (q e), hcoord, ih]
  ext q' q; by_cases hq : q' = q
  · subst hq; simp [hdiag q']
  · simp [hq, by_contra fun hne ↦ hq (hZ_off hne)]
end NonzeroModulus

section BinaryPauliBridge
/-- Bridge from `pauliZX` at `N = 2` to `Matrix.pauliOp` in `PauliStabilizer`. -/
theorem pauliZX_two_eq_smul_pauliOp [DecidableEq ι] (z x : ι → ZMod 2) :
    pauliZX z x = WeylHeisenberg.rootOfUnity (z ⬝ᵥ x) • Matrix.pauliOp x z := by
  rw [pauliZX_eq_smul_piKronecker_weylHeisenberg, pauliOp_def]; rfl
/-- Single-site `Z` bridge at `N = 2`. -/
theorem pauliZX_two_single_Z [DecidableEq ι] (e : ι) :
    pauliZX (Pi.single e (1 : ZMod 2)) 0 = Matrix.pauliOp 0 (Pi.single e 1) := by
  rw [pauliZX_two_eq_smul_pauliOp, dotProduct_zero, rootOfUnity_zero, one_smul]
/-- Single-site `X` bridge at `N = 2`. -/
theorem pauliZX_two_single_X [DecidableEq ι] (e : ι) :
    pauliZX 0 (Pi.single e (1 : ZMod 2)) = Matrix.pauliOp (Pi.single e 1) 0 := by
  rw [pauliZX_two_eq_smul_pauliOp, zero_dotProduct, rootOfUnity_zero, one_smul]
/-- Single-site `Z * X` bridge at `N = 2`. -/
theorem pauliZX_two_single_ZX [DecidableEq ι] (e : ι) : pauliZX (Pi.single e (1 : ZMod 2))
    (Pi.single e 1) = (-1 : ℂ) • Matrix.pauliOp (Pi.single e 1) (Pi.single e 1) := by
  rw [pauliZX_two_eq_smul_pauliOp, dotProduct_single, mul_one, Pi.single_eq_same,
    rootOfUnity_zmod_two_one]
/-- Single-qubit (`ι = Unit`) bridge from `pauliZX` to `Matrix.pauliZ`. -/
theorem pauliZX_two_unit_Z : (pauliZX (fun _ : Unit ↦ (1 : ZMod 2)) 0).submatrix
    (Equiv.funUnique Unit (ZMod 2)).symm (Equiv.funUnique Unit (ZMod 2)).symm = Matrix.pauliZ := by
  ext y x; rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) y with rfl | rfl <;>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x with rfl | rfl <;>
    simp [pauliZ_apply, Equiv.funUnique, rootOfUnity_zmod_two, funext_iff]
/-- Single-qubit (`ι = Unit`) bridge from `pauliZX` to `Matrix.pauliX`. -/
theorem pauliZX_two_unit_X : (pauliZX 0 (fun _ : Unit ↦ (1 : ZMod 2))).submatrix
    (Equiv.funUnique Unit (ZMod 2)).symm (Equiv.funUnique Unit (ZMod 2)).symm = Matrix.pauliX := by
  ext y x; rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) y with rfl | rfl <;>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x with rfl | rfl <;>
    simp [pauliX_apply, Equiv.funUnique, funext_iff]
/-- Single-qubit (`ι = Unit`) bridge from `pauliZX` to `Complex.I • Matrix.pauliY`. -/
theorem pauliZX_two_unit_ZX :
    (pauliZX (fun _ : Unit ↦ (1 : ZMod 2)) (fun _ : Unit ↦ (1 : ZMod 2))).submatrix
      (Equiv.funUnique Unit (ZMod 2)).symm (Equiv.funUnique Unit (ZMod 2)).symm =
      Complex.I • Matrix.pauliY := by
  ext y x; rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) y with rfl | rfl <;>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x with rfl | rfl <;>
    simp [pauliY_apply, Equiv.funUnique, rootOfUnity_zmod_two, ZMod.val_one, funext_iff,
      Complex.I_mul_I, show (1 + 1 : ZMod 2) = 0 from rfl]
end BinaryPauliBridge
end MultiQuditPauliZX

/-! ### 2. Proportionality to identity, `UpToPhase`, and Clifford unitaries -/
section ProportionalityAndClifford

/-- Predicate asserting that `M` is a scalar multiple of the identity matrix. -/
def IsProportionalToId {α : Type*} [DecidableEq α] (M : Matrix α α ℂ) : Prop := ∃ c : ℂ, M = c • 1
/-- Definitional expansion of `IsProportionalToId`. -/
theorem isProportionalToId_def {α : Type*} [DecidableEq α] (M : Matrix α α ℂ) :
    IsProportionalToId M ↔ ∃ c : ℂ, M = c • 1 := by rfl
/-- Equivalence relation asserting `A = c • B` for some unit-modulus phase `c : ℂ`. -/
def UpToPhase {α : Type*} (A B : Matrix α α ℂ) : Prop := ∃ c : ℂ, ‖c‖ = 1 ∧ A = c • B
/-- Definitional expansion of `UpToPhase`. -/
theorem upToPhase_def {α : Type*} (A B : Matrix α α ℂ) :
    UpToPhase A B ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ A = c • B := by rfl
/-- Reflexivity of `UpToPhase`. -/
theorem UpToPhase.refl {α : Type*} (A : Matrix α α ℂ) :
    UpToPhase A A := ⟨1, norm_one, (one_smul ℂ A).symm⟩
/-- Symmetry of `UpToPhase`. -/
theorem UpToPhase.symm {α : Type*} {A B : Matrix α α ℂ} (h : UpToPhase A B) : UpToPhase B A := by
  rcases h with ⟨c, hc, rfl⟩; exact ⟨c⁻¹, by simp [hc], by
    rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mp (by simp [hc])), one_smul]⟩
/-- Transitivity of `UpToPhase`. -/
theorem UpToPhase.trans {α : Type*} {A B C : Matrix α α ℂ} (h1 : UpToPhase A B)
    (h2 : UpToPhase B C) : UpToPhase A C := by
  rcases h1 with ⟨c₁, hc₁, rfl⟩; rcases h2 with ⟨c₂, hc₂, rfl⟩
  exact ⟨c₁ * c₂, by simp [hc₁, hc₂], smul_smul ..⟩
/-- Multiplicative compatibility of `UpToPhase`. -/
theorem UpToPhase.mul {α : Type*} [Fintype α] {A₁ B₁ A₂ B₂ : Matrix α α ℂ}
    (h1 : UpToPhase A₁ B₁) (h2 : UpToPhase A₂ B₂) : UpToPhase (A₁ * A₂) (B₁ * B₂) := by
  rcases h1 with ⟨c₁, hc₁, rfl⟩; rcases h2 with ⟨c₂, hc₂, rfl⟩
  exact ⟨c₁ * c₂, by simp [hc₁, hc₂], smul_mul_smul_comm ..⟩
/-- Conjugate-transpose compatibility of `UpToPhase`. -/
theorem UpToPhase.conjTranspose {α : Type*} {A B : Matrix α α ℂ} (h : UpToPhase A B) :
    UpToPhase Aᴴ Bᴴ := by
  rcases h with ⟨c, hc, rfl⟩; exact ⟨star c, by simpa using hc, conjTranspose_smul ..⟩
/-- Conjugation compatibility of `UpToPhase`. -/
theorem UpToPhase.conj {α : Type*} [Fintype α] {A B : Matrix α α ℂ} (U : Matrix α α ℂ)
    (h : UpToPhase A B) : UpToPhase (U * A * Uᴴ) (U * B * Uᴴ) := by
  rcases h with ⟨c, hc, rfl⟩; exact ⟨c, hc, by rw [mul_smul_comm, smul_mul_assoc]⟩
/-- Left unit-scalar scaling compatibility of `UpToPhase`. -/
theorem UpToPhase.smul_left {α : Type*} {A B : Matrix α α ℂ} {u : ℂ} (hu : ‖u‖ = 1)
    (h : UpToPhase A B) : UpToPhase (u • A) B := by
  rcases h with ⟨c, hc, rfl⟩; exact ⟨u * c, by simp [hu, hc], smul_smul ..⟩
/-- Right unit-scalar scaling compatibility of `UpToPhase`. -/
theorem UpToPhase.smul_right {α : Type*} {A B : Matrix α α ℂ} {u : ℂ} (hu : ‖u‖ = 1)
    (h : UpToPhase A B) : UpToPhase A (u • B) := (h.symm.smul_left hu).symm
/-- Natural-power compatibility of `UpToPhase`. -/
theorem UpToPhase.pow {α : Type*} [Fintype α] [DecidableEq α] {A B : Matrix α α ℂ}
    (h : UpToPhase A B) (k : ℕ) : UpToPhase (A ^ k) (B ^ k) := by
  rcases h with ⟨c, hc, rfl⟩; exact ⟨c ^ k, by simp [hc], smul_pow ..⟩
/-- For a unitary matrix on a nonempty finite type, `UpToPhase U.1 1 ↔ IsProportionalToId U.1`. -/
theorem upToPhase_one_iff_isProportionalToId {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (U : Matrix.unitaryGroup α ℂ) : UpToPhase U.1 1 ↔ IsProportionalToId U.1 :=
  ⟨fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, norm_eq_one_of_unitary_smul U.2 (one_mem _) hc, hc⟩⟩

section CliffordGroup
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]

private lemma unitary_conjTranspose_mul_self (U : unitaryGroup (ι → ZMod N) ℂ) :
    U.1ᴴ * U.1 = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.2
private lemma unitary_mul_conjTranspose_self (U : unitaryGroup (ι → ZMod N) ℂ) :
    U.1 * U.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.2
private lemma unitary_conj_mul (U : unitaryGroup (ι → ZMod N) ℂ)
    (A B : Matrix (ι → ZMod N) (ι → ZMod N) ℂ) :
    U.1 * (A * B) * U.1ᴴ = (U.1 * A * U.1ᴴ) * (U.1 * B * U.1ᴴ) := by
  rw [show (U.1 * A * U.1ᴴ) * (U.1 * B * U.1ᴴ) = U.1 * A * (U.1ᴴ * U.1) * B * U.1ᴴ by
    simp only [Matrix.mul_assoc], unitary_conjTranspose_mul_self, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
private lemma unitary_conj_pow (U : unitaryGroup (ι → ZMod N) ℂ)
    (A : Matrix (ι → ZMod N) (ι → ZMod N) ℂ) (k : ℕ) :
    U.1 * A ^ k * U.1ᴴ = (U.1 * A * U.1ᴴ) ^ k := by
  induction k with | zero => simp [unitary_mul_conjTranspose_self] | succ k ih =>
    rw [pow_succ, unitary_conj_mul, ih, pow_succ]

/-- Predicate asserting that a unitary `U` maps every single-site `Z_e` and `X_e` operator under
conjugation to a phase multiple of some `pauliZX z x`. -/
def IsClifford (U : Matrix.unitaryGroup (ι → ZMod N) ℂ) : Prop := ∀ e : ι,
    (∃ c : ℂ, ∃ z x, ‖c‖ = 1 ∧ U.1 * pauliZX (Pi.single e 1) 0 * U.1ᴴ = c • pauliZX z x) ∧
    (∃ c : ℂ, ∃ z x, ‖c‖ = 1 ∧ U.1 * pauliZX 0 (Pi.single e 1) * U.1ᴴ = c • pauliZX z x)
/-- Definitional expansion of `IsClifford`. -/
theorem isClifford_def (U : Matrix.unitaryGroup (ι → ZMod N) ℂ) : IsClifford U ↔ ∀ e : ι,
    (∃ c : ℂ, ∃ z x, ‖c‖ = 1 ∧ U.1 * pauliZX (Pi.single e 1) 0 * U.1ᴴ = c • pauliZX z x) ∧
    (∃ c : ℂ, ∃ z x, ‖c‖ = 1 ∧ U.1 * pauliZX 0 (Pi.single e 1) * U.1ᴴ = c • pauliZX z x) := by rfl

/-- A Clifford unitary maps every `pauliZX z x` under conjugation to a phase multiple of some
`pauliZX z' x'`. -/
theorem IsClifford.conj_pauliZX {U : Matrix.unitaryGroup (ι → ZMod N) ℂ}
    (hU : IsClifford U) (z x : ι → ZMod N) :
    ∃ c : ℂ, ∃ z' x', ‖c‖ = 1 ∧ U.1 * pauliZX z x * U.1ᴴ = c • pauliZX z' x' := by
  have hmul {A B : Matrix (ι → ZMod N) (ι → ZMod N) ℂ}
      (hA : ∃ c : ℂ, ∃ z' x', ‖c‖ = 1 ∧ U.1 * A * U.1ᴴ = c • pauliZX z' x')
      (hB : ∃ c : ℂ, ∃ z' x', ‖c‖ = 1 ∧ U.1 * B * U.1ᴴ = c • pauliZX z' x') :
      ∃ c : ℂ, ∃ z' x', ‖c‖ = 1 ∧ U.1 * (A * B) * U.1ᴴ = c • pauliZX z' x' := by
    rcases hA with ⟨c₁, z₁, x₁, hc₁, hA⟩; rcases hB with ⟨c₂, z₂, x₂, hc₂, hB⟩
    exact ⟨c₁ * c₂ * rootOfUnity (-(x₁ ⬝ᵥ z₂)), z₁ + z₂, x₁ + x₂,
      by simp [hc₁, hc₂, norm_rootOfUnity],
      by rw [unitary_conj_mul, hA, hB, smul_mul_smul_comm, pauliZX_mul, smul_smul]⟩
  have hgen (F : (ι → ZMod N) → Matrix (ι → ZMod N) (ι → ZMod N) ℂ) (hF0 : F 0 = 1)
      (hFadd : ∀ a b, F (a + b) = F a * F b)
      (hFpow : ∀ e (k : ℕ), F (Pi.single e (k : ZMod N)) = (F (Pi.single e 1)) ^ k)
      (hF1 : ∀ e, ∃ c : ℂ, ∃ z' x', ‖c‖ = 1 ∧ U.1 * F (Pi.single e 1) * U.1ᴴ = c • pauliZX z' x')
      (s : Finset ι) : ∀ v : ι → ZMod N, (∀ e ∉ s, v e = 0) →
        ∃ c : ℂ, ∃ z' x', ‖c‖ = 1 ∧ U.1 * F v * U.1ᴴ = c • pauliZX z' x' := by
    induction s using Finset.induction_on with
    | empty => intro v hv; rw [show v = 0 from funext fun e ↦ hv e (Finset.notMem_empty e), hF0]
               exact ⟨1, 0, 0, norm_one, by simp [unitary_mul_conjTranspose_self]⟩
    | insert e s he ih =>
      intro v hv; let v₁ := Function.update v e 0
      rw [show v = v₁ + Pi.single e (v e) from funext fun j ↦ by by_cases hj : j = e <;>
          simp [v₁, hj], hFadd, ← ZMod.natCast_zmod_val (v e), hFpow]
      refine hmul (ih v₁ fun j hj ↦ ?_) ?_
      · by_cases hje : j = e
        · simp [v₁, hje]
        · simp only [v₁, Function.update_of_ne hje]
          exact hv j (by simp [Finset.mem_insert, hje, hj])
      · induction (v e).val with
        | zero => exact ⟨1, 0, 0, norm_one, by simp [unitary_mul_conjTranspose_self]⟩
        | succ k ihk => rw [pow_succ]; exact hmul ihk (hF1 e)
  have hZ := hgen (fun z ↦ pauliZX z 0) pauliZX_zero_zero
    (fun a b ↦ by rw [pauliZX_mul, zero_dotProduct, neg_zero, rootOfUnity_zero, one_smul, add_zero])
    (fun e k ↦ by
      rw [pauliZX_pow_eq_smul, dotProduct_zero, mul_zero, rootOfUnity_zero, one_smul, smul_zero]
      congr 1; ext j; by_cases hj : j = e <;> simp [hj])
    (fun e ↦ (hU e).1) Finset.univ z fun e h ↦ (h (Finset.mem_univ e)).elim
  have hX := hgen (fun x ↦ pauliZX 0 x) pauliZX_zero_zero
    (fun a b ↦ by rw [pauliZX_mul, dotProduct_zero, neg_zero, rootOfUnity_zero, one_smul, add_zero])
    (fun e k ↦ by
      rw [pauliZX_pow_eq_smul, zero_dotProduct, mul_zero, rootOfUnity_zero, one_smul, smul_zero]
      congr 1; ext j; by_cases hj : j = e <;> simp [hj])
    (fun e ↦ (hU e).2) Finset.univ x fun e h ↦ (h (Finset.mem_univ e)).elim
  rw [show pauliZX z x = pauliZX z 0 * pauliZX 0 x by
    rw [pauliZX_mul, zero_dotProduct, neg_zero, rootOfUnity_zero, one_smul, add_zero, zero_add]]
  exact hmul hZ hX

private noncomputable def symplecticFun {U : unitaryGroup (ι → ZMod N) ℂ}
    (hU : IsClifford U) (zx : (ι → ZMod N) × (ι → ZMod N)) : (ι → ZMod N) × (ι → ZMod N) :=
  ((hU.conj_pauliZX zx.1 zx.2).choose_spec.choose,
   (hU.conj_pauliZX zx.1 zx.2).choose_spec.choose_spec.choose)
private lemma symplecticFun_spec {U : unitaryGroup (ι → ZMod N) ℂ} (hU : IsClifford U)
    (zx : (ι → ZMod N) × (ι → ZMod N)) : ∃ c : ℂ, ‖c‖ = 1 ∧ U.1 * pauliZX zx.1 zx.2 * U.1ᴴ =
      c • pauliZX (symplecticFun hU zx).1 (symplecticFun hU zx).2 :=
  ⟨(hU.conj_pauliZX zx.1 zx.2).choose,
   (hU.conj_pauliZX zx.1 zx.2).choose_spec.choose_spec.choose_spec⟩
private lemma symplecticFun_eq_iff {U : unitaryGroup (ι → ZMod N) ℂ} (hU : IsClifford U)
    (zx zx' : (ι → ZMod N) × (ι → ZMod N)) : symplecticFun hU zx = zx' ↔ ∃ c : ℂ, ‖c‖ = 1 ∧
      U.1 * pauliZX zx.1 zx.2 * U.1ᴴ = c • pauliZX zx'.1 zx'.2 := by
  refine ⟨fun h ↦ h ▸ symplecticFun_spec hU zx, fun ⟨c, hc, heq⟩ ↦ ?_⟩
  obtain ⟨c₀, hc₀, heq₀⟩ := symplecticFun_spec hU zx
  have hu := pauliZX_injective_up_to_phase _ _ _ _ (heq₀.symm.trans heq)
    (norm_ne_zero_iff.mp (by rw [hc₀]; exact one_ne_zero))
  exact Prod.ext hu.2.1 hu.2.2

/-- The unique `ZMod N`-linear symplectic automorphism induced by a Clifford unitary `U`. -/
noncomputable def IsClifford.symplecticMap {U : Matrix.unitaryGroup (ι → ZMod N) ℂ}
    (hU : IsClifford U) : ((ι → ZMod N) × (ι → ZMod N)) ≃ₗ[ZMod N] ((ι → ZMod N) × (ι → ZMod N)) :=
  let f : ((ι → ZMod N) × (ι → ZMod N)) →ₗ[ZMod N] ((ι → ZMod N) × (ι → ZMod N)) :=
    { toFun := symplecticFun hU
      map_add' := fun u v ↦ by
        rw [symplecticFun_eq_iff]; obtain ⟨c₁, hc₁, h1⟩ := symplecticFun_spec hU u
        obtain ⟨c₂, hc₂, h2⟩ := symplecticFun_spec hU v
        have hprod : pauliZX (u.1 + v.1) (u.2 + v.2) =
            rootOfUnity (u.2 ⬝ᵥ v.1) • (pauliZX u.1 u.2 * pauliZX v.1 v.2) := by
          rw [pauliZX_mul, smul_smul, ← rootOfUnity_add, add_neg_cancel, rootOfUnity_zero, one_smul]
        refine ⟨c₁ * c₂ * rootOfUnity (u.2 ⬝ᵥ v.1) *
            rootOfUnity (-((symplecticFun hU u).2 ⬝ᵥ (symplecticFun hU v).1)),
          by simp [hc₁, hc₂, norm_rootOfUnity], by
          change U.1 * pauliZX (u.1 + v.1) (u.2 + v.2) * U.1ᴴ = _
          rw [hprod, mul_smul_comm, smul_mul_assoc, unitary_conj_mul, h1, h2,
            smul_mul_smul_comm, pauliZX_mul, smul_smul, smul_smul]; congr 1; ring⟩
      map_smul' := fun r u ↦ by
        rw [symplecticFun_eq_iff]; obtain ⟨c, hc, hu⟩ := symplecticFun_spec hU u
        have heq_u : pauliZX (r • u.1) (r • u.2) =
            rootOfUnity (((r.val * (r.val - 1) / 2 : ℕ) : ZMod N) * (u.1 ⬝ᵥ u.2)) •
              (pauliZX u.1 u.2) ^ r.val := by
          have hp := pauliZX_pow_eq_smul u.1 u.2 r.val; simp only [ZMod.natCast_zmod_val] at hp
          rw [hp, smul_smul, ← rootOfUnity_add, neg_mul, add_neg_cancel, rootOfUnity_zero, one_smul]
        have hp_out := pauliZX_pow_eq_smul (symplecticFun hU u).1 (symplecticFun hU u).2 r.val
        simp only [ZMod.natCast_zmod_val] at hp_out
        refine ⟨rootOfUnity (((r.val * (r.val - 1) / 2 : ℕ) : ZMod N) * (u.1 ⬝ᵥ u.2)) * c ^ r.val *
            rootOfUnity (-((r.val * (r.val - 1) / 2 : ℕ) : ZMod N) *
              ((symplecticFun hU u).1 ⬝ᵥ (symplecticFun hU u).2)),
          by simp [hc, norm_rootOfUnity], by
          change U.1 * pauliZX (r • u.1) (r • u.2) * U.1ᴴ = _
          rw [heq_u, mul_smul_comm, smul_mul_assoc, unitary_conj_pow, hu, smul_pow, hp_out,
            smul_smul, smul_smul]; simp only [RingHom.id_apply]; rfl⟩ }
  LinearEquiv.ofBijective f <| Finite.injective_iff_bijective.mp fun u v huv ↦ sub_eq_zero.mp <| by
    have hu : symplecticFun hU (u - v) = 0 := by change f (u - v) = 0; rw [map_sub, huv, sub_self]
    obtain ⟨c, _, heq⟩ := symplecticFun_spec hU (u - v)
    rw [hu, Prod.fst_zero, Prod.snd_zero, pauliZX_zero_zero] at heq
    have h0 := pauliZX_injective_up_to_phase (u - v).1 (u - v).2 0 0 (by
      rw [one_smul, pauliZX_zero_zero, show pauliZX (u - v).1 (u - v).2 =
          U.1ᴴ * (U.1 * pauliZX (u - v).1 (u - v).2 * U.1ᴴ) * U.1 by
        simp only [Matrix.mul_assoc, unitary_conjTranspose_mul_self, Matrix.mul_one]
        rw [← Matrix.mul_assoc, unitary_conjTranspose_mul_self, Matrix.one_mul],
        heq, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, unitary_conjTranspose_mul_self])
      one_ne_zero
    exact Prod.ext h0.2.1 h0.2.2

/-- Characterization of `IsClifford.symplecticMap` via Pauli conjugation. -/
theorem IsClifford.symplecticMap_spec {U : Matrix.unitaryGroup (ι → ZMod N) ℂ} (hU : IsClifford U)
    (z x : ι → ZMod N) : ∃ c : ℂ, ‖c‖ = 1 ∧ U.1 * pauliZX z x * U.1ᴴ =
      c • pauliZX (hU.symplecticMap (z, x)).1 (hU.symplecticMap (z, x)).2 :=
  symplecticFun_spec hU (z, x)
/-- Uniqueness characterization of `IsClifford.symplecticMap`. -/
theorem IsClifford.symplecticMap_eq_iff {U : Matrix.unitaryGroup (ι → ZMod N) ℂ}
    (hU : IsClifford U) (z x z' x' : ι → ZMod N) : hU.symplecticMap (z, x) = (z', x') ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ U.1 * pauliZX z x * U.1ᴴ = c • pauliZX z' x' :=
  symplecticFun_eq_iff hU (z, x) (z', x')
/-- Every Clifford symplectic map preserves `symplecticForm`. -/
theorem IsClifford.symplecticMap_preserves_symplecticForm
    {U : Matrix.unitaryGroup (ι → ZMod N) ℂ} (hU : IsClifford U)
    (u v : (ι → ZMod N) × (ι → ZMod N)) :
    symplecticForm (hU.symplecticMap u).1 (hU.symplecticMap u).2
      (hU.symplecticMap v).1 (hU.symplecticMap v).2 = symplecticForm u.1 u.2 v.1 v.2 := by
  rcases u with ⟨uz, ux⟩; rcases v with ⟨vz, vx⟩
  obtain ⟨c₁, hc₁, h1⟩ := hU.symplecticMap_spec uz ux
  obtain ⟨c₂, hc₂, h2⟩ := hU.symplecticMap_spec vz vx
  have hcomm := congrArg (fun M ↦ U.1 * M * U.1ᴴ) (pauliZX_mul_comm uz ux vz vx)
  rw [unitary_conj_mul, mul_smul_comm, smul_mul_assoc, unitary_conj_mul, h1, h2,
    smul_mul_smul_comm, pauliZX_mul_comm, smul_smul, smul_mul_smul_comm, smul_smul,
    pauliZX_mul, smul_smul, smul_smul] at hcomm
  have hc1ne : c₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hc₁]; exact one_ne_zero)
  have hc2ne : c₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hc₂]; exact one_ne_zero)
  have heq := (pauliZX_injective_up_to_phase _ _ _ _ hcomm
    (by simp [hc1ne, hc2ne, rootOfUnity_ne_zero])).1
  have hfac : c₁ * c₂ *
      rootOfUnity (-((hU.symplecticMap (vz, vx)).2 ⬝ᵥ (hU.symplecticMap (uz, ux)).1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc1ne hc2ne) (rootOfUnity_ne_zero _)
  apply rootOfUnity_injective
  apply mul_left_cancel₀ hfac
  linear_combination heq
/-- The identity unitary is Clifford. -/
theorem isClifford_one : IsClifford (1 : Matrix.unitaryGroup (ι → ZMod N) ℂ) := fun e ↦
  ⟨⟨1, Pi.single e 1, 0, norm_one, by simp⟩, ⟨1, 0, Pi.single e 1, norm_one, by simp⟩⟩
/-- The product of two Clifford unitaries is Clifford. -/
theorem IsClifford.mul {U V : Matrix.unitaryGroup (ι → ZMod N) ℂ}
    (hU : IsClifford U) (hV : IsClifford V) : IsClifford (U * V) := by
  have hconj (z x : ι → ZMod N) : ∃ c : ℂ, ∃ z' x', ‖c‖ = 1 ∧
      (U * V).1 * pauliZX z x * (U * V).1ᴴ = c • pauliZX z' x' := by
    obtain ⟨c₂, z₂, x₂, hc₂, h2⟩ := hV.conj_pauliZX z x
    obtain ⟨c₁, z₁, x₁, hc₁, h1⟩ := hU.conj_pauliZX z₂ x₂
    exact ⟨c₂ * c₁, z₁, x₁, by simp [hc₂, hc₁], by
      rw [Submonoid.coe_mul, conjTranspose_mul, show U.1 * V.1 * pauliZX z x * (V.1ᴴ * U.1ᴴ) =
        U.1 * (V.1 * pauliZX z x * V.1ᴴ) * U.1ᴴ by simp only [Matrix.mul_assoc], h2, mul_smul_comm,
        smul_mul_assoc, h1, smul_smul]⟩
  intro e; exact ⟨hconj (Pi.single e 1) 0, hconj 0 (Pi.single e 1)⟩
/-- The inverse of a Clifford unitary is Clifford. -/
theorem IsClifford.inv {U : Matrix.unitaryGroup (ι → ZMod N) ℂ} (hU : IsClifford U) :
    IsClifford U⁻¹ := by
  have hinv_coe : (U⁻¹).1 = U.1ᴴ := by
    rw [← Matrix.mul_one ((U⁻¹).1), ← unitary_mul_conjTranspose_self U, ← Matrix.mul_assoc,
      ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, Matrix.one_mul]
  have hconj (z' x' : ι → ZMod N) : ∃ c : ℂ, ∃ z x, ‖c‖ = 1 ∧
      (U⁻¹).1 * pauliZX z' x' * (U⁻¹).1ᴴ = c • pauliZX z x := by
    obtain ⟨⟨z, x⟩, hzx⟩ := hU.symplecticMap.surjective (z', x')
    obtain ⟨c, hc, heq⟩ := (hU.symplecticMap_eq_iff z x z' x').mp hzx
    have hc_star : star c * c = 1 := by
      rw [mul_comm (star c) c, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
      norm_num
    refine ⟨star c, z, x, by simpa using hc, ?_⟩
    rw [hinv_coe, conjTranspose_conjTranspose]
    calc U.1ᴴ * pauliZX z' x' * U.1
        = star c • (U.1ᴴ * (c • pauliZX z' x') * U.1) := by
          rw [mul_smul_comm, smul_mul_assoc, smul_smul, hc_star, one_smul]
      _ = star c • pauliZX z x := by
          rw [← heq]; simp only [Matrix.mul_assoc, unitary_conjTranspose_mul_self, Matrix.mul_one]
          rw [← Matrix.mul_assoc, unitary_conjTranspose_mul_self, Matrix.one_mul]
  intro e; exact ⟨hconj (Pi.single e 1) 0, hconj 0 (Pi.single e 1)⟩
/-- Natural-number powers of a Clifford unitary are Clifford. -/
theorem IsClifford.pow {U : Matrix.unitaryGroup (ι → ZMod N) ℂ}
    (hU : IsClifford U) (k : ℕ) : IsClifford (U ^ k) := by
  induction k with | zero => simpa using isClifford_one | succ k ih =>
    rw [pow_succ]; exact ih.mul hU
/-- The symplectic map of the identity unitary is the identity equivalence. -/
@[simp] theorem IsClifford.symplecticMap_one :
    (isClifford_one (ι := ι) (N := N)).symplecticMap = LinearEquiv.refl (ZMod N) _ := by
  apply LinearEquiv.ext; rintro ⟨z, x⟩
  exact (isClifford_one.symplecticMap_eq_iff z x z x).mpr ⟨1, norm_one, by simp⟩
/-- Composition law for Clifford symplectic maps. -/
theorem IsClifford.symplecticMap_mul {U V : Matrix.unitaryGroup (ι → ZMod N) ℂ}
    (hU : IsClifford U) (hV : IsClifford V) :
    (hU.mul hV).symplecticMap = hV.symplecticMap.trans hU.symplecticMap := by
  apply LinearEquiv.ext; rintro ⟨z, x⟩
  obtain ⟨c₂, hc₂, h2⟩ := hV.symplecticMap_spec z x
  obtain ⟨c₁, hc₁, h1⟩ :=
    hU.symplecticMap_spec (hV.symplecticMap (z, x)).1 (hV.symplecticMap (z, x)).2
  rw [(hU.mul hV).symplecticMap_eq_iff]; exact ⟨c₂ * c₁, by simp [hc₂, hc₁], by
    rw [Submonoid.coe_mul, conjTranspose_mul, show U.1 * V.1 * pauliZX z x * (V.1ᴴ * U.1ᴴ) =
      U.1 * (V.1 * pauliZX z x * V.1ᴴ) * U.1ᴴ by simp only [Matrix.mul_assoc], h2, mul_smul_comm,
      smul_mul_assoc, h1, smul_smul]; rfl⟩
/-- Inversion law for Clifford symplectic maps. -/
theorem IsClifford.symplecticMap_inv {U : Matrix.unitaryGroup (ι → ZMod N) ℂ}
    (hU : IsClifford U) : hU.inv.symplecticMap = hU.symplecticMap.symm := by
  apply LinearEquiv.ext; intro uv; apply hU.symplecticMap.injective
  rw [show hU.symplecticMap (hU.inv.symplecticMap uv) = (hU.mul hU.inv).symplecticMap uv by
      rw [IsClifford.symplecticMap_mul hU hU.inv]; rfl,
    show (hU.mul hU.inv).symplecticMap uv = uv by
      rcases uv with ⟨z, x⟩; rw [(hU.mul hU.inv).symplecticMap_eq_iff]
      exact ⟨1, norm_one, by simp [mul_inv_cancel U]⟩,
    LinearEquiv.apply_symm_apply]
/-- A unitary on `ι → ZMod N` is proportional to the identity iff conjugation fixes every
single-site `Z_e` and `X_e`. -/
theorem isProportionalToId_iff_conj_single (U : Matrix.unitaryGroup (ι → ZMod N) ℂ) :
    IsProportionalToId U.1 ↔ ∀ e : ι,
      U.1 * pauliZX (Pi.single e 1) 0 * U.1ᴴ = pauliZX (Pi.single e 1) 0 ∧
      U.1 * pauliZX 0 (Pi.single e 1) * U.1ᴴ = pauliZX 0 (Pi.single e 1) := by
  refine ⟨fun ⟨c, hc⟩ e ↦ ?_, fun hconj ↦ ?_⟩
  · have hcc : star c * c = 1 := by
      simpa [hc, smul_mul_smul_comm, mul_comm c (star c)] using
        congr_fun₂ (unitary_mul_conjTranspose_self U) (0 : ι → ZMod N) 0
    refine ⟨?_, ?_⟩ <;> rw [hc, conjTranspose_smul, conjTranspose_one, smul_mul_assoc,
      Matrix.one_mul, mul_smul_comm, Matrix.mul_one, smul_smul, hcc, one_smul]
  · rw [isProportionalToId_def, ← commute_all_pauliZX_iff_prop_one U.1]; intro e
    obtain ⟨hZe, hXe⟩ := hconj e
    exact ⟨show U.1 * pauliZX (Pi.single e 1) 0 = pauliZX (Pi.single e 1) 0 * U.1 by
        conv_rhs => rw [← hZe, Matrix.mul_assoc, unitary_conjTranspose_mul_self, Matrix.mul_one],
      show U.1 * pauliZX 0 (Pi.single e 1) = pauliZX 0 (Pi.single e 1) * U.1 by
        conv_rhs => rw [← hXe, Matrix.mul_assoc, unitary_conjTranspose_mul_self, Matrix.mul_one]⟩
end CliffordGroup
end ProportionalityAndClifford

/-! ### 3. CSS basis-change permutation unitary `V_T` -/
section CssPermUnitary
variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- Permutation matrix on `ι → ZMod N` sending `|q⟩ ↦ |Tᵀ *ᵥ q⟩`. -/
def cssPermMat (T : Matrix ι ι (ZMod N)) : Matrix (ι → ZMod N) (ι → ZMod N) ℂ :=
  Matrix.of fun q' q ↦ if q' = Tᵀ *ᵥ q then 1 else 0
/-- Definitional expansion of `cssPermMat`. -/
theorem cssPermMat_def (T : Matrix ι ι (ZMod N)) :
    cssPermMat T = Matrix.of fun q' q ↦ if q' = Tᵀ *ᵥ q then 1 else 0 := by rfl
/-- Entrywise evaluation of `cssPermMat`. -/
@[simp, grind =] theorem cssPermMat_apply (T : Matrix ι ι (ZMod N)) (q' q : ι → ZMod N) :
    cssPermMat T q' q = if q' = Tᵀ *ᵥ q then 1 else 0 := by rfl
/-- Identity law for `cssPermMat`. -/
@[simp] theorem cssPermMat_one [DecidableEq ι] :
    cssPermMat (1 : Matrix ι ι (ZMod N)) = 1 := by ext q' q; simp [Matrix.one_apply]
/-- Composition of `cssPermMat` reverses matrix multiplication order. -/
theorem cssPermMat_mul [DecidableEq ι] [NeZero N] (A B : Matrix ι ι (ZMod N)) :
    cssPermMat A * cssPermMat B = cssPermMat (B * A) := by
  ext q' q; rw [Matrix.mul_apply, Finset.sum_eq_single (Bᵀ *ᵥ q)
    (fun r _ hr ↦ by simp [hr]) (by simp)]; simp [transpose_mul, mulVec_mulVec]
/-- Conjugate transpose of `cssPermMat Tinv` equals `cssPermMat T` for mutual inverses. -/
theorem cssPermMat_conjTranspose_of_inv [DecidableEq ι] (T Tinv : Matrix ι ι (ZMod N))
    (h1 : T * Tinv = 1) (h2 : Tinv * T = 1) : (cssPermMat Tinv)ᴴ = cssPermMat T := by
  ext q' q; rw [Matrix.conjTranspose_apply, cssPermMat_apply, cssPermMat_apply]
  have hiff : q = Tinvᵀ *ᵥ q' ↔ q' = Tᵀ *ᵥ q :=
    ⟨fun h ↦ by rw [← Matrix.one_mulVec q', ← Matrix.transpose_one, ← h2, transpose_mul,
        ← mulVec_mulVec, ← h],
     fun h ↦ by rw [← Matrix.one_mulVec q, ← Matrix.transpose_one, ← h1, transpose_mul,
        ← mulVec_mulVec, ← h]⟩
  split_ifs with hL hR hR
  · simp
  · exact absurd (hiff.mp hL) hR
  · exact absurd (hiff.mpr hR) hL
  · simp

section NonzeroModulusCss
variable [DecidableEq ι] [NeZero N]

/-- The CSS basis-change permutation unitary `V_T` sending `|q⟩ ↦ |(T⁻¹)ᵀ *ᵥ q⟩`. -/
def cssPermUnitary (T Tinv : Matrix ι ι (ZMod N)) (h1 : T * Tinv = 1) (h2 : Tinv * T = 1) :
    Matrix.unitaryGroup (ι → ZMod N) ℂ :=
  ⟨cssPermMat Tinv, mem_unitaryGroup_iff.mpr <| by
    rw [star_eq_conjTranspose, cssPermMat_conjTranspose_of_inv T Tinv h1 h2, cssPermMat_mul, h1,
      cssPermMat_one]⟩
/-- Coercion of `cssPermUnitary` to `Matrix`. -/
@[simp] theorem cssPermUnitary_coe (T Tinv : Matrix ι ι (ZMod N)) (h1 : T * Tinv = 1)
    (h2 : Tinv * T = 1) : (cssPermUnitary T Tinv h1 h2).1 = cssPermMat Tinv := by rfl
/-- CSS conjugation action on `quditZ`: `V_T * Z(z) * V_Tᴴ = Z(T *ᵥ z)`. -/
theorem cssPermUnitary_conj_quditZ (T Tinv : Matrix ι ι (ZMod N)) (h1 : T * Tinv = 1)
    (h2 : Tinv * T = 1) (z : ι → ZMod N) :
    (cssPermUnitary T Tinv h1 h2).1 * quditZ z * (cssPermUnitary T Tinv h1 h2).1ᴴ =
      quditZ (T *ᵥ z) := by
  rw [cssPermUnitary_coe, cssPermMat_conjTranspose_of_inv T Tinv h1 h2]; ext q' q
  rw [Matrix.mul_apply, Finset.sum_eq_single (Tᵀ *ᵥ q) (fun r _ hr ↦ by simp [hr]) (by simp),
    Matrix.mul_apply, Finset.sum_eq_single (Tᵀ *ᵥ q) (fun r _ hr ↦ by simp [hr]) (by simp)]
  have hback : Tinvᵀ *ᵥ (Tᵀ *ᵥ q) = q := by
    rw [mulVec_mulVec, ← transpose_mul, h1, transpose_one, one_mulVec]
  simp only [cssPermMat_apply, quditZ_apply, ↓reduceIte, mul_one, hback]; split_ifs with h
  · subst h; simp only [one_mul]; congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  · simp
/-- CSS conjugation action on `quditX`: `V_T * X(x) * V_Tᴴ = X(Tinvᵀ *ᵥ x)`. -/
theorem cssPermUnitary_conj_quditX (T Tinv : Matrix ι ι (ZMod N)) (h1 : T * Tinv = 1)
    (h2 : Tinv * T = 1) (x : ι → ZMod N) :
    (cssPermUnitary T Tinv h1 h2).1 * quditX x * (cssPermUnitary T Tinv h1 h2).1ᴴ =
      quditX (Tinvᵀ *ᵥ x) := by
  rw [cssPermUnitary_coe, cssPermMat_conjTranspose_of_inv T Tinv h1 h2]; ext q' q
  rw [Matrix.mul_apply, Finset.sum_eq_single (Tᵀ *ᵥ q) (fun r _ hr ↦ by simp [hr]) (by simp),
    Matrix.mul_apply, Finset.sum_eq_single (Tᵀ *ᵥ q + x) (fun r _ hr ↦ by simp [hr]) (by simp)]
  simp [cssPermMat_apply, mulVec_add, mulVec_mulVec, ← transpose_mul, h1]
/-- CSS conjugation action on `pauliZX`: `V_T * P(z, x) * V_Tᴴ = P(T *ᵥ z, Tinvᵀ *ᵥ x)`. -/
theorem cssPermUnitary_conj_pauliZX (T Tinv : Matrix ι ι (ZMod N)) (h1 : T * Tinv = 1)
    (h2 : Tinv * T = 1) (z x : ι → ZMod N) :
    (cssPermUnitary T Tinv h1 h2).1 * pauliZX z x * (cssPermUnitary T Tinv h1 h2).1ᴴ =
      pauliZX (T *ᵥ z) (Tinvᵀ *ᵥ x) := by
  rw [pauliZX_def, unitary_conj_mul (cssPermUnitary T Tinv h1 h2),
    cssPermUnitary_conj_quditZ, cssPermUnitary_conj_quditX, pauliZX_def]
/-- Every CSS basis-change permutation unitary `V_T` is Clifford. -/
theorem isClifford_cssPermUnitary (T Tinv : Matrix ι ι (ZMod N)) (h1 : T * Tinv = 1)
    (h2 : Tinv * T = 1) : IsClifford (cssPermUnitary T Tinv h1 h2) := fun e ↦
  ⟨⟨1, T *ᵥ Pi.single e 1, 0, norm_one, by rw [cssPermUnitary_conj_pauliZX, mulVec_zero, one_smul]⟩,
   ⟨1, 0, Tinvᵀ *ᵥ Pi.single e 1, norm_one,
      by rw [cssPermUnitary_conj_pauliZX, mulVec_zero, one_smul]⟩⟩
end NonzeroModulusCss
end CssPermUnitary

/-! ### 4. Generalized Clifford gate `U_{\bowtie}(P)` -/
section BowtieGate

/-- Generalized Clifford gate `U_{\bowtie}(P)` for `ZMod N` qudits. -/
noncomputable def bowtieMat {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (P : Matrix α α ℂ) : Matrix α α ℂ :=
  ((Real.sqrt N : ℂ)⁻¹) • ∑ r ∈ Finset.range N,
    (if N % 2 = 1 then WeylHeisenberg.rootOfUnity ((r * (r + 1) / 2 : ℕ) : ZMod N)
     else Matrix.quditHalfPhase N ^ (r ^ 2)) • P ^ r
/-- Definitional expansion of `bowtieMat`. -/
theorem bowtieMat_def {α : Type*} [Fintype α] [DecidableEq α] (N : ℕ) (P : Matrix α α ℂ) :
    bowtieMat N P = ((Real.sqrt N : ℂ)⁻¹) • ∑ r ∈ Finset.range N,
      (if N % 2 = 1 then WeylHeisenberg.rootOfUnity ((r * (r + 1) / 2 : ℕ) : ZMod N)
       else Matrix.quditHalfPhase N ^ (r ^ 2)) • P ^ r := by rfl
/-- Odd-`N` simplification of `bowtieMat`. -/
theorem bowtieMat_of_odd {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} (hN : Odd N)
    (P : Matrix α α ℂ) : bowtieMat N P = ((Real.sqrt N : ℂ)⁻¹) • ∑ r ∈ Finset.range N,
      WeylHeisenberg.rootOfUnity ((r * (r + 1) / 2 : ℕ) : ZMod N) • P ^ r := by
  rw [bowtieMat_def]; simp [Nat.odd_iff.mp hN]
/-- Even-`N` simplification of `bowtieMat`. -/
theorem bowtieMat_of_even {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} (hN : Even N)
    (P : Matrix α α ℂ) : bowtieMat N P = ((Real.sqrt N : ℂ)⁻¹) • ∑ r ∈ Finset.range N,
      (Matrix.quditHalfPhase N ^ (r ^ 2)) • P ^ r := by
  rw [bowtieMat_def]; simp [show N % 2 ≠ 1 by have := Nat.even_iff.mp hN; omega]
/-- At `N = 2`, `bowtieMat 2 P = (1 / Real.sqrt 2 : ℂ) • (1 + Complex.I • P)`. -/
theorem bowtieMat_two_eq_exp {α : Type*} [Fintype α] [DecidableEq α] (P : Matrix α α ℂ) :
    bowtieMat 2 P = (1 / (Real.sqrt 2 : ℂ)) • (1 + Complex.I • P) := by
  rw [bowtieMat_of_even even_two, show (2 : ℕ) = 1 + 1 from rfl,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hhalf : quditHalfPhase 2 = Complex.I := by
    rw [quditHalfPhase_def, show (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  simp [hhalf, one_div]

section BowtieAlgebra
variable {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} [NeZero N]

private lemma sum_rootOfUnity_mul (a : ZMod N) :
    ∑ s : ZMod N, rootOfUnity (a * s) = if a = 0 then (N : ℂ) else 0 := by
  by_cases ha : a = 0; · subst ha; simp [ZMod.card]
  simp only [ha, ↓reduceIte]
  have hshift : rootOfUnity a * ∑ s : ZMod N, rootOfUnity (a * s) =
      ∑ s : ZMod N, rootOfUnity (a * s) := calc
    rootOfUnity a * ∑ s : ZMod N, rootOfUnity (a * s) =
        ∑ s : ZMod N, rootOfUnity (a * (s + 1)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
        rw [← rootOfUnity_add]; congr 1; ring
    _ = ∑ s : ZMod N, rootOfUnity (a * s) := Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  exact (mul_eq_zero.mp (by linear_combination hshift : (rootOfUnity a - 1) * _ = 0)).resolve_left
    (sub_ne_zero.mpr (mt (rootOfUnity_eq_one_iff a).mp ha))
private lemma quditHalfPhase_pow_eq_rootOfUnity (k : ℕ) :
    quditHalfPhase N ^ k = rootOfUnity ((k : ℕ) : ZMod (2 * N)) := by
  have : NeZero (2 * N) := ⟨mul_ne_zero (by omega) (NeZero.ne N)⟩
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  conv_lhs => rw [← Nat.mod_add_div k (2 * N), pow_add, pow_mul, quditHalfPhase_pow_two_mul,
    one_pow, mul_one]
  rw [quditHalfPhase_def, ← Complex.exp_nat_mul, rootOfUnity_def, ZMod.val_natCast]
  congr 1; push_cast; field_simp [hN]
private lemma zmod_two_mul_sq_congr (hN : Even N) {a b : ℕ} (h : (a : ZMod N) = (b : ZMod N)) :
    ((a ^ 2 : ℕ) : ZMod (2 * N)) = ((b ^ 2 : ℕ) : ZMod (2 * N)) := by
  obtain ⟨s, rfl⟩ := hN
  have hZ : ((a : ℤ) : ZMod (s + s)) = ((b : ℤ) : ZMod (s + s)) := by exact_mod_cast h
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff ..).mp hZ).symm
  have hdvd : ((2 * (s + s) : ℕ) : ℤ) ∣ (a : ℤ) ^ 2 - (b : ℤ) ^ 2 := ⟨k * (b : ℤ) + k ^ 2 * (s : ℤ),
    by rw [show (a : ℤ) = (b : ℤ) + k * ((s + s : ℕ) : ℤ) by linarith]; push_cast; ring⟩
  exact_mod_cast (ZMod.intCast_eq_intCast_iff ..).mpr (Int.modEq_iff_dvd.mpr hdvd).symm
private lemma rootOfUnity_two_mul_two_mul (a : ℕ) :
    rootOfUnity ((2 * a : ℕ) : ZMod (2 * N)) = rootOfUnity ((a : ℕ) : ZMod N) := by
  have : NeZero (2 * N) := ⟨mul_ne_zero (by omega) (NeZero.ne N)⟩
  rw [← quditHalfPhase_pow_eq_rootOfUnity, pow_mul, quditHalfPhase_sq, rootOfUnity_pow, mul_one]
private lemma odd_triangular_zmod (hN : Odd N) (x : ZMod N) :
    ((x.val * (x.val + 1) / 2 : ℕ) : ZMod N) = x * (x + 1) * (2 : ZMod N)⁻¹ := by
  have hu : IsUnit (2 : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).mpr hN.coprime_two_left
  apply hu.mul_left_cancel; rw [← mul_assoc, mul_comm (2 : ZMod N) (x * (x + 1)), mul_assoc,
    ZMod.mul_inv_of_unit _ hu, mul_one, ← Nat.cast_ofNat (R := ZMod N), ← Nat.cast_mul,
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.even_mul_succ_self x.val)))]
  push_cast; simp

private lemma bowtie_conj_setup {P Q : Matrix α α ℂ} {m : ZMod N}
    (hcomm : P * Q = rootOfUnity m • (Q * P)) (hPN : P ^ N = 1) (hPu : Pᴴ * P = 1) (c : ℕ → ℂ) :
    (((Real.sqrt N : ℂ)⁻¹) • ∑ r ∈ Finset.range N, c r • P ^ r) * Q *
      ((((Real.sqrt N : ℂ)⁻¹) • ∑ s ∈ Finset.range N, c s • P ^ s)ᴴ) =
    (N : ℂ)⁻¹ • ∑ t : ZMod N, (∑ s : ZMod N,
      c (t + s).val * star (c s.val) * rootOfUnity ((t + s) * m)) • (Q * P ^ t.val) := by
  have hPrQ (r : ℕ) : P ^ r * Q = rootOfUnity ((r : ZMod N) * m) • (Q * P ^ r) := by
    induction r with | zero => simp | succ r ih =>
      rw [pow_succ, Matrix.mul_assoc, hcomm, mul_smul_comm, ← Matrix.mul_assoc, ih, smul_mul_assoc,
        smul_smul, ← rootOfUnity_add, Matrix.mul_assoc, ← pow_succ]; congr 2; push_cast; ring
  have hPconj : Pᴴ = P ^ (N - 1) := by
    conv_lhs => rw [← Matrix.mul_one Pᴴ, ← hPN,
      ← Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne N)), pow_succ', ← Matrix.mul_assoc, hPu,
      Matrix.one_mul]
  have hPmod (k : ℕ) : P ^ k = P ^ (k % N) := by
    conv_lhs => rw [← Nat.mod_add_div k N, add_comm, pow_add, pow_mul, hPN, one_pow, one_mul]
  have hPrPs (r s : ZMod N) : P ^ r.val * (P ^ s.val)ᴴ = P ^ (r - s).val := by
    rw [conjTranspose_pow, hPconj, ← pow_mul, ← pow_add, hPmod,
      ← @ZMod.val_natCast N (r.val + (N - 1) * s.val),
      show ((r.val + (N - 1) * s.val : ℕ) : ZMod N) = r - s by
        push_cast; simp only [ZMod.natCast_zmod_val,
          Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne N)), ZMod.natCast_self]; ring]
  have hsqrt : star ((Real.sqrt N : ℂ)⁻¹) * (Real.sqrt N : ℂ)⁻¹ = (N : ℂ)⁻¹ := by
    rw [show star ((Real.sqrt N : ℂ)⁻¹) = (Real.sqrt N : ℂ)⁻¹ by simp [Complex.conj_ofReal],
      ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
      Complex.ofReal_natCast]
  have hrange (f : ℕ → Matrix α α ℂ) : ∑ r ∈ Finset.range N, f r = ∑ r : ZMod N, f r.val :=
    (Finset.sum_bij (fun (r : ZMod N) _ ↦ r.val) (fun r _ ↦ Finset.mem_range.mpr (ZMod.val_lt r))
      (fun _ _ _ _ h ↦ ZMod.val_injective _ h) (fun n hn ↦ ⟨(n : ZMod N), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩) fun _ _ ↦ rfl).symm
  rw [conjTranspose_smul, conjTranspose_sum, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, mul_comm ((Real.sqrt N : ℂ)⁻¹), hsqrt, hrange (fun r ↦ c r • P ^ r),
    hrange (fun s ↦ (c s • P ^ s)ᴴ), Finset.sum_mul, Finset.sum_mul]; congr 1
  calc ∑ r : ZMod N, (c r.val • P ^ r.val) * Q * ∑ s : ZMod N, (c s.val • P ^ s.val)ᴴ
      = ∑ r : ZMod N, ∑ s : ZMod N,
          (c r.val * star (c s.val) * rootOfUnity (r * m)) • (Q * P ^ (r - s).val) :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [conjTranspose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
            hPrQ r.val, ZMod.natCast_zmod_val, smul_mul_assoc, Matrix.mul_assoc, hPrPs r s,
            smul_smul]
    _ = ∑ s : ZMod N, ∑ t : ZMod N,
          (c (t + s).val * star (c s.val) * rootOfUnity ((t + s) * m)) • (Q * P ^ t.val) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ ↦
          (Fintype.sum_equiv (Equiv.addRight s)
            (fun t ↦ (c (t + s).val * star (c s.val) * rootOfUnity ((t + s) * m)) • (Q * P ^ t.val))
            (fun r ↦ (c r.val * star (c s.val) * rootOfUnity (r * m)) • (Q * P ^ (r - s).val))
            fun _ ↦ by simp).symm
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_smul.symm

/-- Odd-`N` conjugation law for `bowtieMat` (L1150). -/
theorem bowtieMat_conj_of_commute_odd (hN : Odd N) {P Q : Matrix α α ℂ} {m : ZMod N}
    (hcomm : P * Q = WeylHeisenberg.rootOfUnity m • (Q * P)) (hPN : P ^ N = 1)
    (hPu : Pᴴ * P = 1) : bowtieMat N P * Q * (bowtieMat N P)ᴴ =
      WeylHeisenberg.rootOfUnity (-((m.val * (m.val + 1) / 2 : ℕ) : ZMod N)) •
        (Q * P ^ (-m).val) := by
  rw [bowtieMat_of_odd hN, bowtie_conj_setup hcomm hPN hPu]
  have h2inv : (2 : ZMod N) * (2 : ZMod N)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit 2 ((ZMod.isUnit_iff_coprime 2 N).mpr hN.coprime_two_left)
  simp_rw [show ∀ t s : ZMod N,
      rootOfUnity (((t + s).val * ((t + s).val + 1) / 2 : ℕ) : ZMod N) *
        star (rootOfUnity ((s.val * (s.val + 1) / 2 : ℕ) : ZMod N)) * rootOfUnity ((t + s) * m) =
      rootOfUnity (t * (t + 1) * (2 : ZMod N)⁻¹ + m * t) * rootOfUnity ((t + m) * s) from
    fun t s ↦ by rw [rootOfUnity_star, ← rootOfUnity_add, ← rootOfUnity_add, ← rootOfUnity_add,
      odd_triangular_zmod hN, odd_triangular_zmod hN]; congr 1; linear_combination (t * s) * h2inv,
    ← Finset.mul_sum, sum_rootOfUnity_mul]
  rw [Finset.sum_eq_single (-m) (fun t _ ht ↦ by simp [show t + m ≠ 0 from fun h ↦
    ht (eq_neg_of_add_eq_zero_left h)]) (by simp)]
  simp only [neg_add_cancel, ↓reduceIte, smul_smul]
  rw [mul_comm _ (N : ℂ), ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)),
    one_mul, odd_triangular_zmod hN]
  congr 2; linear_combination (m ^ 2) * h2inv

/-- Even-`N` conjugation law for `bowtieMat` (L1160). -/
theorem bowtieMat_conj_of_commute_even (hN : Even N) {P Q : Matrix α α ℂ} {m : ZMod N}
    (hcomm : P * Q = WeylHeisenberg.rootOfUnity m • (Q * P)) (hPN : P ^ N = 1)
    (hPu : Pᴴ * P = 1) : bowtieMat N P * Q * (bowtieMat N P)ᴴ =
      star (Matrix.quditHalfPhase N ^ (m.val ^ 2)) • (Q * P ^ (-m).val) := by
  have : NeZero (2 * N) := ⟨mul_ne_zero (by omega) (NeZero.ne N)⟩
  rw [bowtieMat_of_even hN, bowtie_conj_setup hcomm hPN hPu]
  have hmul2 (a b c : ZMod N) : rootOfUnity ((a + b) * c) =
      rootOfUnity ((2 * ((a.val + b.val) * c.val) : ℕ) : ZMod (2 * N)) := by
    rw [rootOfUnity_two_mul_two_mul]; congr 1; push_cast; simp
  simp_rw [show ∀ t s : ZMod N,
      quditHalfPhase N ^ ((t + s).val ^ 2) * star (quditHalfPhase N ^ (s.val ^ 2)) *
        rootOfUnity ((t + s) * m) =
      rootOfUnity (((t.val ^ 2 + 2 * t.val * m.val : ℕ) : ZMod (2 * N))) *
        rootOfUnity ((t + m) * s) from fun t s ↦ by
    have hts : ((t + s).val : ZMod N) = ((t.val + s.val : ℕ) : ZMod N) := by push_cast; simp
    rw [quditHalfPhase_pow_eq_rootOfUnity, quditHalfPhase_pow_eq_rootOfUnity, rootOfUnity_star,
      zmod_two_mul_sq_congr hN hts, hmul2 t s m, hmul2 t m s, ← rootOfUnity_add, ← rootOfUnity_add,
      ← rootOfUnity_add]; congr 1; push_cast; ring, ← Finset.mul_sum, sum_rootOfUnity_mul]
  rw [Finset.sum_eq_single (-m) (fun t _ ht ↦ by simp [show t + m ≠ 0 from fun h ↦
    ht (eq_neg_of_add_eq_zero_left h)]) (by simp)]
  simp only [neg_add_cancel, ↓reduceIte, smul_smul]
  rw [mul_comm _ (N : ℂ), ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)),
    one_mul, quditHalfPhase_pow_eq_rootOfUnity, rootOfUnity_star]
  have hsq0 : ((((-m).val + m.val) ^ 2 : ℕ) : ZMod (2 * N)) = 0 := by
    simpa using zmod_two_mul_sq_congr hN
      (by push_cast; simp : (((-m).val + m.val : ℕ) : ZMod N) = ((0 : ℕ) : ZMod N))
  congr 2; rw [show ((((-m).val ^ 2 + 2 * (-m).val * m.val : ℕ) : ZMod (2 * N))) =
    ((((-m).val + m.val) ^ 2 : ℕ) : ZMod (2 * N)) - ((m.val ^ 2 : ℕ) : ZMod (2 * N)) by
    push_cast; ring, hsq0, zero_sub]

/-- General conjugation law for `bowtieMat` covering both odd and even `N`. -/
theorem bowtieMat_conj_of_commute {P Q : Matrix α α ℂ} {m : ZMod N}
    (hcomm : P * Q = WeylHeisenberg.rootOfUnity m • (Q * P)) (hPN : P ^ N = 1)
    (hPu : Pᴴ * P = 1) : bowtieMat N P * Q * (bowtieMat N P)ᴴ =
      (if N % 2 = 1 then WeylHeisenberg.rootOfUnity (-((m.val * (m.val + 1) / 2 : ℕ) : ZMod N))
       else star (Matrix.quditHalfPhase N ^ (m.val ^ 2))) • (Q * P ^ (-m).val) := by
  split_ifs with hN
  · exact bowtieMat_conj_of_commute_odd (Nat.odd_iff.mpr hN) hcomm hPN hPu
  · exact bowtieMat_conj_of_commute_even (Nat.even_iff.mpr (by omega)) hcomm hPN hPu

/-- `bowtieMat N P` is unitary whenever `P ^ N = 1` and `Pᴴ * P = 1`. -/
theorem bowtieMat_mem_unitaryGroup {P : Matrix α α ℂ} (hPN : P ^ N = 1) (hPu : Pᴴ * P = 1) :
    bowtieMat N P ∈ Matrix.unitaryGroup α ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have h0 : P * (1 : Matrix α α ℂ) = rootOfUnity (0 : ZMod N) • (1 * P) := by simp
  simpa using bowtieMat_conj_of_commute h0 hPN hPu

/-- Bundled unitary `U_{\bowtie}(P)` associated with `P : unitaryGroup α ℂ` with `P ^ N = 1`. -/
noncomputable def bowtieUnitary (P : Matrix.unitaryGroup α ℂ) (hPN : P.1 ^ N = 1) :
    Matrix.unitaryGroup α ℂ := ⟨bowtieMat N P.1, bowtieMat_mem_unitaryGroup hPN <| by
  simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp P.2⟩
/-- Coercion of `bowtieUnitary` to `Matrix`. -/
@[simp] theorem bowtieUnitary_coe (P : Matrix.unitaryGroup α ℂ) (hPN : P.1 ^ N = 1) :
    (bowtieUnitary P hPN).1 = bowtieMat N P.1 := by rfl
end BowtieAlgebra

section BowtieClifford
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]

/-- Conjugation action of `bowtieUnitary P` on `pauliZX zQ xQ` when `P` is a scalar multiple of
`pauliZX zP xP` with `P ^ N = 1`. -/
theorem bowtieUnitary_conj_pauliZX {P : Matrix.unitaryGroup (ι → ZMod N) ℂ}
    (hPN : P.1 ^ N = 1) {cP : ℂ} {zP xP : ι → ZMod N}
    (hP : P.1 = cP • pauliZX zP xP) (zQ xQ : ι → ZMod N) : let m := symplecticForm zP xP zQ xQ
    ∃ c : ℂ, ‖c‖ = 1 ∧ (bowtieUnitary P hPN).1 * pauliZX zQ xQ * (bowtieUnitary P hPN).1ᴴ =
      c • pauliZX (zQ - m • zP) (xQ - m • xP) := by
  intro m
  have hcP : ‖cP‖ = 1 := norm_eq_one_of_unitary_smul P.2 (pauliZX_mem_unitaryGroup zP xP) hP
  have hcomm : P.1 * pauliZX zQ xQ = rootOfUnity m • (pauliZX zQ xQ * P.1) := by
    rw [hP, smul_mul_assoc, pauliZX_mul_comm, mul_smul_comm, smul_comm]
  have hPu : P.1ᴴ * P.1 = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp P.2
  let ω : ℂ := if N % 2 = 1 then rootOfUnity (-((m.val * (m.val + 1) / 2 : ℕ) : ZMod N))
    else star (quditHalfPhase N ^ (m.val ^ 2))
  have hω : ‖ω‖ = 1 := by
    dsimp [ω]; split_ifs
    · exact norm_rootOfUnity _
    · have hqh : ‖quditHalfPhase N‖ = 1 := by
        rw [quditHalfPhase_def, show Real.pi * Complex.I / (N : ℂ) =
            ((Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      simp [hqh]
  refine ⟨ω * (cP ^ (-m).val * rootOfUnity (-(((-m).val * ((-m).val - 1) / 2 : ℕ) : ZMod N) *
      (zP ⬝ᵥ xP))) * rootOfUnity (-(xQ ⬝ᵥ (-m • zP))),
    by simp [hω, hcP, norm_rootOfUnity], ?_⟩
  rw [bowtieUnitary_coe, bowtieMat_conj_of_commute hcomm hPN hPu]
  change ω • (pauliZX zQ xQ * P.1 ^ (-m).val) = _
  rw [hP, smul_pow, pauliZX_pow_eq_smul, ZMod.natCast_zmod_val, smul_smul, mul_smul_comm,
    pauliZX_mul, neg_smul, neg_smul, ← sub_eq_add_neg zQ, ← sub_eq_add_neg xQ, smul_smul, smul_smul]
/-- `bowtieUnitary P` is a Clifford unitary whenever `P` is a scalar multiple of some `pauliZX`
with `P ^ N = 1`. -/
theorem isClifford_bowtieUnitary {P : Matrix.unitaryGroup (ι → ZMod N) ℂ}
    (hPN : P.1 ^ N = 1) {cP : ℂ} {zP xP : ι → ZMod N} (hP : P.1 = cP • pauliZX zP xP) :
    IsClifford (bowtieUnitary P hPN) := fun e ↦ by
  obtain ⟨cz, hcz, hZ⟩ := bowtieUnitary_conj_pauliZX hPN hP (Pi.single e 1) 0
  obtain ⟨cx, hcx, hX⟩ := bowtieUnitary_conj_pauliZX hPN hP 0 (Pi.single e 1)
  exact ⟨⟨cz, _, _, hcz, hZ⟩, ⟨cx, _, _, hcx, hX⟩⟩
end BowtieClifford
end BowtieGate
end Papers.arxiv_2610_02097
