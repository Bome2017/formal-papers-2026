module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Sai Mineesh Reddy, Navin Kashyap,
   "Asymptotically good CSS codes that realize the logical transversal Clifford group
   fault-tolerantly", arXiv:2601.08568 (v2), https://arxiv.org/abs/2601.08568. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08568.Preliminaries
public import PaperLib.LinearAlgebra.QuantumInformation.CSSCode
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Signed CSS Codes, Projectors, Encoded States, and Logical Realization (`arXiv:2601.08568v2`)
Formalizes signed CSS stabilizer groups, code subspaces, CSS distances (Eq. (3)), the orthogonal
projector $P_{\mathcal{S}}$ (`signedCSSProj`) and the $\sqrt{|C_2|}$-rescaled map
(`signedCSSMap`, `signedCSSMap_not_idempotent`), coset bases, logical states (Eq. (4), Eq. (5)),
isometric encoding, logical realization, and two-block transversal $\mathrm{CZ}$ (Appendix B).
-/

public section
namespace Papers.arxiv_2601_08568
open scoped Matrix MatrixGroups InnerProductSpace
open QuantumInformation TauCeti
variable {n k : ℕ}

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
private lemma ite_decide_eq_one (x : ZMod 2) :
    (if decide (x = 1) then (1 : ZMod 2) else 0) = x := by fin_cases x <;> rfl
private lemma decide_eq_one_add (a b : ZMod 2) :
    decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  fin_cases a <;> fin_cases b <;> rfl
private lemma zmod4_two_ite_add (a b : ZMod 2) : (if a = 0 then (0 : ZMod 4) else 2) +
    (if b = 0 then 0 else 2) = if a + b = 0 then 0 else 2 := by fin_cases a <;> fin_cases b <;> rfl
private def zmod2BoolEquiv (m : ℕ) : (Fin m → ZMod 2) ≃ (Fin m → Bool) :=
  ⟨fun a i ↦ decide (a i = 1), fun b i ↦ if b i then 1 else 0, fun _ ↦ funext fun _ ↦
    ite_decide_eq_one _, fun _ ↦ funext fun i ↦ by cases h : ‹Fin m → Bool› i <;> simp [h]⟩
private lemma neg_one_pow_hammingNorm_mul (u v : Fin n → ZMod 2) :
    ((-1 : ℂ) ^ hammingNorm (u * v)) = pauliPhase (if u ⬝ᵥ v = 0 then 0 else 2) := by
  rw [dotProduct_eq_hammingNorm_mul]; rcases Nat.even_or_odd (hammingNorm (u * v)) with h | h
  · simp [ZMod.natCast_eq_zero_iff_even.mpr h, h.neg_one_pow]
  · simp [mt ZMod.natCast_eq_zero_iff_even.mp (Nat.not_even_iff_odd.mpr h), h.neg_one_pow]
private lemma applyUnitary_eq_smul {U V : Matrix.unitaryGroup (Fin n → Bool) ℂ} {c : ℂ}
    (h : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = c • (V : Matrix _ _ ℂ)) (ψ : QubitSpace n) :
    applyUnitary U ψ = c • applyUnitary V ψ := by
  ext a; simp only [applyUnitary_apply, PiLp.smul_apply, smul_eq_mul]
  change (U.1 *ᵥ ψ.ofLp) a = c * (V.1 *ᵥ ψ.ofLp) a; rw [h, Matrix.smul_mulVec]; rfl

/-- Signed $X$-type stabilizer generator $(-1)^{w_H(s_X * x)} E(x, 0)$. -/
noncomputable def signedPauliX (sX x : Fin n → ZMod 2) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary (if sX ⬝ᵥ x = 0 then 0 else 2) (fun i ↦ decide (x i = 1)) (fun _ ↦ false)
/-- Signed $Z$-type stabilizer generator $(-1)^{w_H(s_Z * z)} E(0, z)$. -/
noncomputable def signedPauliZ (sZ z : Fin n → ZMod 2) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary (if sZ ⬝ᵥ z = 0 then 0 else 2) (fun _ ↦ false) (fun i ↦ decide (z i = 1))
/-- Definitional expansion of `signedPauliX`. -/
lemma signedPauliX_def (sX x : Fin n → ZMod 2) :
    signedPauliX sX x =
      pauliNUnitary (if sX ⬝ᵥ x = 0 then 0 else 2) (fun i ↦ decide (x i = 1)) (fun _ ↦ false) :=
  by rfl
/-- Definitional expansion of `signedPauliZ`. -/
lemma signedPauliZ_def (sZ z : Fin n → ZMod 2) :
    signedPauliZ sZ z =
      pauliNUnitary (if sZ ⬝ᵥ z = 0 then 0 else 2) (fun _ ↦ false) (fun i ↦ decide (z i = 1)) :=
  by rfl
lemma coe_signedPauliX (sX x : Fin n → ZMod 2) :
    (signedPauliX sX x : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      ((-1 : ℂ) ^ hammingNorm (sX * x)) • (pauliE x 0 : Matrix _ _ ℂ) := by
  rw [signedPauliX, neg_one_pow_hammingNorm_mul, pauliPhase_def,
    show (fun _ : Fin n ↦ false) = fun i ↦ decide ((0 : Fin n → ZMod 2) i = 1) from rfl,
    coe_pauliNUnitary_eq_smul_pauliE]
lemma coe_signedPauliZ (sZ z : Fin n → ZMod 2) :
    (signedPauliZ sZ z : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      ((-1 : ℂ) ^ hammingNorm (sZ * z)) • (pauliE 0 z : Matrix _ _ ℂ) := by
  rw [signedPauliZ, neg_one_pow_hammingNorm_mul, pauliPhase_def,
    show (fun _ : Fin n ↦ false) = fun i ↦ decide ((0 : Fin n → ZMod 2) i = 1) from rfl,
    coe_pauliNUnitary_eq_smul_pauliE]
@[simp] lemma signedPauliX_zero_sig (x : Fin n → ZMod 2) : signedPauliX 0 x = pauliX x := by
  rw [signedPauliX, zero_dotProduct]; simp [pauliX_def]
@[simp] lemma signedPauliZ_zero_sig (z : Fin n → ZMod 2) : signedPauliZ 0 z = pauliZ z := by
  rw [signedPauliZ, zero_dotProduct]; simp [pauliZ_def]
lemma signedPauliX_add (sX x₁ x₂ : Fin n → ZMod 2) :
    signedPauliX sX x₁ * signedPauliX sX x₂ = signedPauliX sX (x₁ + x₂) := by
  rw [signedPauliX, signedPauliX, signedPauliX, pauliNUnitary_mul]; simp [dotProduct_add,
    zmod4_two_ite_add, decide_eq_one_add, (by decide : ∀ a b, pauliMulPhase a false b false = 0)]
lemma signedPauliZ_add (sZ z₁ z₂ : Fin n → ZMod 2) :
    signedPauliZ sZ z₁ * signedPauliZ sZ z₂ = signedPauliZ sZ (z₁ + z₂) := by
  rw [signedPauliZ, signedPauliZ, signedPauliZ, pauliNUnitary_mul]; simp [dotProduct_add,
    zmod4_two_ite_add, decide_eq_one_add, (by decide : ∀ a b, pauliMulPhase false a false b = 0)]
@[simp] lemma signedPauliX_inv (sX x : Fin n → ZMod 2) :
    (signedPauliX sX x)⁻¹ = signedPauliX sX x := inv_eq_of_mul_eq_one_left <| by
  rw [signedPauliX_add, (by ext; exact CharTwo.add_self_eq_zero _ : x + x = 0), signedPauliX]
  simp [pauliNUnitary_zero_false_false]
@[simp] lemma signedPauliZ_inv (sZ z : Fin n → ZMod 2) :
    (signedPauliZ sZ z)⁻¹ = signedPauliZ sZ z := inv_eq_of_mul_eq_one_left <| by
  rw [signedPauliZ_add, (by ext; exact CharTwo.add_self_eq_zero _ : z + z = 0), signedPauliZ]
  simp [pauliNUnitary_zero_false_false]
lemma commute_signedPauliX_signedPauliZ_iff (sX sZ x z : Fin n → ZMod 2) :
    Commute (signedPauliX sX x) (signedPauliZ sZ z) ↔ x ⬝ᵥ z = 0 := by
  simp only [← commute_pauliX_pauliZ_iff x z, Commute, SemiconjBy, Subtype.ext_iff,
    Matrix.UnitaryGroup.mul_val, coe_signedPauliX, coe_signedPauliZ, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_smul, pauliE_zero_right, pauliE_zero_left]
  rw [mul_comm ((-1 : ℂ) ^ hammingNorm (sZ * z))]
  exact ⟨fun h ↦ smul_right_injective _ (mul_ne_zero (by simp) (by simp)) h, fun h ↦ by rw [h]⟩
lemma signedPauliX_add_left_mem {C₂ : LinearCode (ZMod 2) (Fin n)} {sX u x : Fin n → ZMod 2}
    (hu : u ∈ C₂.euclideanDual) (hx : x ∈ C₂) : signedPauliX (sX + u) x = signedPauliX sX x := by
  rw [signedPauliX, signedPauliX, add_dotProduct, Submodule.mem_euclideanDual'.mp hu x hx, add_zero]
lemma signedPauliZ_add_left_mem {C₁ : LinearCode (ZMod 2) (Fin n)} {sZ y z : Fin n → ZMod 2}
    (hy : y ∈ C₁) (hz : z ∈ C₁.euclideanDual) : signedPauliZ (sZ + y) z = signedPauliZ sZ z := by
  rw [signedPauliZ, signedPauliZ, add_dotProduct, Submodule.mem_euclideanDual.mp hz y hy, add_zero]
/-- Signed CSS stabilizer subgroup $\mathcal{S}$. -/
noncomputable def signedCSSStabilizerGroup (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (sX sZ : Fin n → ZMod 2) : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
  Subgroup.closure ((signedPauliX sX '' (C₂ : Set (Fin n → ZMod 2))) ∪
    (signedPauliZ sZ '' (C₁.euclideanDual : Set (Fin n → ZMod 2))))
lemma signedCSSStabilizerGroup_def (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (sX sZ : Fin n → ZMod 2) :
    signedCSSStabilizerGroup C₁ C₂ sX sZ =
      Subgroup.closure ((signedPauliX sX '' (C₂ : Set (Fin n → ZMod 2))) ∪
        (signedPauliZ sZ '' (C₁.euclideanDual : Set (Fin n → ZMod 2)))) := by
  rfl
lemma signedPauliX_mem_signedCSSStabilizerGroup (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (sX sZ : Fin n → ZMod 2) {x : Fin n → ZMod 2} (hx : x ∈ C₂) :
    signedPauliX sX x ∈ signedCSSStabilizerGroup C₁ C₂ sX sZ :=
  Subgroup.subset_closure (.inl ⟨x, hx, rfl⟩)
lemma signedPauliZ_mem_signedCSSStabilizerGroup (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (sX sZ : Fin n → ZMod 2) {z : Fin n → ZMod 2} (hz : z ∈ C₁.euclideanDual) :
    signedPauliZ sZ z ∈ signedCSSStabilizerGroup C₁ C₂ sX sZ :=
  Subgroup.subset_closure (.inr ⟨z, hz, rfl⟩)
lemma signedCSSStabilizerGroup_le_pauliQubitGroup (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (sX sZ : Fin n → ZMod 2) : signedCSSStabilizerGroup C₁ C₂ sX sZ ≤ pauliQubitGroup n := by
  rw [signedCSSStabilizerGroup_def, Subgroup.closure_le]
  rintro _ (⟨x, _, rfl⟩ | ⟨z, _, rfl⟩) <;> exact pauliNUnitary_mem_pauliQubitGroup _ _ _
lemma signedCSSStabilizerGroup_zero_eq (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) :
    signedCSSStabilizerGroup C₁ C₂ 0 0 = cssStabilizerGroup C₂ C₁.euclideanDual :=
  le_antisymm ((Subgroup.closure_le _).mpr fun _ h ↦ h.elim (fun ⟨x, hx, e⟩ ↦ e ▸
    signedPauliX_zero_sig x ▸ pauliX_mem_cssStabilizerGroup _ _ hx) fun ⟨z, hz, e⟩ ↦ e ▸
    signedPauliZ_zero_sig z ▸ pauliZ_mem_cssStabilizerGroup _ _ hz) ((Subgroup.closure_le _).mpr
    fun _ h ↦ h.elim (fun ⟨x, hx, e⟩ ↦ e ▸ signedPauliX_zero_sig x ▸ Subgroup.subset_closure
    (.inl ⟨x, hx, rfl⟩)) fun ⟨z, hz, e⟩ ↦ e ▸ signedPauliZ_zero_sig z ▸ Subgroup.subset_closure
    (.inr ⟨z, hz, rfl⟩))
/-- Commutativity of `signedCSSStabilizerGroup` when $C_2 \le C_1$. -/
theorem signedCSSStabilizerGroup_commute {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hOrth : C₂ ≤ C₁)
    (sX sZ : Fin n → ZMod 2) {g₁ g₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hg₁ : g₁ ∈ signedCSSStabilizerGroup C₁ C₂ sX sZ)
    (hg₂ : g₂ ∈ signedCSSStabilizerGroup C₁ C₂ sX sZ) : Commute g₁ g₂ := by
  have hgen : ∀ a ∈ (signedPauliX sX '' (C₂ : Set _)) ∪ (signedPauliZ sZ '' (C₁.euclideanDual :
      Set _)), ∀ b ∈ (signedPauliX sX '' (C₂ : Set _)) ∪ (signedPauliZ sZ '' (C₁.euclideanDual :
      Set _)), Commute a b := by
    rintro _ (⟨x₁, hx₁, rfl⟩ | ⟨z₁, hz₁, rfl⟩) _ (⟨x₂, hx₂, rfl⟩ | ⟨z₂, hz₂, rfl⟩)
    · rw [Commute, SemiconjBy, signedPauliX_add, signedPauliX_add, add_comm]
    · exact (commute_signedPauliX_signedPauliZ_iff sX sZ x₁ z₂).mpr
        (Submodule.mem_euclideanDual.mp hz₂ x₁ (hOrth hx₁))
    · exact ((commute_signedPauliX_signedPauliZ_iff sX sZ x₂ z₁).mpr
        (Submodule.mem_euclideanDual.mp hz₁ x₂ (hOrth hx₂))).symm
    · rw [Commute, SemiconjBy, signedPauliZ_add, signedPauliZ_add, add_comm]
  exact Subgroup.closure_induction (fun a ha ↦ Subgroup.closure_induction (hgen a ha)
    (Commute.one_right a) (fun _ _ _ _ h1 h2 ↦ h1.mul_right h2) (fun _ _ h ↦ h.inv_right) hg₂)
    (Commute.one_left g₂) (fun _ _ _ _ h1 h2 ↦ h1.mul_left h2) (fun _ _ h ↦ h.inv_left) hg₁

/-- Code subspace $\mathcal{Q}_{\mathcal{S}} \le \mathrm{QubitSpace}(n)$. -/
noncomputable def signedCSSCodeSpace (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (sX sZ : Fin n → ZMod 2) : Submodule ℂ (QubitSpace n) where
  carrier := {ψ | (∀ x ∈ C₂, applyUnitary (signedPauliX sX x) ψ = ψ) ∧
    (∀ z ∈ C₁.euclideanDual, applyUnitary (signedPauliZ sZ z) ψ = ψ)}
  add_mem' h₁ h₂ := ⟨fun x hx ↦ by simp [h₁.1 x hx, h₂.1 x hx],
    fun z hz ↦ by simp [h₁.2 z hz, h₂.2 z hz]⟩
  zero_mem' := ⟨fun _ _ ↦ map_zero _, fun _ _ ↦ map_zero _⟩
  smul_mem' _ _ h := ⟨fun x hx ↦ by simp [h.1 x hx], fun z hz ↦ by simp [h.2 z hz]⟩
private lemma qubitSpace_ext_zmod2 {ψ φ : QubitSpace n} (h : ∀ v : Fin n → ZMod 2,
    ψ.ofLp (fun i ↦ decide (v i = 1)) = φ.ofLp (fun i ↦ decide (v i = 1))) : ψ = φ := by
  ext c; have hc := h ((zmod2BoolEquiv n).symm c)
  rwa [show (fun i ↦ decide (((zmod2BoolEquiv n).symm c) i = 1)) = c from
    (zmod2BoolEquiv n).apply_symm_apply c] at hc
section
variable {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} {sX sZ : Fin n → ZMod 2} {ψ : QubitSpace n}
lemma mem_signedCSSCodeSpace_iff : ψ ∈ signedCSSCodeSpace C₁ C₂ sX sZ ↔
    (∀ x ∈ C₂, applyUnitary (signedPauliX sX x) ψ = ψ) ∧
    (∀ z ∈ C₁.euclideanDual, applyUnitary (signedPauliZ sZ z) ψ = ψ) := by rfl
lemma mem_signedCSSCodeSpace_iff_forall_stabilizer : ψ ∈ signedCSSCodeSpace C₁ C₂ sX sZ ↔
    ∀ g ∈ signedCSSStabilizerGroup C₁ C₂ sX sZ, applyUnitary g ψ = ψ := by
  refine ⟨fun hψ g hg ↦ ?_, fun h ↦ ⟨fun x hx ↦ h _ (Subgroup.subset_closure (.inl ⟨x, hx, rfl⟩)),
    fun z hz ↦ h _ (Subgroup.subset_closure (.inr ⟨z, hz, rfl⟩))⟩⟩
  induction hg using Subgroup.closure_induction with
  | mem _ ha => rcases ha with ⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩ <;> [exact hψ.1 x hx; exact hψ.2 z hz]
  | one => simp
  | mul _ _ _ _ ha hb => rw [applyUnitary_mul_apply, hb, ha]
  | inv a _ ha =>
    have hi : applyUnitary a⁻¹ (applyUnitary a ψ) = ψ := by
      rw [← applyUnitary_mul_apply, inv_mul_cancel, applyUnitary_one]; rfl
    rwa [ha] at hi
/-- Computational-basis amplitude characterization of `signedCSSCodeSpace`. -/
theorem mem_signedCSSCodeSpace_iff_ofLp : ψ ∈ signedCSSCodeSpace C₁ C₂ sX sZ ↔
    (∀ v : Fin n → ZMod 2, v - sZ ∉ C₁ → ψ.ofLp (fun i ↦ decide (v i = 1)) = 0) ∧
    (∀ x ∈ C₂, ∀ v : Fin n → ZMod 2, ψ.ofLp (fun i ↦ decide ((v + x) i = 1)) =
      (-1 : ℂ) ^ hammingNorm (sX * x) * ψ.ofLp (fun i ↦ decide (v i = 1))) := by
  have hXlp : ∀ x v, (applyUnitary (signedPauliX sX x) ψ).ofLp (fun i ↦ decide (v i = 1)) =
      (-1 : ℂ) ^ hammingNorm (sX * x) * ψ.ofLp (fun i ↦ decide ((v + x) i = 1)) := fun x v ↦ by
    rw [applyUnitary_eq_smul (coe_signedPauliX sX x), pauliE_zero_right, PiLp.smul_apply,
      smul_eq_mul, applyUnitary_apply, toEuclideanLin_pauliX_apply, show (fun i ↦ xor
      (decide (x i = 1)) (decide (v i = 1))) = fun i ↦ decide ((v + x) i = 1) from funext fun i ↦
        by rw [Pi.add_apply, add_comm, decide_eq_one_add]]
  have hZlp : ∀ z v, (applyUnitary (signedPauliZ sZ z) ψ).ofLp (fun i ↦ decide (v i = 1)) =
      (if z ⬝ᵥ (v - sZ) = 0 then (1 : ℂ) else -1) * ψ.ofLp (fun i ↦ decide (v i = 1)) :=
    fun z v ↦ by
      rw [applyUnitary_eq_smul (coe_signedPauliZ sZ z), pauliE_zero_left, PiLp.smul_apply,
        smul_eq_mul, applyUnitary_apply, toEuclideanLin_pauliZ_apply, ← mul_assoc]; congr 1
      simp_rw [ite_decide_eq_one, neg_one_pow_hammingNorm_mul, show z ⬝ᵥ (v - sZ) =
        sZ ⬝ᵥ z + z ⬝ᵥ v by rw [dotProduct_sub, dotProduct_comm z sZ, sub_eq_add_neg, add_comm,
          CharTwo.neg_eq]]
      rcases zmod2_cases (sZ ⬝ᵥ z) with h1 | h1 <;> rcases zmod2_cases (z ⬝ᵥ v) with h2 | h2 <;>
        simp [h1, h2, show (1 : ZMod 2) + 1 = 0 from rfl]
  have hsq : ∀ m : ℕ, (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := fun m ↦ by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [mem_signedCSSCodeSpace_iff]
  refine ⟨fun ⟨hX, hZ⟩ ↦ ⟨fun v hv ↦ ?_, fun x hx v ↦ ?_⟩, fun ⟨hZ, hX⟩ ↦
      ⟨fun x hx ↦ qubitSpace_ext_zmod2 fun v ↦ ?_, fun z hz ↦ qubitSpace_ext_zmod2 fun v ↦ ?_⟩⟩
  · rw [← Submodule.euclideanDual_euclideanDual C₁, Submodule.mem_euclideanDual] at hv
    push Not at hv; obtain ⟨z, hz, hvz⟩ := hv
    have h := congrArg (fun φ : QubitSpace n ↦ φ.ofLp (fun i ↦ decide (v i = 1))) (hZ z hz)
    rw [hZlp, ite_eq_right_iff.mpr fun hc ↦ absurd hc hvz, neg_one_mul] at h
    exact CharZero.neg_eq_self_iff.mp h
  · have h := congrArg (fun φ : QubitSpace n ↦ φ.ofLp (fun i ↦ decide (v i = 1))) (hX x hx)
    rw [hXlp] at h; rw [← h, ← mul_assoc, hsq, one_mul]
  · rw [hXlp, hX x hx v, ← mul_assoc, hsq, one_mul]
  · rw [hZlp]; by_cases hv : v - sZ ∈ C₁
    · simp [Submodule.mem_euclideanDual'.mp hz (v - sZ) hv]
    · rw [hZ v hv, mul_zero]
end
lemma signedCSSCodeSpace_zero_eq (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) :
    signedCSSCodeSpace C₁ C₂ 0 0 = cssCodeSpace C₂ C₁.euclideanDual := by
  ext ψ; simp only [mem_signedCSSCodeSpace_iff, mem_cssCodeSpace_iff, signedPauliX_zero_sig,
    signedPauliZ_zero_sig, applyUnitary_apply]

section
variable {ι : Type*} [Fintype ι]
/-- CSS $X$-distance $d_X = \min \{ w_H(x) : x \in C_1 \setminus C_2 \}$. -/
noncomputable def cssXDist (C₁ C₂ : LinearCode (ZMod 2) ι) : ℕ :=
  sInf { d : ℕ | ∃ x ∈ (C₁ : Set (ι → ZMod 2)) \ C₂, hammingNorm x = d }
/-- CSS $Z$-distance $d_Z = \min \{ w_H(z) : z \in C_2^\perp \setminus C_1^\perp \}$. -/
noncomputable def cssZDist (C₁ C₂ : LinearCode (ZMod 2) ι) : ℕ :=
  sInf { d : ℕ | ∃ z ∈ (C₂.euclideanDual : Set (ι → ZMod 2)) \ C₁.euclideanDual, hammingNorm z = d }
/-- CSS minimum distance $d_{\min}(\mathcal{Q}_{\mathcal{S}}) = \min(d_X, d_Z)$. -/
noncomputable def cssMinDist (C₁ C₂ : LinearCode (ZMod 2) ι) : ℕ :=
  min (cssXDist C₁ C₂) (cssZDist C₁ C₂)
lemma cssXDist_def (C₁ C₂ : LinearCode (ZMod 2) ι) :
    cssXDist C₁ C₂ = sInf { d : ℕ | ∃ x ∈ (C₁ : Set (ι → ZMod 2)) \ C₂, hammingNorm x = d } := by
  rfl
lemma cssZDist_def (C₁ C₂ : LinearCode (ZMod 2) ι) :
    cssZDist C₁ C₂ =
      sInf { d : ℕ | ∃ z ∈ (C₂.euclideanDual : Set (ι → ZMod 2)) \ C₁.euclideanDual,
        hammingNorm z = d } := by
  rfl
lemma cssMinDist_def (C₁ C₂ : LinearCode (ZMod 2) ι) :
    cssMinDist C₁ C₂ = min (cssXDist C₁ C₂) (cssZDist C₁ C₂) := by
  rfl
lemma cssXDist_eq_zero_of_le {C₁ C₂ : LinearCode (ZMod 2) ι} (h : C₁ ≤ C₂) :
    cssXDist C₁ C₂ = 0 := by
  have he : { d : ℕ | ∃ x ∈ (C₁ : Set (ι → ZMod 2)) \ C₂, hammingNorm x = d } = ∅ := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, ⟨hx₁, hx₂⟩, _⟩; exact hx₂ (h hx₁)
  rw [cssXDist_def, he, Nat.sInf_empty]
lemma cssZDist_eq_zero_of_le {C₁ C₂ : LinearCode (ZMod 2) ι} (h : C₁ ≤ C₂) :
    cssZDist C₁ C₂ = 0 := by
  have he : { d : ℕ | ∃ z ∈ (C₂.euclideanDual : Set (ι → ZMod 2)) \ C₁.euclideanDual,
      hammingNorm z = d } = ∅ := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨z, ⟨hz₂, hz₁⟩, _⟩; exact hz₁ (Submodule.euclideanDual_antitone h hz₂)
  rw [cssZDist_def, he, Nat.sInf_empty]
lemma cssXDist_le_hammingNorm {C₁ C₂ : LinearCode (ZMod 2) ι} {x : ι → ZMod 2}
    (hx₁ : x ∈ C₁) (hx₂ : x ∉ C₂) : cssXDist C₁ C₂ ≤ hammingNorm x :=
  Nat.sInf_le ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
lemma cssZDist_le_hammingNorm {C₁ C₂ : LinearCode (ZMod 2) ι} {z : ι → ZMod 2}
    (hz₂ : z ∈ C₂.euclideanDual) (hz₁ : z ∉ C₁.euclideanDual) : cssZDist C₁ C₂ ≤ hammingNorm z :=
  Nat.sInf_le ⟨z, ⟨hz₂, hz₁⟩, rfl⟩
lemma le_cssXDist_iff {C₁ C₂ : LinearCode (ZMod 2) ι} (hLt : C₂ < C₁) {d : ℕ} :
    d ≤ cssXDist C₁ C₂ ↔ ∀ x ∈ C₁, x ∉ C₂ → d ≤ hammingNorm x :=
  let ⟨x₀, hx₁, hx₂⟩ := IsConcreteLE.exists_of_lt hLt
  ⟨fun h _ h1 h2 ↦ h.trans (cssXDist_le_hammingNorm h1 h2),
   fun h ↦ le_csInf ⟨hammingNorm x₀, x₀, ⟨hx₁, hx₂⟩, rfl⟩ fun _ ⟨_, ⟨h1, h2⟩, hw⟩ ↦ hw ▸ h _ h1 h2⟩
lemma le_cssZDist_iff {C₁ C₂ : LinearCode (ZMod 2) ι} (hLt : C₂ < C₁) {d : ℕ} :
    d ≤ cssZDist C₁ C₂ ↔ ∀ z ∈ C₂.euclideanDual, z ∉ C₁.euclideanDual → d ≤ hammingNorm z :=
  let ⟨z₀, hz₂, hz₁⟩ := IsConcreteLE.exists_of_lt <| lt_of_le_of_ne
    (Submodule.euclideanDual_antitone hLt.le) fun e ↦
      hLt.ne (Submodule.euclideanDual_injective e).symm
  ⟨fun h _ h2 h1 ↦ h.trans (cssZDist_le_hammingNorm h2 h1),
   fun h ↦ le_csInf ⟨hammingNorm z₀, z₀, ⟨hz₂, hz₁⟩, rfl⟩ fun _ ⟨_, ⟨h2, h1⟩, hw⟩ ↦ hw ▸ h _ h2 h1⟩
lemma exists_mem_sdiff_hammingNorm_eq_cssXDist {C₁ C₂ : LinearCode (ZMod 2) ι} (hLt : C₂ < C₁) :
    ∃ x ∈ C₁, x ∉ C₂ ∧ hammingNorm x = cssXDist C₁ C₂ := by
  let ⟨x₀, hx₁, hx₂⟩ := IsConcreteLE.exists_of_lt hLt
  have hne : { d : ℕ | ∃ x ∈ (C₁ : Set (ι → ZMod 2)) \ C₂, hammingNorm x = d }.Nonempty :=
    ⟨hammingNorm x₀, x₀, ⟨hx₁, hx₂⟩, rfl⟩
  obtain ⟨x, ⟨h1, h2⟩, hx⟩ := Nat.sInf_mem hne
  exact ⟨x, h1, h2, hx⟩
lemma exists_mem_sdiff_hammingNorm_eq_cssZDist {C₁ C₂ : LinearCode (ZMod 2) ι} (hLt : C₂ < C₁) :
    ∃ z ∈ C₂.euclideanDual, z ∉ C₁.euclideanDual ∧ hammingNorm z = cssZDist C₁ C₂ := by
  let ⟨z₀, hz₂, hz₁⟩ := IsConcreteLE.exists_of_lt <| lt_of_le_of_ne
    (Submodule.euclideanDual_antitone hLt.le) fun e ↦
      hLt.ne (Submodule.euclideanDual_injective e).symm
  have hne :
      { d : ℕ | ∃ z ∈ (C₂.euclideanDual : Set (ι → ZMod 2)) \ C₁.euclideanDual,
        hammingNorm z = d }.Nonempty :=
    ⟨hammingNorm z₀, z₀, ⟨hz₂, hz₁⟩, rfl⟩
  obtain ⟨z, ⟨h2, h1⟩, hz⟩ := Nat.sInf_mem hne
  exact ⟨z, h2, h1, hz⟩
/-- Lower bound $d_{\min}(C_1) \le d_X$ when $C_2 < C_1$. -/
theorem hammingMinDist_le_cssXDist {C₁ C₂ : LinearCode (ZMod 2) ι} (hLt : C₂ < C₁) :
    Set.hammingMinDist (C₁ : Set (ι → ZMod 2)) ≤ cssXDist C₁ C₂ :=
  let ⟨x, hx₁, hx₂⟩ := IsConcreteLE.exists_of_lt hLt
  le_csInf ⟨hammingNorm x, x, ⟨hx₁, hx₂⟩, rfl⟩ fun _ ⟨_, ⟨hy₁, hy₂⟩, hyw⟩ ↦ hyw ▸
    Set.hammingMinDist_le_hammingNorm C₁.zero_mem hy₁ fun h0 ↦ hy₂ (h0 ▸ C₂.zero_mem)
/-- Lower bound $d_{\min}(C_2^{\perp}) \le d_Z$ when $C_2 < C_1$. -/
theorem hammingMinDist_le_cssZDist {C₁ C₂ : LinearCode (ZMod 2) ι} (hLt : C₂ < C₁) :
    Set.hammingMinDist (C₂.euclideanDual : Set (ι → ZMod 2)) ≤ cssZDist C₁ C₂ :=
  let ⟨z, hz₂, hz₁⟩ := IsConcreteLE.exists_of_lt <| lt_of_le_of_ne
    (Submodule.euclideanDual_antitone hLt.le) fun e ↦
      hLt.ne (Submodule.euclideanDual_injective e).symm
  le_csInf ⟨hammingNorm z, z, ⟨hz₂, hz₁⟩, rfl⟩ fun _ ⟨_, ⟨hw₂, hw₁⟩, hww⟩ ↦ hww ▸
    Set.hammingMinDist_le_hammingNorm C₂.euclideanDual.zero_mem hw₂
      fun h0 ↦ hw₁ (h0 ▸ C₁.euclideanDual.zero_mem)
end

private noncomputable def avgUnitaryMap (S : LinearCode (ZMod 2) (Fin n))
    (g : (Fin n → ZMod 2) → Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n := by
  classical
  exact ((Nat.card S : ℂ)⁻¹) • ∑ x ∈ Finset.univ.filter (· ∈ S), (applyUnitary (g x)).toLinearMap
/-- Orthogonal projector onto the $X$-stabilizer eigenspace. -/
noncomputable def signedCSSXProj (C₂ : LinearCode (ZMod 2) (Fin n)) (sX : Fin n → ZMod 2) :
    QubitSpace n →ₗ[ℂ] QubitSpace n := avgUnitaryMap C₂ (signedPauliX sX)
/-- Orthogonal projector onto the $Z$-stabilizer eigenspace. -/
noncomputable def signedCSSZProj (C₁ : LinearCode (ZMod 2) (Fin n)) (sZ : Fin n → ZMod 2) :
    QubitSpace n →ₗ[ℂ] QubitSpace n := avgUnitaryMap C₁.euclideanDual (signedPauliZ sZ)
/-- Orthogonal projector $P_{\mathcal{S}}$ onto `signedCSSCodeSpace`. -/
noncomputable def signedCSSProj (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2) :
    QubitSpace n →ₗ[ℂ] QubitSpace n := signedCSSXProj C₂ sX ∘ₗ signedCSSZProj C₁ sZ
lemma signedCSSProj_def (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2) :
    signedCSSProj C₁ C₂ sX sZ = signedCSSXProj C₂ sX ∘ₗ signedCSSZProj C₁ sZ := by rfl
/-- The $\sqrt{|C_2|}$-rescaled map $\sqrt{|C_2|}\, P_{\mathcal{S}}$ appearing in Eq. (4). -/
noncomputable def signedCSSMap (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2) :
    QubitSpace n →ₗ[ℂ] QubitSpace n := (Real.sqrt (Nat.card C₂) : ℂ) • signedCSSProj C₁ C₂ sX sZ
lemma signedCSSMap_def (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2) :
    signedCSSMap C₁ C₂ sX sZ =
      (Real.sqrt (Nat.card C₂) : ℂ) • signedCSSProj C₁ C₂ sX sZ := by rfl
/-- A physical unitary $U$ is a logical operator if it preserves $\mathcal{Q}_{\mathcal{S}}$. -/
def IsLogicalOperator (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  ∀ ψ ∈ signedCSSCodeSpace C₁ C₂ sX sZ, applyUnitary U ψ ∈ signedCSSCodeSpace C₁ C₂ sX sZ
lemma isLogicalOperator_iff (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    IsLogicalOperator C₁ C₂ sX sZ U ↔
      ∀ ψ ∈ signedCSSCodeSpace C₁ C₂ sX sZ,
        applyUnitary U ψ ∈ signedCSSCodeSpace C₁ C₂ sX sZ := by
  exact Iff.rfl
lemma isLogicalOperator_pauliE_of_mem {C₁ : LinearCode (ZMod 2) (Fin n)}
    (C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2) {y : Fin n → ZMod 2}
    (hy : y ∈ C₁) :
    IsLogicalOperator C₁ C₂ sX sZ (pauliE y 0) := by
  intro ψ hψ
  rw [mem_signedCSSCodeSpace_iff] at hψ ⊢
  refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · have hc : Commute (signedPauliX sX x) (pauliE y 0) := by
      have hm := congrArg Subtype.val (commute_pauliX_self x y).eq
      simp only [Matrix.UnitaryGroup.mul_val] at hm
      apply Subtype.ext
      simp only [Matrix.UnitaryGroup.mul_val, coe_signedPauliX, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, pauliE_zero_right]
      rw [hm]
    rw [← applyUnitary_mul_apply, hc.eq, applyUnitary_mul_apply, hψ.1 x hx]
  · have hc : Commute (signedPauliZ sZ z) (pauliE y 0) := by
      rw [pauliE_zero_right, ← signedPauliX_zero_sig]
      exact ((commute_signedPauliX_signedPauliZ_iff 0 sZ y z).mpr
        (Submodule.mem_euclideanDual.mp hz y hy)).symm
    rw [← applyUnitary_mul_apply, hc.eq, applyUnitary_mul_apply, hψ.2 z hz]
private lemma sqrt_natCard_ne_zero (C : LinearCode (ZMod 2) (Fin n)) :
    (Real.sqrt (Nat.card C) : ℂ) ≠ 0 := let _ : Finite C := Module.finite_of_finite (ZMod 2)
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Nat.card_pos))
private lemma inv_card_smul_sum_const (C : LinearCode (ZMod 2) (Fin n)) [Fintype C]
    (ψ : QubitSpace n) : ((Nat.card C : ℂ)⁻¹) • ∑ _x : C, ψ = ψ := by
  let _ : Finite C := Module.finite_of_finite (ZMod 2)
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_smul]
private lemma avgUnitaryMap_apply (S : LinearCode (ZMod 2) (Fin n)) [Fintype S]
    (g : (Fin n → ZMod 2) → Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : QubitSpace n) :
    avgUnitaryMap S g ψ = ((Nat.card S : ℂ)⁻¹) • ∑ x : S, applyUnitary (g x.1) ψ := by
  classical
  rw [avgUnitaryMap, LinearMap.smul_apply, LinearMap.sum_apply]; congr 1
  exact Finset.sum_subtype (Finset.univ.filter (· ∈ S)) (fun _ ↦ by simp) _
private lemma avgUnitaryMap_stabilizes (S : LinearCode (ZMod 2) (Fin n))
    (g : (Fin n → ZMod 2) → Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hadd : ∀ x y, g x * g y = g (x + y)) (ψ : QubitSpace n) {x : Fin n → ZMod 2} (hx : x ∈ S) :
    applyUnitary (g x) (avgUnitaryMap S g ψ) = avgUnitaryMap S g ψ := by
  classical
  let _ : Fintype S := Fintype.ofFinite S; rw [avgUnitaryMap_apply, map_smul, map_sum]; congr 1
  simp_rw [← applyUnitary_mul_apply, hadd]
  exact Fintype.sum_equiv (Equiv.addLeft (⟨x, hx⟩ : S)) _ _ fun _ ↦ rfl
private lemma avgUnitaryMap_comp_self (S : LinearCode (ZMod 2) (Fin n))
    (g : (Fin n → ZMod 2) → Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hadd : ∀ x y, g x * g y = g (x + y)) :
    avgUnitaryMap S g ∘ₗ avgUnitaryMap S g = avgUnitaryMap S g := LinearMap.ext fun ψ ↦ by
  classical
  let _ : Fintype S := Fintype.ofFinite S; rw [LinearMap.comp_apply, avgUnitaryMap_apply]
  simp_rw [fun x : S ↦ avgUnitaryMap_stabilizes S g hadd ψ x.2]; exact inv_card_smul_sum_const S _
private lemma avgUnitaryMap_isSymmetric (S : LinearCode (ZMod 2) (Fin n))
    (g : (Fin n → ZMod 2) → Matrix.unitaryGroup (Fin n → Bool) ℂ) (hinv : ∀ x, (g x)⁻¹ = g x) :
    (avgUnitaryMap S g).IsSymmetric := fun ψ φ ↦ by
  classical
  let _ : Fintype S := Fintype.ofFinite S; simp only [avgUnitaryMap_apply, inner_smul_left,
    inner_smul_right, sum_inner, inner_sum, show starRingEnd ℂ (Nat.card S : ℂ)⁻¹ =
      (Nat.card S : ℂ)⁻¹ by simp]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rhs; rw [← (applyUnitary (g i.1)).apply_symm_apply φ]
  rw [(applyUnitary (g i.1)).inner_map_map, applyUnitary_symm, hinv i.1]

section
variable {C₁ C₂ : LinearCode (ZMod 2) (Fin n)}
private lemma signedCSSXProj_comm_signedCSSZProj (hOrth : C₂ ≤ C₁) (sX sZ : Fin n → ZMod 2) :
    signedCSSXProj C₂ sX ∘ₗ signedCSSZProj C₁ sZ = signedCSSZProj C₁ sZ ∘ₗ signedCSSXProj C₂ sX :=
  LinearMap.ext fun ψ ↦ by
    classical
    let _ : Fintype C₂ := Fintype.ofFinite C₂
    let _ : Fintype C₁.euclideanDual := Fintype.ofFinite C₁.euclideanDual
    simp only [LinearMap.comp_apply, signedCSSXProj, signedCSSZProj, avgUnitaryMap_apply, map_smul,
      map_sum, Finset.smul_sum, smul_smul]; conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    rw [mul_comm (Nat.card C₁.euclideanDual : ℂ)⁻¹, ← applyUnitary_mul_apply,
      ← applyUnitary_mul_apply, ((commute_signedPauliX_signedPauliZ_iff sX sZ x.1 z.1).mpr
        (Submodule.mem_euclideanDual.mp z.2 x.1 (hOrth x.2))).eq]
/-- Idempotence of the orthogonal projector `signedCSSProj`. -/
theorem signedCSSProj_idempotent (hOrth : C₂ ≤ C₁) (sX sZ : Fin n → ZMod 2) :
    signedCSSProj C₁ C₂ sX sZ ∘ₗ signedCSSProj C₁ C₂ sX sZ = signedCSSProj C₁ C₂ sX sZ := by
  rw [signedCSSProj, LinearMap.comp_assoc, ← LinearMap.comp_assoc (signedCSSZProj C₁ sZ),
    ← signedCSSXProj_comm_signedCSSZProj hOrth sX sZ, LinearMap.comp_assoc, signedCSSZProj,
    avgUnitaryMap_comp_self _ _ (signedPauliZ_add sZ), ← LinearMap.comp_assoc, signedCSSXProj,
    avgUnitaryMap_comp_self _ _ (signedPauliX_add sX)]
/-- Self-adjointness of `signedCSSProj`. -/
theorem signedCSSProj_selfAdjoint (hOrth : C₂ ≤ C₁) (sX sZ : Fin n → ZMod 2) :
    IsSelfAdjoint (signedCSSProj C₁ C₂ sX sZ) := by
  rw [← LinearMap.isSymmetric_iff_isSelfAdjoint]; intro ψ φ
  rw [signedCSSProj, LinearMap.comp_apply]
  conv_lhs => rw [signedCSSXProj, avgUnitaryMap_isSymmetric C₂ _ (signedPauliX_inv sX),
    signedCSSZProj, avgUnitaryMap_isSymmetric C₁.euclideanDual _ (signedPauliZ_inv sZ)]
  rw [← signedCSSXProj, ← signedCSSZProj, ← LinearMap.comp_apply,
    ← signedCSSXProj_comm_signedCSSZProj hOrth sX sZ]
/-- The range of `signedCSSProj` equals `signedCSSCodeSpace`. -/
theorem range_signedCSSProj (hOrth : C₂ ≤ C₁) (sX sZ : Fin n → ZMod 2) :
    LinearMap.range (signedCSSProj C₁ C₂ sX sZ) = signedCSSCodeSpace C₁ C₂ sX sZ := by
  classical
  let _ : Fintype C₂ := Fintype.ofFinite C₂
  let _ : Fintype C₁.euclideanDual := Fintype.ofFinite C₁.euclideanDual
  refine le_antisymm ?_ fun ψ hψ ↦ ⟨ψ, ?_⟩
  · rintro _ ⟨ψ, rfl⟩; rw [mem_signedCSSCodeSpace_iff]
    refine ⟨fun x hx ↦ avgUnitaryMap_stabilizes C₂ _ (signedPauliX_add sX) _ hx, fun z hz ↦ ?_⟩
    rw [signedCSSProj, signedCSSXProj_comm_signedCSSZProj hOrth sX sZ, LinearMap.comp_apply]
    exact avgUnitaryMap_stabilizes C₁.euclideanDual _ (signedPauliZ_add sZ) _ hz
  · rw [mem_signedCSSCodeSpace_iff] at hψ
    rw [signedCSSProj, LinearMap.comp_apply, signedCSSZProj, avgUnitaryMap_apply]
    simp_rw [fun z : C₁.euclideanDual ↦ hψ.2 z.1 z.2]; rw [inv_card_smul_sum_const,
      signedCSSXProj, avgUnitaryMap_apply]; simp_rw [fun x : C₂ ↦ hψ.1 x.1 x.2]
    exact inv_card_smul_sum_const C₂ ψ
/-- The range of `signedCSSMap` equals `signedCSSCodeSpace`. -/
theorem range_signedCSSMap (hOrth : C₂ ≤ C₁) (sX sZ : Fin n → ZMod 2) :
    LinearMap.range (signedCSSMap C₁ C₂ sX sZ) = signedCSSCodeSpace C₁ C₂ sX sZ := by
  rw [signedCSSMap, ← range_signedCSSProj hOrth sX sZ]
  exact LinearMap.range_smul _ _ (sqrt_natCard_ne_zero C₂)
/-- Any logical operator unitary commutes with `signedCSSProj`. -/
theorem signedCSSProj_commute_of_isLogicalOperator (hOrth : C₂ ≤ C₁) {sX sZ : Fin n → ZMod 2}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : IsLogicalOperator C₁ C₂ sX sZ U) :
    (applyUnitary U).toLinearMap ∘ₗ signedCSSProj C₁ C₂ sX sZ =
      signedCSSProj C₁ C₂ sX sZ ∘ₗ (applyUnitary U).toLinearMap := by
  let Q := signedCSSCodeSpace C₁ C₂ sX sZ; let P := signedCSSProj C₁ C₂ sX sZ
  have hsym := (LinearMap.isSymmetric_iff_isSelfAdjoint P).mpr
    (signedCSSProj_selfAdjoint hOrth sX sZ)
  have hid := signedCSSProj_idempotent hOrth sX sZ; have hrng := range_signedCSSProj hOrth sX sZ
  have hfix : ∀ φ ∈ Q, P φ = φ := fun φ hφ ↦ by
    obtain ⟨_, rfl⟩ := hrng.ge hφ; rw [← LinearMap.comp_apply, hid]
  have hsurj : Submodule.map (applyUnitary U).toLinearMap Q = Q := Submodule.eq_of_le_of_finrank_eq
    (by rintro _ ⟨φ, hφ, rfl⟩; exact hU φ hφ) (LinearEquiv.finrank_map_eq _ Q)
  refine LinearMap.ext fun φ ↦ ?_; have hkill : P (applyUnitary U (φ - P φ)) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← hsym (P _) _, ← LinearMap.comp_apply, hid]
    obtain ⟨w₀, hw₀, hw⟩ := Submodule.mem_map.mp (show P (applyUnitary U (φ - P φ)) ∈
      Submodule.map (applyUnitary U).toLinearMap Q by rw [hsurj]; exact hrng.le ⟨_, rfl⟩)
    rw [← hw]; change ⟪applyUnitary U w₀, applyUnitary U (φ - P φ)⟫_ℂ = 0
    rw [(applyUnitary U).inner_map_map, inner_sub_right, ← hfix w₀ hw₀, hsym w₀ φ,
      hsym w₀ (P φ), ← LinearMap.comp_apply, hid, sub_self]
  change applyUnitary U (P φ) = P (applyUnitary U φ)
  rw [map_sub, map_sub, sub_eq_zero] at hkill; rw [hkill, hfix _ (hU _ (hrng.le ⟨φ, rfl⟩))]
/-- Any logical operator unitary commutes with `signedCSSMap`. -/
theorem signedCSSMap_commute_of_isLogicalOperator (hOrth : C₂ ≤ C₁) {sX sZ : Fin n → ZMod 2}
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hU : IsLogicalOperator C₁ C₂ sX sZ U) :
    (applyUnitary U).toLinearMap ∘ₗ signedCSSMap C₁ C₂ sX sZ =
      signedCSSMap C₁ C₂ sX sZ ∘ₗ (applyUnitary U).toLinearMap := by
  rw [signedCSSMap, LinearMap.comp_smul, LinearMap.smul_comp,
    signedCSSProj_commute_of_isLogicalOperator hOrth hU]
end

private lemma orthonormal_norm_sq_sum {E ι : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {v : ι → E} (hv : Orthonormal ℂ v) (c : ι → ℂ) :
    ‖∑ i, c i • v i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  classical
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]; simp only [inner_sum,
    inner_smul_right, inner_smul_left, orthonormal_iff_ite.mp hv, mul_comm, ite_mul, one_mul,
    zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, map_sum, RCLike.re_to_complex, Complex.ofReal_re]
private lemma sum_ket_ofLp {α : Type*} [Fintype α] (e : α ≃ (Fin k → Bool)) (ψ : QubitSpace k) :
    ψ = ∑ a : α, ψ.ofLp (e a) • ket (e a) := by
  rw [Fintype.sum_equiv e _ (fun c ↦ ψ.ofLp c • ket c) (fun _ ↦ rfl)]
  ext c; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.smul_apply, ket_apply]
/-- A family `y : Fin k → (Fin n → ZMod 2)` is a basis of $C_1 / C_2$. -/
structure IsCosetBasis (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) (y : Fin k → (Fin n → ZMod 2)) :
    Prop where
  /-- Each basis representative lies in $C_1$. -/
  mem : ∀ i, y i ∈ C₁
  /-- The cosets modulo $C_2$ are $\mathbb{F}_2$-linearly independent. -/
  linIndep : LinearIndependent (ZMod 2) fun i : Fin k ↦
    Submodule.Quotient.mk (p := C₂.comap C₁.subtype) ⟨y i, mem i⟩
  /-- The cosets modulo $C_2$ span $C_1 / C_2$. -/
  span_eq : Submodule.span (ZMod 2) (Set.range fun i : Fin k ↦
    Submodule.Quotient.mk (p := C₂.comap C₁.subtype) ⟨y i, mem i⟩) = ⊤
/-- Coset representative $y_a = \sum_{i=1}^k a_i y_i$. -/
def cosetRep (y : Fin k → (Fin n → ZMod 2)) (a : Fin k → ZMod 2) : Fin n → ZMod 2 := ∑ i, a i • y i
lemma cosetRep_def (y : Fin k → (Fin n → ZMod 2)) (a : Fin k → ZMod 2) :
    cosetRep y a = ∑ i, a i • y i := by rfl
@[simp] lemma cosetRep_zero (y : Fin k → (Fin n → ZMod 2)) :
    cosetRep y 0 = 0 := by simp [cosetRep_def]
lemma cosetRep_add (y : Fin k → (Fin n → ZMod 2)) (a b : Fin k → ZMod 2) :
    cosetRep y (a + b) = cosetRep y a + cosetRep y b := by
  simp only [cosetRep_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]
@[simp] lemma cosetRep_single (y : Fin k → (Fin n → ZMod 2)) (i : Fin k) :
    cosetRep y (Pi.single i 1) = y i := by
  rw [cosetRep_def]; simp [Pi.single_apply]

section
variable {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} {y : Fin k → (Fin n → ZMod 2)}
/-- The $\mathbb{F}_2$-basis of $C_1 / C_2$ induced by `hy : IsCosetBasis C₁ C₂ y`. -/
noncomputable def IsCosetBasis.toBasis (hy : IsCosetBasis C₁ C₂ y) :
    Module.Basis (Fin k) (ZMod 2) (C₁ ⧸ C₂.comap C₁.subtype) :=
  Module.Basis.mk hy.linIndep hy.span_eq.ge
private lemma finrank_quotient_comap (hOrth : C₂ ≤ C₁) :
    Module.finrank (ZMod 2) (C₁ ⧸ C₂.comap C₁.subtype) =
      Module.finrank (ZMod 2) C₁ - Module.finrank (ZMod 2) C₂ := by
  rw [Submodule.finrank_quotient, ← Submodule.finrank_map_subtype_eq C₁ (C₂.comap C₁.subtype),
    Submodule.map_comap_eq_of_le (by simpa using hOrth)]
lemma IsCosetBasis.finrank_sub_finrank (hy : IsCosetBasis C₁ C₂ y) (hOrth : C₂ ≤ C₁) :
    k = Module.finrank (ZMod 2) C₁ - Module.finrank (ZMod 2) C₂ := by
  rw [← finrank_quotient_comap hOrth, ← Fintype.card_fin k,
    ← Module.finrank_eq_card_basis hy.toBasis]
/-- Existence of a coset basis of $C_1 / C_2$ when $C_2 \le C_1$. -/
theorem exists_isCosetBasis (hOrth : C₂ ≤ C₁) :
    ∃ y : Fin (Module.finrank (ZMod 2) C₁ - Module.finrank (ZMod 2) C₂) → (Fin n → ZMod 2),
      IsCosetBasis C₁ C₂ y := by
  let e := (Module.finBasis (ZMod 2) (C₁ ⧸ C₂.comap C₁.subtype)).reindex
    (finCongr (finrank_quotient_comap hOrth))
  have hq : (fun i ↦ Submodule.Quotient.mk (p := C₂.comap C₁.subtype)
      ⟨(Quotient.out (e i)).1, (Quotient.out (e i)).2⟩) = e := funext fun i ↦ Quotient.out_eq (e i)
  refine ⟨fun i ↦ (Quotient.out (e i)).1, fun i ↦ (Quotient.out (e i)).2, ?_, ?_⟩ <;>
    [rw [hq]; rw [hq]] <;> [exact e.linearIndependent; exact e.span_eq]
lemma IsCosetBasis.cosetRep_mem (hy : IsCosetBasis C₁ C₂ y) (a : Fin k → ZMod 2) :
    cosetRep y a ∈ C₁ := C₁.sum_mem fun i _ ↦ C₁.smul_mem (a i) (hy.mem i)
private lemma isCosetBasis_mk_cosetRep (hy : IsCosetBasis C₁ C₂ y) (a : Fin k → ZMod 2) :
    Submodule.Quotient.mk (p := C₂.comap C₁.subtype) ⟨cosetRep y a, hy.cosetRep_mem a⟩ =
      ∑ i, a i • Submodule.Quotient.mk (p := C₂.comap C₁.subtype) ⟨y i, hy.mem i⟩ := by
  have hsum : (⟨cosetRep y a, hy.cosetRep_mem a⟩ : C₁) = ∑ i, a i • ⟨y i, hy.mem i⟩ := by
    ext1; simp only [Submodule.coe_sum, SetLike.val_smul, cosetRep]
  change (C₂.comap C₁.subtype).mkQ _ = ∑ i, a i • (C₂.comap C₁.subtype).mkQ _
  rw [hsum, map_sum]; simp only [map_smul]
/-- Uniqueness of coset-plus-$C_2$ representation. -/
theorem IsCosetBasis.cosetRep_add_eq_iff (hy : IsCosetBasis C₁ C₂ y) {a₁ a₂ : Fin k → ZMod 2}
    {x₁ x₂ : Fin n → ZMod 2} (hx₁ : x₁ ∈ C₂) (hx₂ : x₂ ∈ C₂) :
    cosetRep y a₁ + x₁ = cosetRep y a₂ + x₂ ↔ a₁ = a₂ ∧ x₁ = x₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hm : (⟨cosetRep y (a₁ - a₂), hy.cosetRep_mem _⟩ : C₁) ∈ C₂.comap C₁.subtype := by
    change cosetRep y (a₁ - a₂) ∈ C₂
    have hd : cosetRep y (a₁ - a₂) = x₂ - x₁ := by
      rw [cosetRep, show ∑ i, (a₁ - a₂) i • y i = cosetRep y a₁ - cosetRep y a₂ by
        simp [cosetRep, sub_smul, Finset.sum_sub_distrib], sub_eq_sub_iff_add_eq_add, h, add_comm]
    exact hd ▸ C₂.sub_mem hx₂ hx₁
  have hzero : ∑ i, (a₁ - a₂) i • Submodule.Quotient.mk (p := C₂.comap C₁.subtype)
      ⟨y i, hy.mem i⟩ = 0 := by
    rw [← isCosetBasis_mk_cosetRep hy, Submodule.Quotient.mk_eq_zero]; exact hm
  have ha : a₁ = a₂ :=
    sub_eq_zero.mp <| funext (Fintype.linearIndependent_iff.mp hy.linIndep _ hzero)
  subst ha; exact ⟨rfl, add_left_cancel h⟩
/-- Unique decomposition of $w \in C_1$ as $y_a + x$ with $x \in C_2$. -/
theorem IsCosetBasis.existsUnique_decomp (hy : IsCosetBasis C₁ C₂ y) {w : Fin n → ZMod 2}
    (hw : w ∈ C₁) : ∃! p : (Fin k → ZMod 2) × C₂, w = cosetRep y p.1 + p.2.1 := by
  let a : Fin k → ZMod 2 := fun i ↦ hy.toBasis.repr (Submodule.Quotient.mk ⟨w, hw⟩) i
  have hx : w - cosetRep y a ∈ C₂ := by
    change (⟨w, hw⟩ : C₁) - ⟨cosetRep y a, hy.cosetRep_mem a⟩ ∈ C₂.comap C₁.subtype
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, isCosetBasis_mk_cosetRep hy,
      (Finset.sum_congr rfl fun i _ ↦ congrArg (a i • ·) (Module.Basis.mk_apply hy.linIndep
        hy.span_eq.ge i).symm).trans (hy.toBasis.sum_repr _), sub_self]
  refine ⟨(a, ⟨w - cosetRep y a, hx⟩), (add_sub_cancel _ _).symm, fun ⟨b, ⟨z, hz⟩⟩ hz_eq ↦ ?_⟩
  have hp := (hy.cosetRep_add_eq_iff hx hz).mp ((add_sub_cancel (cosetRep y a) w).trans hz_eq)
  exact Prod.ext hp.1.symm (Subtype.ext hp.2.symm)
end

/-- Logical-$X$ operator $\overline{X}_i = E(y_i, 0)$ for the $i$-th coset basis element. -/
noncomputable def logicalX (y : Fin k → (Fin n → ZMod 2)) (i : Fin k) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ := pauliE (y i) 0
lemma logicalX_def (y : Fin k → (Fin n → ZMod 2)) (i : Fin k) :
    logicalX y i = pauliE (y i) 0 := by rfl
/-- Product of logical-$X$ powers $\prod_i \overline{X}_i^{a_i} = E(y_a, 0)$. -/
theorem prod_logicalX_pow (y : Fin k → (Fin n → ZMod 2)) (a : Fin k → ZMod 2) :
    ((List.finRange k).map fun i ↦ logicalX y i ^ (a i).val).prod = pauliE (cosetRep y a) 0 := by
  have hpow : ∀ i : Fin k, logicalX y i ^ (a i).val = pauliX (a i • y i) := fun i ↦ by
    rw [logicalX, pauliE_zero_right]
    rcases zmod2_cases (a i) with h | h <;> simp [h, show (1 : ZMod 2).val = 1 from rfl]
  have hgen : ∀ l : List (Fin k), (l.map fun i ↦ pauliX (a i • y i)).prod =
      pauliX (l.map fun i ↦ a i • y i).sum := fun l ↦ List.recOn l (by simp)
    fun _ _ ih ↦ by simp [ih, pauliX_add]
  simp_rw [hpow, cosetRep, pauliE_zero_right]; rw [hgen, Fin.sum_univ_def]
/-- Encoded logical zero state $|0^k\rangle_L = P_{\mathcal{S}} |s_Z\rangle$. -/
noncomputable def encodedZeroKet (C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2) :
    QubitSpace n := by
  classical
  exact ((Real.sqrt (Nat.card C₂) : ℂ)⁻¹) • ∑ x ∈ Finset.univ.filter (· ∈ C₂),
    ((-1 : ℂ) ^ hammingNorm (sX * x)) • ket (fun i ↦ decide ((x + sZ) i = 1))
/-- Encoded logical basis state $|a\rangle_L = E(y_a, 0) |0^k\rangle_L$. -/
noncomputable def encodedKet (C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2)
    (y : Fin k → (Fin n → ZMod 2)) (a : Fin k → ZMod 2) : QubitSpace n :=
  applyUnitary (pauliE (cosetRep y a) 0) (encodedZeroKet C₂ sX sZ)
lemma encodedKet_def (C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2)
    (y : Fin k → (Fin n → ZMod 2)) (a : Fin k → ZMod 2) :
    encodedKet C₂ sX sZ y a =
      applyUnitary (pauliE (cosetRep y a) 0) (encodedZeroKet C₂ sX sZ) := by rfl
lemma encodedZeroKet_eq_sum (C₂ : LinearCode (ZMod 2) (Fin n)) [Fintype C₂]
    (sX sZ : Fin n → ZMod 2) : encodedZeroKet C₂ sX sZ = ((Real.sqrt (Nat.card C₂) : ℂ)⁻¹) •
    ∑ x : C₂, ((-1 : ℂ) ^ hammingNorm (sX * x.1)) • ket (fun i ↦ decide ((x.1 + sZ) i = 1)) := by
  classical
  rw [encodedZeroKet]; congr 1; rw [← Finset.sum_coe_sort (Finset.univ.filter (· ∈ C₂))]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun _ ↦ rfl
lemma applyUnitary_pauliE_cosetRep_encodedZeroKet (C₂ : LinearCode (ZMod 2) (Fin n))
    (sX sZ : Fin n → ZMod 2) (y : Fin k → (Fin n → ZMod 2)) (a : Fin k → ZMod 2) :
    applyUnitary (pauliE (cosetRep y a) 0) (encodedZeroKet C₂ sX sZ) =
      encodedKet C₂ sX sZ y a := by rw [encodedKet]
/-- Formula $\sqrt{|C_2|}\, P_{\mathcal{S}} |s_Z\rangle = |0^k\rangle_L$ (Eq. (4)). -/
theorem signedCSSMap_ket_sZ (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2) :
    signedCSSMap C₁ C₂ sX sZ (ket (fun i ↦ decide (sZ i = 1))) = encodedZeroKet C₂ sX sZ := by
  classical
  let _ : Fintype C₂ := Fintype.ofFinite C₂
  let _ : Fintype C₁.euclideanDual := Fintype.ofFinite C₁.euclideanDual
  have hZ : signedCSSZProj C₁ sZ (ket (fun i ↦ decide (sZ i = 1))) =
      ket (fun i ↦ decide (sZ i = 1)) := by
    rw [signedCSSZProj, avgUnitaryMap_apply]
    simp_rw [show ∀ z : C₁.euclideanDual, applyUnitary (signedPauliZ sZ z.1)
      (ket (fun i ↦ decide (sZ i = 1))) = ket (fun i ↦ decide (sZ i = 1)) from fun z ↦ by
      rw [applyUnitary_eq_smul (coe_signedPauliZ sZ z.1), applyUnitary_pauliE_ket, smul_smul]
      simp only [Pi.zero_apply, ZMod.val_zero, zero_mul, Finset.sum_const_zero, pow_zero, one_mul,
        ite_decide_eq_one, zero_ne_one, decide_false, Bool.false_xor, neg_one_pow_hammingNorm_mul,
        dotProduct_comm z.1 sZ]
      rcases zmod2_cases (sZ ⬝ᵥ z.1) with h | h <;> simp [h, show (1 : ZMod 2).val = 1 from rfl]]
    exact inv_card_smul_sum_const C₁.euclideanDual _
  rw [signedCSSMap, signedCSSProj, LinearMap.smul_apply, LinearMap.comp_apply, hZ, signedCSSXProj,
    avgUnitaryMap_apply, smul_smul, encodedZeroKet_eq_sum]
  have hsq : (Real.sqrt (Nat.card C₂) : ℂ) * (Real.sqrt (Nat.card C₂) : ℂ) = Nat.card C₂ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [← hsq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (sqrt_natCard_ne_zero C₂), one_mul]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [applyUnitary_eq_smul (coe_signedPauliX sX x.1), pauliE_zero_right, applyUnitary_apply,
    toEuclideanLin_pauliX_ket]; congr 2; funext i; rw [Pi.add_apply, decide_eq_one_add]
private lemma norm_sq_encodedZeroKet (C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2) :
    ‖encodedZeroKet C₂ sX sZ‖ ^ 2 = 1 := by
  classical
  let _ : Fintype C₂ := Fintype.ofFinite C₂
  have ho : Orthonormal ℂ (fun x : C₂ ↦ ket fun i ↦ decide ((x.1 + sZ) i = 1)) :=
    (orthonormal_ket n).comp _ fun _ _ h ↦ Subtype.ext <| add_right_cancel
      ((zmod2BoolEquiv n).injective h)
  rw [encodedZeroKet_eq_sum, norm_smul, mul_pow, orthonormal_norm_sq_sum ho]; simp only [norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), norm_pow, norm_neg, norm_one, one_pow, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
lemma encodedZeroKet_ne_zero (C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2) :
    encodedZeroKet C₂ sX sZ ≠ 0 := by
  intro h0
  have h1 := norm_sq_encodedZeroKet C₂ sX sZ
  rw [h0, norm_zero, sq, mul_zero] at h1
  exact zero_ne_one h1
lemma encodedKet_ne_zero (C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2)
    (y : Fin k → (Fin n → ZMod 2)) (a : Fin k → ZMod 2) :
    encodedKet C₂ sX sZ y a ≠ 0 := by
  rw [encodedKet_def]
  exact fun h ↦ encodedZeroKet_ne_zero C₂ sX sZ
    ((applyUnitary (pauliE (cosetRep y a) 0)).injective (by simpa using h))
/-- Explicit sum expansion of `encodedKet`. -/
theorem encodedKet_eq_sum (C₂ : LinearCode (ZMod 2) (Fin n)) [Fintype C₂]
    (sX sZ : Fin n → ZMod 2) (y : Fin k → (Fin n → ZMod 2)) (a : Fin k → ZMod 2) :
    encodedKet C₂ sX sZ y a = ((Real.sqrt (Nat.card C₂) : ℂ)⁻¹) • ∑ x : C₂,
      ((-1 : ℂ) ^ hammingNorm (sX * x.1)) •
        ket (fun i ↦ decide ((cosetRep y a + x.1 + sZ) i = 1)) := by
  rw [encodedKet, encodedZeroKet_eq_sum, map_smul, map_sum]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [map_smul, applyUnitary_apply, pauliE_zero_right,
    toEuclideanLin_pauliX_ket]; congr 2; funext i; simp only [Pi.add_apply, add_assoc,
    decide_eq_one_add]
private lemma encodedKet_ofLp (C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2)
    (y : Fin k → (Fin n → ZMod 2)) (a : Fin k → ZMod 2) (v : Fin n → ZMod 2) :
    (v - cosetRep y a - sZ ∈ C₂ → (encodedKet C₂ sX sZ y a).ofLp (fun i ↦ decide (v i = 1)) =
      (Real.sqrt (Nat.card C₂) : ℂ)⁻¹ * (-1 : ℂ) ^ hammingNorm (sX * (v - cosetRep y a - sZ))) ∧
    (v - cosetRep y a - sZ ∉ C₂ →
      (encodedKet C₂ sX sZ y a).ofLp (fun i ↦ decide (v i = 1)) = 0) := by
  classical
  let _ : Fintype C₂ := Fintype.ofFinite C₂
  rw [encodedKet_eq_sum, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  have hinj : ∀ x : C₂, ((fun i ↦ decide (v i = 1)) =
      fun i ↦ decide ((cosetRep y a + x.1 + sZ) i = 1)) ↔ x.1 = v - cosetRep y a - sZ := fun x ↦
    ⟨fun h ↦ by rw [(zmod2BoolEquiv n).injective h]; abel,
     fun hx ↦ by rw [hx, show cosetRep y a + (v - cosetRep y a - sZ) + sZ = v by abel]⟩
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · rw [Finset.sum_eq_single ⟨v - cosetRep y a - sZ, hv⟩ (fun x _ hne ↦ ite_eq_right_iff.mpr
      fun h ↦ absurd ((hinj x).mp h) (Subtype.coe_ne_coe.mpr hne))
      (fun h ↦ absurd (Finset.mem_univ _) h),
      ite_eq_left_iff.mpr fun h ↦ absurd ((hinj _).mpr rfl) h]
  · rw [Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ((hinj x).mp h ▸ x.2) hv,
      mul_zero]

section
variable {C₁ C₂ : LinearCode (ZMod 2) (Fin n)}
/-- Absence of $-1$ from `signedCSSStabilizerGroup` when $C_2 \le C_1$. -/
theorem neg_one_notMem_signedCSSStabilizerGroup (hOrth : C₂ ≤ C₁) (sX sZ : Fin n → ZMod 2) :
    (-1 : Matrix.unitaryGroup (Fin n → Bool) ℂ) ∉ signedCSSStabilizerGroup C₁ C₂ sX sZ := by
  intro hm; have hfix := (mem_signedCSSCodeSpace_iff_forall_stabilizer.mp
    (signedCSSMap_ket_sZ C₁ C₂ sX sZ ▸ (range_signedCSSMap hOrth sX sZ).le ⟨_, rfl⟩)) (-1) hm
  have hneg : applyUnitary (-1 : Matrix.unitaryGroup (Fin n → Bool) ℂ) (encodedZeroKet C₂ sX sZ) =
      -(encodedZeroKet C₂ sX sZ) := by
    simpa [applyUnitary_one] using applyUnitary_eq_smul (U := -1) (V := 1) (c := -1)
      (neg_one_smul ℂ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).symm (encodedZeroKet C₂ sX sZ)
  have h2 : (2 : ℂ) • encodedZeroKet C₂ sX sZ = 0 := by
    rw [two_smul]; nth_rw 2 [← hfix]; rw [hneg, add_neg_cancel]
  have h0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  exact (zero_ne_one (α := ℝ)) <| by simpa [h0] using norm_sq_encodedZeroKet C₂ sX sZ
/-- Scaling identity $(\sqrt{|C_2|}\, P_{\mathcal{S}})^2 = |C_2|\, P_{\mathcal{S}}$. -/
theorem signedCSSMap_comp_self (hOrth : C₂ ≤ C₁) (sX sZ : Fin n → ZMod 2) :
    signedCSSMap C₁ C₂ sX sZ ∘ₗ signedCSSMap C₁ C₂ sX sZ =
      (Real.sqrt (Nat.card C₂) : ℂ) • signedCSSMap C₁ C₂ sX sZ := by
  rw [signedCSSMap, LinearMap.comp_smul, LinearMap.smul_comp, signedCSSProj_idempotent hOrth sX sZ]
/-- Non-idempotence of the rescaled map `signedCSSMap` whenever $C_2 \ne \perp$. -/
theorem signedCSSMap_not_idempotent (hOrth : C₂ ≤ C₁) (hC₂ : C₂ ≠ ⊥) (sX sZ : Fin n → ZMod 2) :
    signedCSSMap C₁ C₂ sX sZ ∘ₗ signedCSSMap C₁ C₂ sX sZ ≠ signedCSSMap C₁ C₂ sX sZ := by
  intro hidem; have hsmul := congrArg (fun f : QubitSpace n →ₗ[ℂ] QubitSpace n ↦
    f (ket fun i ↦ decide (sZ i = 1))) hidem
  rw [signedCSSMap_comp_self hOrth sX sZ, LinearMap.smul_apply, signedCSSMap_ket_sZ] at hsmul
  have hne : encodedZeroKet C₂ sX sZ ≠ 0 := fun h0 ↦
    (zero_ne_one (α := ℝ)) <| by simpa [h0] using norm_sq_encodedZeroKet C₂ sX sZ
  have h0 : ((Real.sqrt (Nat.card C₂) : ℂ) - 1) • encodedZeroKet C₂ sX sZ = 0 := by
    rw [sub_smul, one_smul, hsmul, sub_self]
  have hsq : Real.sqrt (Nat.card C₂) = 1 := Complex.ofReal_injective <|
    (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hne)).trans Complex.ofReal_one.symm
  have hcard1 : Nat.card C₂ = 1 := by exact_mod_cast
    (by rw [← Real.mul_self_sqrt (Nat.cast_nonneg _), hsq, mul_one] : (Nat.card C₂ : ℝ) = 1)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff C₂).mp hC₂
  exact absurd (@Finite.one_lt_card C₂ (Module.finite_of_finite (ZMod 2))
    ⟨⟨0, C₂.zero_mem⟩, ⟨x, hx⟩, fun h ↦ hx0 (congrArg Subtype.val h).symm⟩) (by omega)
/-- Concrete $[2, 1]$ CSS witness showing non-idempotence of `signedCSSMap`. -/
theorem signedCSSMap_not_idempotent_witness :
    let C₁ : LinearCode (ZMod 2) (Fin 2) := ⊤
    let C₂ : LinearCode (ZMod 2) (Fin 2) := repetitionCode (ZMod 2) (Fin 2)
    signedCSSMap C₁ C₂ 0 0 ∘ₗ signedCSSMap C₁ C₂ 0 0 ≠ signedCSSMap C₁ C₂ 0 0 := by
  intro C₁ C₂; exact signedCSSMap_not_idempotent le_top (fun h0 ↦ by
    have hm : (1 : Fin 2 → ZMod 2) ∈ C₂ := (mem_repetitionCode (ZMod 2) (Fin 2)).mpr ⟨1, rfl⟩
    rw [h0, Submodule.mem_bot] at hm; exact one_ne_zero (congrFun hm 0)) 0 0
/-- Orthonormality of `{|a⟩_L}` for any coset basis. -/
theorem orthonormal_encodedKet (sX sZ : Fin n → ZMod 2) {y : Fin k → (Fin n → ZMod 2)}
    (hy : IsCosetBasis C₁ C₂ y) : Orthonormal ℂ (encodedKet C₂ sX sZ y) := by
  rw [orthonormal_iff_ite]; intro a b; by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, encodedKet, (applyUnitary _).inner_map_map,
      inner_self_eq_norm_sq_to_K]
    simpa using congrArg ((↑) : ℝ → ℂ) (norm_sq_encodedZeroKet C₂ sX sZ)
  · simp only [hab, ↓reduceIte]; rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun c _ ↦ ?_
    let v := (zmod2BoolEquiv n).symm c
    rw [show c = fun i ↦ decide (v i = 1) from ((zmod2BoolEquiv n).apply_symm_apply c).symm]
    by_cases ha : v - cosetRep y a - sZ ∈ C₂
    · rw [(encodedKet_ofLp C₂ sX sZ y b v).2 fun hb ↦ hab ((hy.cosetRep_add_eq_iff ha hb).mp
        (show cosetRep y a + (v - cosetRep y a - sZ) = cosetRep y b + (v - cosetRep y b - sZ)
          by abel)).1, inner_zero_right]
    · rw [(encodedKet_ofLp C₂ sX sZ y a v).2 ha, inner_zero_left]
/-- Every encoded logical ket $|a\rangle_L$ lies in `signedCSSCodeSpace`. -/
theorem encodedKet_mem_signedCSSCodeSpace (hOrth : C₂ ≤ C₁) (sX sZ : Fin n → ZMod 2)
    {y : Fin k → (Fin n → ZMod 2)} (hy : IsCosetBasis C₁ C₂ y) (a : Fin k → ZMod 2) :
    encodedKet C₂ sX sZ y a ∈ signedCSSCodeSpace C₁ C₂ sX sZ := by
  have h0 := mem_signedCSSCodeSpace_iff.mp
    (signedCSSMap_ket_sZ C₁ C₂ sX sZ ▸ (range_signedCSSMap hOrth sX sZ).le ⟨_, rfl⟩)
  rw [mem_signedCSSCodeSpace_iff, encodedKet, pauliE_zero_right]
  refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · have hc : Commute (signedPauliX sX x) (pauliX (cosetRep y a)) := by
      have hm := congrArg Subtype.val (commute_pauliX_self x (cosetRep y a)).eq
      simp only [Matrix.UnitaryGroup.mul_val] at hm
      rw [← signedPauliX_zero_sig]; apply Subtype.ext; simp only [Matrix.UnitaryGroup.mul_val,
        coe_signedPauliX, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        pauliE_zero_right]; rw [mul_comm ((-1 : ℂ) ^ hammingNorm (sX * x)), hm]
    rw [← applyUnitary_mul_apply, hc.eq, applyUnitary_mul_apply, h0.1 x hx]
  · have hc : Commute (signedPauliZ sZ z) (pauliX (cosetRep y a)) := by
      rw [← signedPauliX_zero_sig]
      exact ((commute_signedPauliX_signedPauliZ_iff 0 sZ _ z).mpr
        (Submodule.mem_euclideanDual.mp hz _ (hy.cosetRep_mem a))).symm
    rw [← applyUnitary_mul_apply, hc.eq, applyUnitary_mul_apply, h0.2 z hz]
/-- Span completeness of `{|a⟩_L}` in `signedCSSCodeSpace`. -/
theorem span_range_encodedKet (hOrth : C₂ ≤ C₁) (sX sZ : Fin n → ZMod 2)
    {y : Fin k → (Fin n → ZMod 2)} (hy : IsCosetBasis C₁ C₂ y) :
    Submodule.span ℂ (Set.range (encodedKet C₂ sX sZ y)) = signedCSSCodeSpace C₁ C₂ sX sZ := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨a, ha⟩ ↦
    ha ▸ encodedKet_mem_signedCSSCodeSpace hOrth sX sZ hy a) fun ψ hψ ↦ ?_
  have hamp := mem_signedCSSCodeSpace_iff_ofLp.mp hψ
  suffices ψ = ∑ a : Fin k → ZMod 2, ((Real.sqrt (Nat.card C₂) : ℂ) *
      ψ.ofLp (fun i ↦ decide ((cosetRep y a + sZ) i = 1))) • encodedKet C₂ sX sZ y a by
    rw [this]; exact Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  refine qubitSpace_ext_zmod2 fun v ↦ ?_; rw [WithLp.ofLp_sum, Finset.sum_apply]
  by_cases hv : v - sZ ∈ C₁
  · obtain ⟨⟨a₀, x₀⟩, hax₀, _⟩ := hy.existsUnique_decomp hv
    have hd : v - cosetRep y a₀ - sZ = x₀.1 := by rw [sub_right_comm, hax₀, add_sub_cancel_left]
    rw [Finset.sum_eq_single a₀ _ fun h ↦ absurd (Finset.mem_univ _) h]
    · rw [PiLp.smul_apply, smul_eq_mul, (encodedKet_ofLp C₂ sX sZ y a₀ v).1 (hd ▸ x₀.2), hd,
        show v = (cosetRep y a₀ + sZ) + x₀.1 by rw [← hd]; abel, hamp.2 x₀.1 x₀.2 _]
      field_simp [sqrt_natCard_ne_zero C₂]
    · intro a _ ha; rw [PiLp.smul_apply, smul_eq_mul, (encodedKet_ofLp C₂ sX sZ y a v).2 fun hm ↦
        ha ((hy.cosetRep_add_eq_iff hm x₀.2).mp (by rw [← hax₀]; abel)).1, mul_zero]
  · rw [hamp.1 v hv]; symm; exact Finset.sum_eq_zero fun a _ ↦ by
      rw [PiLp.smul_apply, smul_eq_mul, (encodedKet_ofLp C₂ sX sZ y a v).2 fun hm ↦ hv <| by
        rw [show v - sZ = cosetRep y a + (v - cosetRep y a - sZ) by abel]
        exact C₁.add_mem (hy.cosetRep_mem a) (hOrth hm), mul_zero]
/-- Dimension formula $\dim \mathcal{Q}_{\mathcal{S}} = 2^{\dim C_1 - \dim C_2}$. -/
theorem finrank_signedCSSCodeSpace (hOrth : C₂ ≤ C₁) (sX sZ : Fin n → ZMod 2) :
    Module.finrank ℂ (signedCSSCodeSpace C₁ C₂ sX sZ) =
      2 ^ (Module.finrank (ZMod 2) C₁ - Module.finrank (ZMod 2) C₂) := by
  obtain ⟨y, hy⟩ := exists_isCosetBasis hOrth
  rw [← span_range_encodedKet hOrth sX sZ hy,
    finrank_span_eq_card (orthonormal_encodedKet sX sZ hy).linearIndependent,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]
end

/-- $\mathbb{C}$-linear encoding map on `QubitSpace k` sending $|a\rangle$ to $|a\rangle_L$. -/
noncomputable def encodeLinearMap (C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2)
    (y : Fin k → (Fin n → ZMod 2)) : QubitSpace k →ₗ[ℂ] QubitSpace n where
  toFun ψ := ∑ a : Fin k → ZMod 2, ψ.ofLp (fun i ↦ decide (a i = 1)) • encodedKet C₂ sX sZ y a
  map_add' _ _ := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [PiLp.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, RingHom.id_apply]
lemma encodeLinearMap_def (C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2)
    (y : Fin k → (Fin n → ZMod 2)) (ψ : QubitSpace k) :
    encodeLinearMap C₂ sX sZ y ψ =
      ∑ a : Fin k → ZMod 2, ψ.ofLp (fun i ↦ decide (a i = 1)) • encodedKet C₂ sX sZ y a := by
  rfl
@[simp] lemma encodeLinearMap_ket (C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2)
    (y : Fin k → (Fin n → ZMod 2)) (a : Fin k → ZMod 2) :
    encodeLinearMap C₂ sX sZ y (ket (fun i ↦ decide (a i = 1))) = encodedKet C₂ sX sZ y a := by
  change ∑ b, (ket (zmod2BoolEquiv k a)).ofLp (zmod2BoolEquiv k b) • encodedKet C₂ sX sZ y b = _
  rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [ket_apply, (zmod2BoolEquiv k).injective.ne hb])
    fun h ↦ absurd (Finset.mem_univ _) h]; simp [ket_apply]
/-- Predicate that `U_phys` preserves $\mathcal{Q}_{\mathcal{S}}$ and realizes `U_log`. -/
def RealizesLogicalUnitary (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2)
    (y : Fin k → (Fin n → ZMod 2)) (U_phys : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (U_log : Matrix.unitaryGroup (Fin k → Bool) ℂ) : Prop :=
  IsLogicalOperator C₁ C₂ sX sZ U_phys ∧
    ∃ γ : unitary ℂ, ∀ ψ : QubitSpace k, applyUnitary U_phys (encodeLinearMap C₂ sX sZ y ψ) =
      (γ : ℂ) • encodeLinearMap C₂ sX sZ y (applyUnitary U_log ψ)
lemma realizesLogicalUnitary_iff (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2)
    (y : Fin k → (Fin n → ZMod 2)) (U_phys : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (U_log : Matrix.unitaryGroup (Fin k → Bool) ℂ) :
    RealizesLogicalUnitary C₁ C₂ sX sZ y U_phys U_log ↔
      IsLogicalOperator C₁ C₂ sX sZ U_phys ∧
        ∃ γ : unitary ℂ, ∀ ψ : QubitSpace k, applyUnitary U_phys (encodeLinearMap C₂ sX sZ y ψ) =
          (γ : ℂ) • encodeLinearMap C₂ sX sZ y (applyUnitary U_log ψ) := by
  exact Iff.rfl
lemma RealizesLogicalUnitary.one (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2)
    (y : Fin k → (Fin n → ZMod 2)) : RealizesLogicalUnitary C₁ C₂ sX sZ y 1 1 :=
  ⟨fun _ hψ ↦ by simpa using hψ, ⟨1, fun _ ↦ by simp⟩⟩

section
variable {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} {y : Fin k → (Fin n → ZMod 2)}
/-- Isometric logical encoding map `QubitSpace k →ₗᵢ[ℂ] QubitSpace n`. -/
noncomputable def encodeMap (sX sZ : Fin n → ZMod 2) (hy : IsCosetBasis C₁ C₂ y) :
    QubitSpace k →ₗᵢ[ℂ] QubitSpace n where
  toLinearMap := encodeLinearMap C₂ sX sZ y
  norm_map' ψ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖∑ a : Fin k → ZMod 2,
      ψ.ofLp (zmod2BoolEquiv k a) • encodedKet C₂ sX sZ y a‖ ^ 2 = ‖ψ‖ ^ 2
    rw [orthonormal_norm_sq_sum (orthonormal_encodedKet sX sZ hy), PiLp.norm_sq_eq_of_L2]
    exact Fintype.sum_equiv (zmod2BoolEquiv k) _ _ fun _ ↦ rfl
@[simp] lemma encodeMap_ket (sX sZ : Fin n → ZMod 2) (hy : IsCosetBasis C₁ C₂ y)
    (a : Fin k → ZMod 2) : encodeMap sX sZ hy (ket (fun i ↦ decide (a i = 1))) =
    encodedKet C₂ sX sZ y a := encodeLinearMap_ket C₂ sX sZ y a
lemma encodeLinearMap_range (hOrth : C₂ ≤ C₁) (sX sZ : Fin n → ZMod 2)
    (hy : IsCosetBasis C₁ C₂ y) :
    LinearMap.range (encodeLinearMap C₂ sX sZ y) = signedCSSCodeSpace C₁ C₂ sX sZ := by
  rw [← span_range_encodedKet hOrth sX sZ hy]
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨_, rfl⟩
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · rintro _ ⟨a, rfl⟩; exact ⟨ket fun i ↦ decide (a i = 1), encodeLinearMap_ket _ _ _ _ _⟩
lemma RealizesLogicalUnitary.mul {sX sZ : Fin n → ZMod 2}
    {U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ} {V₁ V₂ : Matrix.unitaryGroup (Fin k → Bool) ℂ}
    (h₁ : RealizesLogicalUnitary C₁ C₂ sX sZ y U₁ V₁)
    (h₂ : RealizesLogicalUnitary C₁ C₂ sX sZ y U₂ V₂) :
    RealizesLogicalUnitary C₁ C₂ sX sZ y (U₁ * U₂) (V₁ * V₂) :=
  let ⟨γ₁, hγ₁⟩ := h₁.2; let ⟨γ₂, hγ₂⟩ := h₂.2
  ⟨fun ψ hψ ↦ by rw [applyUnitary_mul_apply]; exact h₁.1 _ (h₂.1 ψ hψ), ⟨γ₁ * γ₂, fun ψ ↦ by
    rw [applyUnitary_mul_apply, hγ₂, map_smul, hγ₁, smul_smul, applyUnitary_mul_apply,
      Submonoid.coe_mul, mul_comm (γ₂ : ℂ) (γ₁ : ℂ)]⟩⟩
/-- Logical unitary realization criterion on logical computational basis states. -/
theorem realizesLogicalUnitary_of_basis (hOrth : C₂ ≤ C₁) (sX sZ : Fin n → ZMod 2)
    (hy : IsCosetBasis C₁ C₂ y) {U_phys : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    {U_log : Matrix.unitaryGroup (Fin k → Bool) ℂ} (γ : unitary ℂ)
    (hbasis : ∀ a : Fin k → ZMod 2, applyUnitary U_phys (encodedKet C₂ sX sZ y a) = (γ : ℂ) •
      encodeLinearMap C₂ sX sZ y (applyUnitary U_log (ket (fun i ↦ decide (a i = 1))))) :
    RealizesLogicalUnitary C₁ C₂ sX sZ y U_phys U_log := by
  have hlin : ∀ ψ : QubitSpace k, applyUnitary U_phys (encodeLinearMap C₂ sX sZ y ψ) =
      (γ : ℂ) • encodeLinearMap C₂ sX sZ y (applyUnitary U_log ψ) := fun ψ ↦ by
    have hs := sum_ket_ofLp (zmod2BoolEquiv k) ψ; conv_lhs => rw [hs]
    conv_rhs => rw [hs]
    simp_rw [map_sum, map_smul, Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [zmod2BoolEquiv, Equiv.coe_fn_mk, encodeLinearMap_ket, hbasis a, smul_comm]
  refine ⟨fun φ hφ ↦ ?_, ⟨γ, hlin⟩⟩
  rw [← encodeLinearMap_range hOrth sX sZ hy] at hφ ⊢; obtain ⟨ψ, rfl⟩ := hφ; rw [hlin]
  exact ⟨(γ : ℂ) • applyUnitary U_log ψ, by simp⟩
end

private def splitBits (c : Fin (2 * n) → Bool) : (Fin n → Bool) × (Fin n → Bool) :=
  (fun j ↦ c ⟨j.1, by omega⟩, fun j ↦ c ⟨n + j.1, by omega⟩)
/-- Concatenation of two $n$-bit vectors into a $(2n)$-bit vector. -/
def joinBits (x y : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun i ↦ if h : i.1 < n then x ⟨i.1, h⟩ else y ⟨i.1 - n, by omega⟩
lemma joinBits_def (x y : Fin n → Bool) (i : Fin (2 * n)) :
    joinBits x y i = if h : i.1 < n then x ⟨i.1, h⟩ else y ⟨i.1 - n, by omega⟩ := by rfl
private def splitBitsEquiv (m : ℕ) : (Fin (2 * m) → Bool) ≃ (Fin m → Bool) × (Fin m → Bool) where
  toFun := splitBits
  invFun p := joinBits p.1 p.2
  left_inv c := funext fun i ↦ by
    dsimp [splitBits, joinBits]; split_ifs with h
    · rfl
    · exact congrArg c (Fin.ext (Nat.add_sub_cancel' (not_lt.mp h)))
  right_inv p := Prod.ext (funext fun _ ↦ by simp [splitBits, joinBits]) (funext fun j ↦ by
    dsimp [splitBits, joinBits]; split_ifs with h
    · omega
    · exact congrArg p.2 (Fin.ext (Nat.add_sub_cancel_left m j.1)))
private lemma sum_splitBits (f g : (Fin n → Bool) → ℂ) :
    (∑ c : Fin (2 * n) → Bool, f (splitBits c).1 * g (splitBits c).2) = (∑ x, f x) * (∑ y, g y) :=
  by rw [Fintype.sum_equiv (splitBitsEquiv n) (fun c ↦ f (splitBits c).1 * g (splitBits c).2)
    (fun p ↦ f p.1 * g p.2) fun _ ↦ rfl, Fintype.sum_prod_type, Finset.sum_mul_sum]
/-- Tensor product $\psi \otimes \varphi \in \mathrm{QubitSpace}(2n)$ of two $n$-qubit states. -/
noncomputable def tensorProductQubit (ψ φ : QubitSpace n) : QubitSpace (2 * n) :=
  WithLp.toLp 2 fun c ↦ ψ.ofLp (splitBits c).1 * φ.ofLp (splitBits c).2
@[simp] lemma tensorProductQubit_apply (ψ φ : QubitSpace n) (c : Fin (2 * n) → Bool) :
    (tensorProductQubit ψ φ).ofLp c =
      ψ.ofLp (fun j ↦ c ⟨j.1, by omega⟩) * φ.ofLp (fun j ↦ c ⟨n + j.1, by omega⟩) := by
  rw [tensorProductQubit]; rfl
lemma inner_tensorProductQubit (ψ₁ φ₁ ψ₂ φ₂ : QubitSpace n) :
    ⟪tensorProductQubit ψ₁ φ₁, tensorProductQubit ψ₂ φ₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, ← sum_splitBits]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [tensorProductQubit_apply, tensorProductQubit_apply, splitBits]
  simp only [RCLike.inner_apply, map_mul]; ring
lemma tensorProductQubit_ket (x y : Fin n → Bool) :
    tensorProductQubit (ket x) (ket y) = ket (joinBits x y) := by
  have hiff : ∀ c, c = joinBits x y ↔ splitBits c = (x, y) := fun c ↦
    show c = (splitBitsEquiv n).symm (x, y) ↔ splitBitsEquiv n c = (x, y) from
      (splitBitsEquiv n).eq_symm_apply
  ext c; rw [tensorProductQubit_apply, ket_apply, ket_apply, ket_apply]
  simp only [hiff, Prod.ext_iff]
  change (if (splitBits c).1 = x then (1 : ℂ) else 0) * (if (splitBits c).2 = y then 1 else 0) = _
  by_cases h1 : (splitBits c).1 = x <;> by_cases h2 : (splitBits c).2 = y <;> simp [h1, h2]
/-- Linear two-block encoding map on `QubitSpace (2 * k)`. -/
noncomputable def twoBlockEncodeLinearMap (C₂ : LinearCode (ZMod 2) (Fin n))
    (sX sZ : Fin n → ZMod 2) (y : Fin k → (Fin n → ZMod 2)) :
    QubitSpace (2 * k) →ₗ[ℂ] QubitSpace (2 * n) where
  toFun ψ := ∑ a : Fin k → ZMod 2, ∑ b : Fin k → ZMod 2,
    ψ.ofLp (joinBits (fun i ↦ decide (a i = 1)) (fun i ↦ decide (b i = 1))) •
      tensorProductQubit (encodedKet C₂ sX sZ y a) (encodedKet C₂ sX sZ y b)
  map_add' _ _ := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [PiLp.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, RingHom.id_apply]
lemma twoBlockEncodeLinearMap_def (C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2)
    (y : Fin k → (Fin n → ZMod 2)) (ψ : QubitSpace (2 * k)) :
    twoBlockEncodeLinearMap C₂ sX sZ y ψ =
      ∑ a : Fin k → ZMod 2, ∑ b : Fin k → ZMod 2,
        ψ.ofLp (joinBits (fun i ↦ decide (a i = 1)) (fun i ↦ decide (b i = 1))) •
          tensorProductQubit (encodedKet C₂ sX sZ y a) (encodedKet C₂ sX sZ y b) := by
  rfl
/-- Isometric two-block encoding map `QubitSpace (2 * k) →ₗᵢ[ℂ] QubitSpace (2 * n)`. -/
noncomputable def twoBlockEncodeMap {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (sX sZ : Fin n → ZMod 2)
    {y : Fin k → (Fin n → ZMod 2)} (hy : IsCosetBasis C₁ C₂ y) :
    QubitSpace (2 * k) →ₗᵢ[ℂ] QubitSpace (2 * n) where
  toLinearMap := twoBlockEncodeLinearMap C₂ sX sZ y
  norm_map' ψ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    let f : (Fin k → ZMod 2) × (Fin k → ZMod 2) → QubitSpace (2 * n) :=
      fun p ↦ tensorProductQubit (encodedKet C₂ sX sZ y p.1) (encodedKet C₂ sX sZ y p.2)
    have ho : Orthonormal ℂ f := orthonormal_iff_ite.mpr fun p q ↦ by
      dsimp only [f]; rw [inner_tensorProductQubit, orthonormal_iff_ite.mp
        (orthonormal_encodedKet sX sZ hy) p.1 q.1, orthonormal_iff_ite.mp
        (orthonormal_encodedKet sX sZ hy) p.2 q.2]
      by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [Prod.ext_iff, h1, h2]
    change ‖∑ a, ∑ b, ψ.ofLp (joinBits (zmod2BoolEquiv k a) (zmod2BoolEquiv k b)) • f (a, b)‖ ^ 2
      = ‖ψ‖ ^ 2
    rw [← Fintype.sum_prod_type', orthonormal_norm_sq_sum ho, PiLp.norm_sq_eq_of_L2]
    exact Fintype.sum_equiv ((Equiv.prodCongr (zmod2BoolEquiv k) (zmod2BoolEquiv k)).trans
      (splitBitsEquiv k).symm) _ _ fun _ ↦ rfl
lemma twoBlockEncodeLinearMap_tensorProductQubit (C₂ : LinearCode (ZMod 2) (Fin n))
    (sX sZ : Fin n → ZMod 2) (y : Fin k → (Fin n → ZMod 2)) (ψ₁ ψ₂ : QubitSpace k) :
    twoBlockEncodeLinearMap C₂ sX sZ y (tensorProductQubit ψ₁ ψ₂) =
      tensorProductQubit (encodeLinearMap C₂ sX sZ y ψ₁) (encodeLinearMap C₂ sX sZ y ψ₂) := by
  have hj1 : ∀ x₁ x₂ : Fin k → Bool, (fun j : Fin k ↦ joinBits x₁ x₂ ⟨j.1, by omega⟩) = x₁ :=
    fun x₁ x₂ ↦ congrArg Prod.fst ((splitBitsEquiv k).right_inv (x₁, x₂))
  have hj2 : ∀ x₁ x₂ : Fin k → Bool, (fun j : Fin k ↦ joinBits x₁ x₂ ⟨k + j.1, by omega⟩) = x₂ :=
    fun x₁ x₂ ↦ congrArg Prod.snd ((splitBitsEquiv k).right_inv (x₁, x₂))
  ext c; simp only [twoBlockEncodeLinearMap, encodeLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, tensorProductQubit_apply,
    hj1, hj2]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] lemma twoBlockEncodeMap_ket {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (sX sZ : Fin n → ZMod 2)
    {y : Fin k → (Fin n → ZMod 2)} (hy : IsCosetBasis C₁ C₂ y) (a b : Fin k → ZMod 2) :
    twoBlockEncodeMap sX sZ hy (tensorProductQubit (ket (fun i ↦ decide (a i = 1)))
      (ket (fun i ↦ decide (b i = 1)))) =
      tensorProductQubit (encodedKet C₂ sX sZ y a) (encodedKet C₂ sX sZ y b) := by
  change twoBlockEncodeLinearMap C₂ sX sZ y _ = _
  rw [twoBlockEncodeLinearMap_tensorProductQubit, encodeLinearMap_ket, encodeLinearMap_ket]
/-- Block tensor product unitary $U \otimes V \in \mathrm{U}(2^{2n})$ on two $n$-qubit blocks. -/
noncomputable def blockTensorUnitary (U V : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    Matrix.unitaryGroup (Fin (2 * n) → Bool) ℂ :=
  ⟨Matrix.of fun a b ↦ U.1 (splitBits a).1 (splitBits b).1 * V.1 (splitBits a).2 (splitBits b).2,
    by
      classical
      have hu : ∀ (W : Matrix.unitaryGroup (Fin n → Bool) ℂ) p q,
          ∑ r, W.1 p r * W.1ᴴ r q = if p = q then 1 else 0 := fun W p q ↦ by
        simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose] using
          congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp W.2) p) q
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; ext a b; rw [Matrix.mul_apply]
      simp_rw [Matrix.conjTranspose_apply, Matrix.of_apply, show ∀ c, (U.1 (splitBits a).1
        (splitBits c).1 * V.1 (splitBits a).2 (splitBits c).2) * star (U.1 (splitBits b).1
        (splitBits c).1 * V.1 (splitBits b).2 (splitBits c).2) = (U.1 (splitBits a).1
        (splitBits c).1 * U.1ᴴ (splitBits c).1 (splitBits b).1) * (V.1 (splitBits a).2
        (splitBits c).2 * V.1ᴴ (splitBits c).2 (splitBits b).2) from fun _ ↦ by
        simp only [Matrix.conjTranspose_apply, star_mul]; ring]
      rw [sum_splitBits (fun p ↦ U.1 (splitBits a).1 p * U.1ᴴ p (splitBits b).1)
        (fun p ↦ V.1 (splitBits a).2 p * V.1ᴴ p (splitBits b).2), hu U, hu V, Matrix.one_apply]
      have hiff : a = b ↔ (splitBits a).1 = (splitBits b).1 ∧ (splitBits a).2 = (splitBits b).2 :=
        ⟨fun h ↦ by subst h; simp, fun ⟨h1, h2⟩ ↦ (splitBitsEquiv n).injective (Prod.ext h1 h2)⟩
      by_cases h1 : (splitBits a).1 = (splitBits b).1 <;>
        by_cases h2 : (splitBits a).2 = (splitBits b).2 <;> simp [hiff, h1, h2]⟩
lemma coe_blockTensorUnitary_apply (U V : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (a b : Fin (2 * n) → Bool) :
    (blockTensorUnitary U V : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ) a b =
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        (fun j ↦ a ⟨j.1, by omega⟩) (fun j ↦ b ⟨j.1, by omega⟩) *
      (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        (fun j ↦ a ⟨n + j.1, by omega⟩) (fun j ↦ b ⟨n + j.1, by omega⟩) := by
  rfl
lemma applyUnitary_blockTensorUnitary_tensorProductQubit
    (U V : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ φ : QubitSpace n) :
    applyUnitary (blockTensorUnitary U V) (tensorProductQubit ψ φ) =
      tensorProductQubit (applyUnitary U ψ) (applyUnitary V φ) := by
  ext c; rw [applyUnitary_apply]
  change ((blockTensorUnitary U V).1 *ᵥ (tensorProductQubit ψ φ).ofLp) c = _
  rw [Matrix.mulVec, dotProduct]
  simp_rw [show ∀ d, (blockTensorUnitary U V).1 c d * (tensorProductQubit ψ φ).ofLp d =
    (U.1 (splitBits c).1 (splitBits d).1 * ψ.ofLp (splitBits d).1) *
    (V.1 (splitBits c).2 (splitBits d).2 * φ.ofLp (splitBits d).2) from fun _ ↦ by
      change (U.1 _ _ * V.1 _ _) * (ψ.ofLp _ * φ.ofLp _) = _; ring]
  rw [sum_splitBits (fun p ↦ U.1 (splitBits c).1 p * ψ.ofLp p)
    (fun p ↦ V.1 (splitBits c).2 p * φ.ofLp p)]
  simp only [tensorProductQubit_apply, applyUnitary_apply]; rfl
/-- Two-block transversal $\mathrm{CZ}$ operator $\mathrm{CZ}^{\otimes n}$. -/
noncomputable def blockTransversalCZ (m : ℕ) : Matrix.unitaryGroup (Fin (2 * m) → Bool) ℂ :=
  ⟨Matrix.diagonal fun a ↦ ∏ j : Fin m, if a ⟨j.1, by omega⟩ && a ⟨m + j.1, by omega⟩ then
      (-1 : ℂ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext a
    simp only [Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦ by
      cases a ⟨j.1, by omega⟩ <;> cases a ⟨m + j.1, by omega⟩ <;> simp⟩
lemma blockTransversalCZ_def (m : ℕ) :
    (blockTransversalCZ m : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ) =
      Matrix.diagonal fun a ↦ ∏ j : Fin m,
        if a ⟨j.1, by omega⟩ && a ⟨m + j.1, by omega⟩ then (-1 : ℂ) else 1 := by
  rfl
lemma coe_blockTransversalCZ_apply (a b : Fin (2 * n) → Bool) :
    (blockTransversalCZ n : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ) a b =
      if a = b then ∏ j : Fin n, (if a ⟨j.1, by omega⟩ && a ⟨n + j.1, by omega⟩ then (-1 : ℂ)
        else 1) else 0 := by change Matrix.diagonal _ a b = _; rw [Matrix.diagonal_apply]
/-- Action of `blockTransversalCZ n` on computational-basis tensor kets. -/
theorem applyUnitary_blockTransversalCZ_tensorProductQubit (x y : Fin n → ZMod 2) :
    applyUnitary (blockTransversalCZ n)
      (tensorProductQubit (ket (fun i ↦ decide (x i = 1))) (ket (fun i ↦ decide (y i = 1)))) =
      ((-1 : ℂ) ^ hammingNorm (x * y)) • tensorProductQubit (ket (fun i ↦ decide (x i = 1)))
        (ket (fun i ↦ decide (y i = 1))) := by
  rw [tensorProductQubit_ket, applyUnitary_ket]; simp only [coe_blockTransversalCZ_apply, ite_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; congr 1
  have hf : ∀ j : Fin n, (if joinBits (fun i ↦ decide (x i = 1)) (fun i ↦ decide (y i = 1))
      ⟨j.1, by omega⟩ && joinBits (fun i ↦ decide (x i = 1)) (fun i ↦ decide (y i = 1))
      ⟨n + j.1, by omega⟩ then (-1 : ℂ) else 1) = if (x * y) j ≠ 0 then -1 else 1 := fun j ↦ by
    simp only [joinBits, j.isLt, ↓reduceDIte, show ¬ n + j.1 < n by omega, Nat.add_sub_cancel_left]
    rcases zmod2_cases (x j) with hx | hx <;> rcases zmod2_cases (y j) with hy | hy <;>
      simp [hx, hy]
  rw [Finset.prod_congr rfl fun j _ ↦ hf j, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const, hammingNorm]
/-- Two-block transversal $\mathrm{CZ}$ belongs to the $(2n)$-qubit Clifford group. -/
theorem blockTransversalCZ_mem_cliffordGroup (m : ℕ) :
    blockTransversalCZ m ∈ cliffordGroup (2 * m) := by
  have hinv : (blockTransversalCZ m)⁻¹ = blockTransversalCZ m := inv_eq_of_mul_eq_one_left <|
    Subtype.ext <| by
      rw [Matrix.UnitaryGroup.mul_val]; change Matrix.diagonal _ * Matrix.diagonal _ = 1
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext a
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun j _ ↦ by
        cases a ⟨j.1, by omega⟩ <;> cases a ⟨m + j.1, by omega⟩ <;> simp
  have hIp : ∀ t : ℕ, Complex.I ^ t = pauliPhase (t : ZMod 4) := fun t ↦ by
    rw [pauliPhase_def, ZMod.val_natCast, ← Nat.div_add_mod t 4, pow_add, pow_mul]; simp
  have hneg : ∀ u : ZMod 2, (-1 : ℂ) ^ u.val = pauliPhase (if u = 0 then 0 else 2) := fun u ↦ by
    rcases zmod2_cases u with rfl | rfl <;> simp [show (1 : ZMod 2).val = 1 from rfl]
  have hcz : ∀ u : Fin (2 * m) → ZMod 2, applyUnitary (blockTransversalCZ m)
      (ket (fun i ↦ decide (u i = 1))) = pauliPhase (if (fun j : Fin m ↦ u ⟨j.1, by omega⟩) ⬝ᵥ
      (fun j : Fin m ↦ u ⟨m + j.1, by omega⟩) = 0 then 0 else 2) •
      ket (fun i ↦ decide (u i = 1)) := fun u ↦ by
    have heq : ket (fun i ↦ decide (u i = 1)) = tensorProductQubit
        (ket (fun j : Fin m ↦ decide (u ⟨j.1, by omega⟩ = 1)))
        (ket (fun j : Fin m ↦ decide (u ⟨m + j.1, by omega⟩ = 1))) := by
      rw [tensorProductQubit_ket]; congr 1; funext i; dsimp [joinBits]; split_ifs with h
      · rfl
      · exact congrArg (fun r ↦ decide (u r = 1)) (Fin.ext (Nat.add_sub_cancel' (not_lt.mp h))).symm
    rw [heq, applyUnitary_blockTransversalCZ_tensorProductQubit, neg_one_pow_hammingNorm_mul]
  rw [mem_cliffordGroup_iff_mem_cliffordHierarchy_two, mem_cliffordHierarchy_succ_iff le_rfl]
  simp_rw [mem_cliffordHierarchy_one_iff]; intro P hP
  obtain ⟨κ, a, b, hP⟩ := mem_pauliQubitGroup_iff_pauliE.mp hP
  let sw : (Fin (2 * m) → ZMod 2) → Fin (2 * m) → ZMod 2 := fun u i ↦
    if h : i.1 < m then u ⟨m + i.1, by omega⟩ else u ⟨i.1 - m, by omega⟩
  let q : (Fin (2 * m) → ZMod 2) → ZMod 2 := fun u ↦
    (fun j : Fin m ↦ u ⟨j.1, by omega⟩) ⬝ᵥ (fun j : Fin m ↦ u ⟨m + j.1, by omega⟩)
  let κ' : ZMod 4 := κ + (if q a = 0 then 0 else 2) +
    ((∑ i, (a i).val * (b i).val : ℕ) : ZMod 4) -
    ((∑ i, (a i).val * ((b + sw a) i).val : ℕ) : ZMod 4)
  refine mem_pauliQubitGroup_iff_pauliE.mpr ⟨κ', a, b + sw a, ?_⟩
  have hket : ∀ c : Fin (2 * m) → Bool, applyUnitary (blockTransversalCZ m * P *
      (blockTransversalCZ m)⁻¹) (ket c) = (Complex.I ^ κ'.val) •
      applyUnitary (pauliE a (b + sw a)) (ket c) := fun c ↦ by
    let v := (zmod2BoolEquiv (2 * m)).symm c
    have hc : c = fun i ↦ decide (v i = 1) := ((zmod2BoolEquiv (2 * m)).apply_symm_apply c).symm
    have hxor : (fun i ↦ xor (decide (a i = 1)) (decide (v i = 1))) =
        fun i ↦ decide ((a + v) i = 1) := funext fun i ↦ by rw [Pi.add_apply, decide_eq_one_add]
    have hq : q (a + v) + q v = q a + sw a ⬝ᵥ v := by
      have hs : sw a ⬝ᵥ v = (∑ j : Fin m, a ⟨m + j.1, by omega⟩ * v ⟨j.1, by omega⟩) +
          ∑ j : Fin m, a ⟨j.1, by omega⟩ * v ⟨m + j.1, by omega⟩ := by
        rw [dotProduct, ← Fintype.sum_equiv (finCongr (two_mul m)).symm _ (fun r ↦ sw a r * v r)
          fun _ ↦ rfl, Fin.sum_univ_add]; congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ by
            have h1 : (finCongr (two_mul m)).symm (Fin.castAdd m j) = ⟨j.1, by omega⟩ := Fin.ext rfl
            rw [h1]; simp [sw, j.isLt]
        · exact Finset.sum_congr rfl fun j _ ↦ by
            have h2 : (finCongr (two_mul m)).symm (Fin.natAdd m j) = ⟨m + j.1, by omega⟩ :=
              Fin.ext rfl
            rw [h2]; simp [sw, show ¬ m + j.1 < m by omega]
      rw [hs]; dsimp only [q, dotProduct]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦
        (by decide : ∀ x y z w : ZMod 2, (x + z) * (y + w) + z * w = x * y + (y * z + x * w))
          _ _ _ _
    rw [hinv, applyUnitary_mul_apply, applyUnitary_mul_apply, hc, hcz, map_smul,
      applyUnitary_eq_smul hP, map_smul, applyUnitary_pauliE_ket, applyUnitary_pauliE_ket, map_smul,
      map_smul, hxor, hcz, smul_smul, smul_smul, smul_smul, smul_smul]; congr 1
    simp_rw [ite_decide_eq_one, ← pauliPhase_def, hIp, hneg, ← pauliPhase_add]
    congr 1
    have hadd : (if q (a + v) = 0 then (0 : ZMod 4) else 2) + (if q v = 0 then 0 else 2) +
        (if b ⬝ᵥ v = 0 then 0 else 2) = (if q a = 0 then 0 else 2) +
        (if (b + sw a) ⬝ᵥ v = 0 then 0 else 2) := by
      rw [zmod4_two_ite_add, hq, ← zmod4_two_ite_add, add_assoc, zmod4_two_ite_add,
        add_comm (sw a ⬝ᵥ v), ← add_dotProduct]
    dsimp only [q, κ'] at hadd ⊢; linear_combination hadd
  ext y x; have h := congrArg (fun ψ : QubitSpace (2 * m) ↦ ψ.ofLp y) (hket x)
  simpa [applyUnitary_ket, ket_apply, Matrix.smul_apply] using h
/-- Logical realization predicate for two-block unitaries across two identical code blocks. -/
def RealizesLogicalTwoBlockUnitary (C₂ : LinearCode (ZMod 2) (Fin n)) (sX sZ : Fin n → ZMod 2)
    (y : Fin k → (Fin n → ZMod 2)) (U_phys : Matrix.unitaryGroup (Fin (2 * n) → Bool) ℂ)
    (U_log : Matrix.unitaryGroup (Fin (2 * k) → Bool) ℂ) : Prop :=
  ∃ γ : unitary ℂ, ∀ ψ : QubitSpace (2 * k), applyUnitary U_phys (twoBlockEncodeLinearMap C₂
    sX sZ y ψ) = (γ : ℂ) • twoBlockEncodeLinearMap C₂ sX sZ y (applyUnitary U_log ψ)
lemma realizesLogicalTwoBlockUnitary_iff (C₂ : LinearCode (ZMod 2) (Fin n))
    (sX sZ : Fin n → ZMod 2) (y : Fin k → (Fin n → ZMod 2))
    (U_phys : Matrix.unitaryGroup (Fin (2 * n) → Bool) ℂ)
    (U_log : Matrix.unitaryGroup (Fin (2 * k) → Bool) ℂ) :
    RealizesLogicalTwoBlockUnitary C₂ sX sZ y U_phys U_log ↔
      ∃ γ : unitary ℂ, ∀ ψ : QubitSpace (2 * k), applyUnitary U_phys (twoBlockEncodeLinearMap C₂
        sX sZ y ψ) = (γ : ℂ) • twoBlockEncodeLinearMap C₂ sX sZ y (applyUnitary U_log ψ) := by
  exact Iff.rfl
lemma RealizesLogicalTwoBlockUnitary.one (C₂ : LinearCode (ZMod 2) (Fin n))
    (sX sZ : Fin n → ZMod 2) (y : Fin k → (Fin n → ZMod 2)) :
    RealizesLogicalTwoBlockUnitary C₂ sX sZ y 1 1 := ⟨1, fun _ ↦ by simp⟩

section
variable {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} {y : Fin k → (Fin n → ZMod 2)}
lemma RealizesLogicalTwoBlockUnitary.mul {sX sZ : Fin n → ZMod 2}
    {U₁ U₂ : Matrix.unitaryGroup (Fin (2 * n) → Bool) ℂ}
    {V₁ V₂ : Matrix.unitaryGroup (Fin (2 * k) → Bool) ℂ}
    (h₁ : RealizesLogicalTwoBlockUnitary C₂ sX sZ y U₁ V₁)
    (h₂ : RealizesLogicalTwoBlockUnitary C₂ sX sZ y U₂ V₂) :
    RealizesLogicalTwoBlockUnitary C₂ sX sZ y (U₁ * U₂) (V₁ * V₂) :=
  let ⟨γ₁, hγ₁⟩ := h₁; let ⟨γ₂, hγ₂⟩ := h₂
  ⟨γ₁ * γ₂, fun ψ ↦ by rw [applyUnitary_mul_apply, hγ₂, map_smul, hγ₁, smul_smul,
    applyUnitary_mul_apply, Submonoid.coe_mul, mul_comm (γ₂ : ℂ) (γ₁ : ℂ)]⟩
/-- Two-block logical unitary realization criterion on logical tensor basis states. -/
theorem realizesLogicalTwoBlockUnitary_of_basis (sX sZ : Fin n → ZMod 2)
    {U_phys : Matrix.unitaryGroup (Fin (2 * n) → Bool) ℂ}
    {U_log : Matrix.unitaryGroup (Fin (2 * k) → Bool) ℂ} (γ : unitary ℂ)
    (hbasis : ∀ a b : Fin k → ZMod 2, applyUnitary U_phys (tensorProductQubit
      (encodedKet C₂ sX sZ y a) (encodedKet C₂ sX sZ y b)) = (γ : ℂ) • twoBlockEncodeLinearMap
      C₂ sX sZ y (applyUnitary U_log (tensorProductQubit (ket (fun i ↦ decide (a i = 1)))
      (ket (fun i ↦ decide (b i = 1)))))) :
    RealizesLogicalTwoBlockUnitary C₂ sX sZ y U_phys U_log := ⟨γ, fun ψ ↦ by
  let e := (Equiv.prodCongr (zmod2BoolEquiv k) (zmod2BoolEquiv k)).trans (splitBitsEquiv k).symm
  have hs : ψ = ∑ a : Fin k → ZMod 2, ∑ b : Fin k → ZMod 2, ψ.ofLp (e (a, b)) •
      tensorProductQubit (ket (fun i ↦ decide (a i = 1))) (ket (fun i ↦ decide (b i = 1))) := by
    rw [← Fintype.sum_prod_type']; conv_lhs => rw [sum_ket_ofLp e ψ]
    exact Finset.sum_congr rfl fun ⟨_, _⟩ _ ↦ by rw [tensorProductQubit_ket]; rfl
  conv_lhs => rw [hs]
  conv_rhs => rw [hs]
  simp_rw [map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [twoBlockEncodeLinearMap_tensorProductQubit, encodeLinearMap_ket, encodeLinearMap_ket,
    hbasis a b, smul_comm]⟩
private lemma realizesLogicalTwoBlockUnitary_tensor {sX sZ : Fin n → ZMod 2}
    {U₁ U₂ : Matrix.unitaryGroup (Fin n → Bool) ℂ} {V₁ V₂ : Matrix.unitaryGroup (Fin k → Bool) ℂ}
    (h₁ : RealizesLogicalUnitary C₁ C₂ sX sZ y U₁ V₁)
    (h₂ : RealizesLogicalUnitary C₁ C₂ sX sZ y U₂ V₂) : RealizesLogicalTwoBlockUnitary C₂ sX sZ y
    (blockTensorUnitary U₁ U₂) (blockTensorUnitary V₁ V₂) := by
  obtain ⟨γ₁, hγ₁⟩ := h₁.2; obtain ⟨γ₂, hγ₂⟩ := h₂.2
  refine realizesLogicalTwoBlockUnitary_of_basis sX sZ (γ₁ * γ₂) fun a b ↦ ?_
  have ha := hγ₁ (ket (fun i ↦ decide (a i = 1))); have hb := hγ₂ (ket (fun i ↦ decide (b i = 1)))
  simp only [encodeLinearMap_ket] at ha hb
  rw [applyUnitary_blockTensorUnitary_tensorProductQubit, ha, hb,
    applyUnitary_blockTensorUnitary_tensorProductQubit, twoBlockEncodeLinearMap_tensorProductQubit]
  ext c; simp only [tensorProductQubit_apply, PiLp.smul_apply, smul_eq_mul, Submonoid.coe_mul]; ring
/-- Lift a single-block logical unitary to act on the left block of two code blocks. -/
theorem RealizesLogicalUnitary.left {sX sZ : Fin n → ZMod 2}
    {U_phys : Matrix.unitaryGroup (Fin n → Bool) ℂ} {U_log : Matrix.unitaryGroup (Fin k → Bool) ℂ}
    (h : RealizesLogicalUnitary C₁ C₂ sX sZ y U_phys U_log) : RealizesLogicalTwoBlockUnitary C₂
    sX sZ y (blockTensorUnitary U_phys 1) (blockTensorUnitary U_log 1) :=
  realizesLogicalTwoBlockUnitary_tensor h (RealizesLogicalUnitary.one C₁ C₂ sX sZ y)
/-- Lift a single-block logical unitary to act on the right block of two code blocks. -/
theorem RealizesLogicalUnitary.right {sX sZ : Fin n → ZMod 2}
    {U_phys : Matrix.unitaryGroup (Fin n → Bool) ℂ} {U_log : Matrix.unitaryGroup (Fin k → Bool) ℂ}
    (h : RealizesLogicalUnitary C₁ C₂ sX sZ y U_phys U_log) : RealizesLogicalTwoBlockUnitary C₂
    sX sZ y (blockTensorUnitary 1 U_phys) (blockTensorUnitary 1 U_log) :=
  realizesLogicalTwoBlockUnitary_tensor (RealizesLogicalUnitary.one C₁ C₂ sX sZ y) h
end

end Papers.arxiv_2601_08568
